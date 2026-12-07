import Takagi.ConjugateLocalHeight
import Takagi.DirectionDecay

/-! A nonatomic direction law in the essential support of the physical
coefficient. On a mark-dependent interval around zero the finite future
correction is identically zero at every level, including the early ones. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

private theorem ScalarMassEscape.noAtoms_of_carried {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K : Set ℝ} (escape : ScalarMassEscape ν K) (carried : ∀ᵐ z ∂ν, z ∈ K) : NoAtoms ν := by
  constructor; intro z
  by_cases hz : z ∈ K
  · obtain ⟨e,he,R,hR,dec⟩ := escape.strip_decay
    have tend : Tendsto (fun r : ℝ => ν (ball z r)) (𝓝[>] 0) (𝓝 (ν {z})) := by
      simpa only [thickening_singleton] using tendsto_measure_thickening_of_isClosed
        (μ := ν) (s := ({z}:Set ℝ)) ⟨1,zero_lt_one,measure_ne_top _ _⟩ isClosed_singleton
    have realT := (ENNReal.continuousAt_toReal (measure_ne_top ν {z})).tendsto.comp tend
    have lower : ∀ᶠ r : ℝ in 𝓝[>] 0, ν.real {z} ≤ (1-e)*(ν (ball z r)).toReal := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr le
      have rp : 0<r := hr
      have sub : ({z}:Set ℝ) ⊆ ball z r ∩ ball z (e*r) := singleton_subset_iff.2
        ⟨mem_ball_self rp,mem_ball_self (mul_pos he rp)⟩
      exact (measureReal_mono sub).trans (dec z hz r rp le.le z)
    have H := le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul realT) lower
    have zero : (ν {z}).toReal = 0 := by
      change (ν {z}).toReal ≤ (1-e)*(ν {z}).toReal at H
      nlinarith [ENNReal.toReal_nonneg (a := ν {z})]
    simpa [ENNReal.toReal_eq_zero_iff,measure_ne_top] using zero
  · simpa only [not_not,Set.setOf_eq_eq_singleton] using ae_iff.1 (show ∀ᵐ x ∂ν, x ≠ z from carried.mono fun x hx eq => hz (eq ▸ hx))

/-- The measured slope of the external height. The cutoff N is valid
when the future crossing code vanishes beyond N. -/
def realConjugateSlope (b lam c : ℝ) (V : PhaseSpace) (N : ℕ) (w : ℝ) :=
  let U (k : ℕ) := phaseLift (V (-(k:ℤ)))
  let P := realPastSlope c (b*lam)⁻¹ U
  P w-P 0+∑ j ∈ Finset.range N, (b*lam)^j*
    (tentSlope (phaseLift (V j)+c^j*w)-tentSlope (phaseLift (V j)))

theorem slope_of_circle_eq {x y : ℝ} (eq : (x:PhaseCircle)=(y:PhaseCircle)) :
    tentSlope x=tentSlope y := by
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 eq)
  have ex : (k:ℝ)=x-y := by simpa [zsmul_eq_mul] using hk
  rw [show x=y+(k:ℝ) by linarith only [ex],tentSlope_add_int]

theorem realConjugateSlope_eq_height_coefficient (b lam c : ℝ) (V : PhaseSpace) (N : ℕ) (w : ℝ) :
    let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
    realConjugateSlope b lam c V N w =
      pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift ((V+T) j)) -
      pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift (V j)) +
      ∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (phaseLift (V j)+c^j*w)-tentSlope (phaseLift (V j))) := by
  intro T
  have P (v : ℝ) : realPastSlope c (b*lam)⁻¹ (fun k => phaseLift (V (-(k:ℤ)))) v =
      pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift ((V+(fun i : ℤ => ((c^i*v:ℝ):PhaseCircle))) j)) := by
    apply tsum_congr; intro n
    congr 1
    apply slope_of_circle_eq
    simp only [AddCircle.coe_add,(phaseLift_spec _).2,Pi.add_apply,Int.natCast_succ,
      zpow_negSucc,div_eq_inv_mul]
    rfl
  change _ - _ + _ = _
  rw [P w,P 0]
  simp [T]

private theorem direction_law_on_interval {c q d : ℝ} (hc : |c|<1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (d0 : 0<d) (d1 : d≤1) (a : ℝ) {A : ℝ → ℝ}
    (mA : Measurable A) (agree : ∀ w ∈ ball 0 d, A w=realPastSlope c q U w+a) :
    ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
      ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map A) s ≠ 0 := by
  obtain ⟨x,γ,emb,inc,cont,_,prob,full,escape,_⟩ :=
    real_past_direction_measure hc irr hq h1 U 0 d d0
  let P := realPastSlope c q U
  have mP := realPastSlope_measurable c hq.le h1 U
  letI : IsProbabilityMeasure γ := prob
  letI : IsProbabilityMeasure (γ.map P) := isProbabilityMeasure_map mP.aemeasurable
  have hK : ∀ᵐ u ∂γ, u ∈ range x := (mem_ae_iff_prob_eq_one emb.isClosed_range.measurableSet).2 full
  have compactP := (isCompact_range emb.continuous).image_of_continuousOn (fun u hu => (cont u hu).continuousWithinAt)
  have carry : ∀ᵐ t ∂γ.map P, t ∈ P '' range x :=
    (ae_map_iff mP.aemeasurable compactP.isClosed.measurableSet).2 (hK.mono fun u hu => mem_image_of_mem P hu)
  letI : NoAtoms (γ.map P) := escape.noAtoms_of_carried carry
  let f := fun t : ℝ => t+a
  have mf : Measurable f := measurable_id.add_const _
  let ω := (γ.map P).map f
  refine ⟨ω,isProbabilityMeasure_map mf.aemeasurable,?_,?_⟩
  · constructor; intro t
    rw [show ω=(γ.map P).map f from rfl,Measure.map_apply mf (measurableSet_singleton t)]
    apply measure_mono_null (t := {t-a}) _ (measure_singleton _)
    intro v hv; change v=t-a; change v+a=t at hv; linarith only [hv]
  · have imageF : ∀ᵐ t ∂ω, t ∈ f '' (P '' range x) :=
      (ae_map_iff mf.aemeasurable (compactP.image (continuous_id.add continuous_const)).isClosed.measurableSet).2
        (carry.mono fun t ht => mem_image_of_mem f ht)
    filter_upwards [imageF] with t ht
    obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := ht
    intro s hs
    obtain ⟨o,os,mo,uo⟩ := _root_.mem_nhds_iff.1 hs
    have uin := inc hu
    have localEq : A =ᶠ[𝓝 u] (fun v => P v+a) :=
      mem_of_superset (isOpen_ball.mem_nhds uin) (fun v hv => agree v hv)
    have ca : ContinuousAt A u := ((cont u hu).add continuousAt_const).congr_of_eventuallyEq localEq
    have own : A u ∈ o := by simpa only [agree u uin,f,P] using uo
    have pre := ca (mo.mem_nhds own)
    have ballmem : ball (0:ℝ) 1 ∈ 𝓝 u := isOpen_ball.mem_nhds (ball_subset_ball d1 uin)
    have positive : 0 < volume ((A ⁻¹' o) ∩ ball (0:ℝ) 1) := Measure.measure_pos_of_mem_nhds volume (inter_mem pre ballmem)
    have cmp := measure_mono (μ := (volume.restrict (ball (0:ℝ) 1)).map A) os
    rw [Measure.map_apply mA mo.measurableSet,Measure.restrict_apply (mA mo.measurableSet)] at cmp
    exact (positive.trans_le cmp).ne'

/-- For almost every physical center, the same parameter interval clears
every future level. There the actual slope is just a translated past slope.
Its essential support carries a nonatomic probability, for every cutoff. -/
theorem conjugate_slope_support {b lam c : ℝ} (hb : 1<b) (hs : b⁻¹<lam)
    (hc : |c|<1) (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ N : ℕ, ∃ ω : Measure ℝ,
      IsProbabilityMeasure ω ∧ NoAtoms ω ∧ ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t,
        ((volume.restrict (ball (0:ℝ) 1)).map (realConjugateSlope b lam c V N)) s ≠ 0 := by
  have b0 := zero_lt_one.trans hb
  have lp := (inv_pos.mpr b0).trans hs
  have q0 := inv_pos.mpr (mul_pos b0 lp)
  have q1 : (b*lam)⁻¹<1 := (inv_lt_one₀ (mul_pos b0 lp)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  filter_upwards [stationary_scaled_avoids_knots b0.ne' (abs_nonneg c) hc μ inv
    (fun n => (n:ℤ)) (fun n => c^n) (fun n => (abs_pow c n).le)] with V h
  obtain ⟨d,hd,clear⟩ := h
  intro N
  let U (j : ℕ) := phaseLift (V (-(j:ℤ)))
  let P := realPastSlope c (b*lam)⁻¹ U
  have mP := realPastSlope_measurable c q0.le q1 U
  have mt : Measurable tentSlope := (measurable_of_countable (f := fun k : ℤ => (-1:ℝ)^k)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have mA : Measurable (realConjugateSlope b lam c V N) := by
    apply (mP.sub_const _).add
    apply Finset.measurable_sum; intro j _
    exact measurable_const.mul ((mt.comp (measurable_const.add (measurable_const.mul measurable_id))).sub_const _)
  apply direction_law_on_interval hc irr q0 q1 U (lt_min hd zero_lt_one) (min_le_right d 1) (-(P 0)) mA
  intro w hw
  have small : |w|<d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hw; exact hw.trans_le (min_le_left _ _)
  have each (j : ℕ) : tentSlope (phaseLift (V j)+c^j*w)=tentSlope (phaseLift (V j)) := by
    simp only [tentSlope,clear w small j]
  simp [realConjugateSlope,each,U,P,sub_eq_add_neg]

end Takagi
