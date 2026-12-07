import Takagi.ConjugateDirectionLaw
import Takagi.DirectionMoments

/-! # Fourier moments of the conjugate direction law

The fair ternary probability on the Cantor set of continuity points of the
past-slope function, built from a real contracting conjugate, is the law of
a geometric digit series with separated leading digits. Its slope image
therefore has Fourier moments (Lemma B.2), and it sits in the essential
support of the physical slope coefficient. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

theorem ternaryLaw_eq_digitLaw : ternaryLaw = digitLaw 3 := rfl

/-- The first digit where two addresses differ, when they agree before `k`
and differ at `k`. -/
theorem firstDiff_eq_of_agree {v w : TernaryAddress} {k : ℕ} (agree : ∀ i < k, v i = w i)
    (ne : v k ≠ w k) : PiNat.firstDiff w v = k := by
  have hne : w ≠ v := fun h => ne (h ▸ rfl)
  rcases lt_trichotomy (PiNat.firstDiff w v) k with lt | eq | gt
  · exact absurd (agree _ lt).symm (PiNat.apply_firstDiff_ne hne)
  · exact eq
  · exact absurd (PiNat.apply_eq_of_lt_firstDiff gt).symm ne

namespace RealSlopeBlocks
variable {c q : ℝ} (D : RealSlopeBlocks c q)

theorem tailHeight_abs_le (hq : 0 ≤ q) (h1 : q < 1) (U : ℕ → ℝ) (v : TernaryAddress) (k : ℕ) :
    |D.tailHeight U v k| ≤ 1 / (1 - q) :=
  realSlopeSeries_abs_le hq h1 c _ _

/-- The heights of the Cantor branches form a law with Fourier moments. -/
theorem fourierMoments_tailHeight (hc0 : c ≠ 0) (hc : |c| < 1) (hq : 0 < q) (h1 : q < 1)
    (W : ℕ → ℝ) {C H : ℝ} (hH : 0 < H) :
    FourierMoments (ternaryLaw.map (fun v => C + H * D.tailHeight W v 0)) := by
  rw [ternaryLaw_eq_digitLaw]
  have cont := D.tailHeight_continuous hc0 hc hq.le h1 W
  have mf : Measurable (fun v : ℕ → Fin 3 => C + H * D.tailHeight W v 0) :=
    (continuous_const.add (continuous_const.mul cont)).measurable
  have rn : 0 < q ^ D.n := pow_pos hq _
  have r1 : q ^ D.n < 1 := pow_lt_one₀ hq.le h1 D.depth_pos.ne'
  have B : 0 < 1 - q := by linarith
  apply fourierMoments_of_digits (by norm_num) _ mf (D := H * (2 / (1 - q))) (g := H * D.gap)
    (by positivity) (mul_pos hH D.gap_pos) rn r1
  · intro k v w agree
    have cyl : w ∈ PiNat.cylinder v k := fun i hi => (agree i hi).symm
    obtain ⟨_, eq⟩ := D.prefix_differences hc0 hc hq.le h1 W v w k cyl
    have e : (C + H * D.tailHeight W v 0) - (C + H * D.tailHeight W w 0) =
        -(H * ((q ^ D.n) ^ k * (D.tailHeight W w k - D.tailHeight W v k))) := by
      rw [← eq]; ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos hH, abs_of_pos (pow_pos rn k),
      show H * ((q ^ D.n) ^ k * |D.tailHeight W w k - D.tailHeight W v k|) =
        H * |D.tailHeight W w k - D.tailHeight W v k| * (q ^ D.n) ^ k by ring]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg rn.le _)
    apply mul_le_mul_of_nonneg_left _ hH.le
    have a1 := D.tailHeight_abs_le hq.le h1 W w k
    have a2 := D.tailHeight_abs_le hq.le h1 W v k
    calc |D.tailHeight W w k - D.tailHeight W v k| ≤ |D.tailHeight W w k| + |D.tailHeight W v k| := abs_sub _ _
      _ ≤ 1 / (1 - q) + 1 / (1 - q) := add_le_add a1 a2
      _ = 2 / (1 - q) := by ring
  · intro k v w agree ne
    have fd := firstDiff_eq_of_agree agree ne
    have hne : w ≠ v := fun h => ne (h ▸ rfl)
    have sep := D.height_first_difference hc0 hc hq h1 W hne
    rw [fd] at sep
    have e : (C + H * D.tailHeight W v 0) - (C + H * D.tailHeight W w 0) =
        -(H * (D.tailHeight W w 0 - D.tailHeight W v 0)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos hH, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hH.le
    rw [mul_comm]; exact sep.le

end RealSlopeBlocks

/-- Real-conjugate directions from the kinks with Fourier moments: each open
interval contains a Cantor set of continuity points of the past-slope function
whose fair ternary probability, translated by any constant, has Fourier moments
in the slope coordinate. -/
theorem real_past_direction_fourier {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (x₀ r : ℝ) (hr : 0<r) :
    ∃ x : TernaryAddress → ℝ, Continuous x ∧ range x ⊆ Metric.ball x₀ r ∧
      (∀ z ∈ range x, ContinuousAt (realPastSlope c q U) z) ∧
      Continuous (fun v => realPastSlope c q U (x v)) ∧
      ∀ a : ℝ, FourierMoments (ternaryLaw.map (fun v => realPastSlope c q U (x v) + a)) := by
  classical
  have nz : c ≠ 0 := by intro e; simpa [e] using irr 1 (by decide)
  obtain ⟨D⟩ := exists_realSlopeBlocks hc irr hq h1
  let V (i : ℕ) := U (i+1)
  obtain ⟨l,ok⟩ := (D.place (r/|c|) (div_pos hr (abs_pos.mpr nz))).exists
  obtain ⟨a,inside,clear⟩ := ok V (x₀/c)
  let W := slopeTailPhase c V l a
  let t (v : TernaryAddress) := D.tailPoint W v 0
  let p (v : TernaryAddress) := a+c^l*t v
  let x (v : TernaryAddress) := c*p v
  let P := realPastSlope c q U
  let C := q*slopePrefixValue c q V l a
  let H := q*q^l
  have hH : 0 < H := mul_pos hq (pow_pos hq _)
  let J := Metric.closedBall a (D.κ*|c|^l)
  have ain : a ∈ J := Metric.mem_closedBall_self (mul_nonneg D.radius_pos.le (pow_nonneg (abs_nonneg c) _))
  have pin (v) : p v ∈ J := by
    change |(a+c^l*t v)-a| ≤ D.κ*|c|^l
    rw [add_sub_cancel_left,abs_mul,abs_pow,mul_comm D.κ]
    exact mul_le_mul_of_nonneg_left (D.tailPoint_bound hc W v 0) (by positivity)
  have coord (v) : P (x v) = C+H*D.tailHeight W v 0 := by
    change realPastSlope c q U (c*p v) = _
    rw [realPastSlope_shift c, mul_div_cancel_left₀ _ nz]
    have rec := realSlopeSeries_rescale nz hq.le h1 V l (convex_closedBall a _).isPreconnected clear ain (pin v)
    change realSlopeSeries c q V (p v) = _ at rec
    change q*realSlopeSeries c q V (p v) = C+H*D.tailHeight W v 0
    rw [rec]; change q*(_+q^l*realSlopeSeries c q W (t v)) = q*_+(q*q^l)*realSlopeSeries c q W (t v); ring
  have cx : Continuous x := by
    exact continuous_const.mul (continuous_const.add
      (continuous_const.mul (D.tailPoint_continuous nz hc hq.le h1 W)))
  have yC : Continuous (fun v => P (x v)) := by
    simp only [coord]; exact continuous_const.add
      (continuous_const.mul (D.tailHeight_continuous nz hc hq.le h1 W))
  refine ⟨x,cx,?_,?_,yC,?_⟩
  · rintro _ ⟨v,rfl⟩
    have h := inside (pin v)
    change |p v-x₀/c| < r/|c| at h
    change |c*p v-x₀| < r
    rw [show c*p v-x₀=c*(p v-x₀/c) by field_simp; ring,abs_mul,mul_comm]
    exact (lt_div_iff₀ (abs_pos.mpr nz)).mp h
  · rintro _ ⟨v,rfl⟩
    have regular (i : ℕ) : p v ∉ kinkLattice c (V i) i := by
      by_cases small : i < l
      · exact Set.disjoint_left.mp (clear i small) (pin v)
      · let j := i-l
        have idx : j+l=i := Nat.sub_add_cancel (by omega)
        intro hit
        obtain ⟨m,hm⟩ := (mem_kinkLattice_iff nz i).1 hit
        apply D.tailPoint_regular nz hc W v j 0
        apply (mem_kinkLattice_iff nz j).2
        refine ⟨m,?_⟩
        change 2*(slopeTailPhase c V l a j+t v/c^j) = m
        rw [←hm,←idx]; dsimp [p,slopeTailPhase]; rw [pow_add]
        field_simp [pow_ne_zero _ nz]; ring
    have cont : ContinuousAt (realSlopeSeries c q V) (p v) :=
      realSlopeSeries_continuousAt_family nz hq.le h1 (fun _ => V) id (p v)
        (fun _ => continuousAt_const) continuousAt_id regular
    have eq : x v / c = p v := mul_div_cancel_left₀ _ nz
    rw [←eq] at cont
    change ContinuousAt (realPastSlope c q U) (x v)
    simp_rw [show realPastSlope c q U = (fun z => q*realSlopeSeries c q V (z/c)) from
      funext (realPastSlope_shift c q U)]
    exact continuousAt_const.mul (cont.comp (f := fun z : ℝ => z/c) (by fun_prop))
  · intro b
    have e : (fun v => P (x v) + b) = (fun v => (C + b) + H * D.tailHeight W v 0) := by
      funext v; rw [coord]; ring
    change FourierMoments (ternaryLaw.map (fun v => P (x v) + b))
    rw [e]
    exact D.fourierMoments_tailHeight nz hc hq h1 W hH

/-- A direction law with Fourier moments in the essential support of a
coefficient that agrees with a translated past slope near zero. -/
theorem direction_law_on_interval_fourier {c q d : ℝ} (hc : |c|<1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (d0 : 0<d) (d1 : d≤1) (a : ℝ) {A : ℝ → ℝ}
    (mA : Measurable A) (agree : ∀ w ∈ ball 0 d, A w=realPastSlope c q U w+a) :
    ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧
      ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map A) s ≠ 0 := by
  obtain ⟨x,cx,inc,cont,yC,fm⟩ := real_past_direction_fourier hc irr hq h1 U 0 d d0
  let P := realPastSlope c q U
  let g (v : TernaryAddress) := P (x v) + a
  have gC : Continuous g := yC.add continuous_const
  let ω := ternaryLaw.map g
  have compact : IsCompact (range g) := isCompact_range gC
  have carry : ∀ᵐ t ∂ω, t ∈ range g :=
    (ae_map_iff gC.measurable.aemeasurable compact.isClosed.measurableSet).2
      (Eventually.of_forall fun v => mem_range_self v)
  refine ⟨ω,isProbabilityMeasure_map gC.measurable.aemeasurable,fm a,?_⟩
  filter_upwards [carry] with t ht
  obtain ⟨v,rfl⟩ := ht
  intro s hs
  obtain ⟨o,os,mo,uo⟩ := _root_.mem_nhds_iff.1 hs
  have uin := inc (mem_range_self v)
  have localEq : A =ᶠ[𝓝 (x v)] (fun w => P w+a) :=
    mem_of_superset (isOpen_ball.mem_nhds uin) (fun w hw => agree w hw)
  have ca : ContinuousAt A (x v) :=
    ((cont _ (mem_range_self v)).add continuousAt_const).congr_of_eventuallyEq localEq
  have own : A (x v) ∈ o := by simpa only [agree (x v) uin,g,P] using uo
  have pre := ca (mo.mem_nhds own)
  have ballmem : ball (0:ℝ) 1 ∈ 𝓝 (x v) := isOpen_ball.mem_nhds (ball_subset_ball d1 uin)
  have positive : 0 < volume ((A ⁻¹' o) ∩ ball (0:ℝ) 1) := Measure.measure_pos_of_mem_nhds volume (inter_mem pre ballmem)
  have cmp := measure_mono (μ := (volume.restrict (ball (0:ℝ) 1)).map A) os
  rw [Measure.map_apply mA mo.measurableSet,Measure.restrict_apply (mA mo.measurableSet)] at cmp
  exact (positive.trans_le cmp).ne'

/-- For almost every physical center the actual slope coefficient has, for
every cutoff, a direction law with Fourier moments on its essential support. -/
theorem conjugate_slope_support_fourier {b lam c : ℝ} (hb : 1<b) (hs : b⁻¹<lam)
    (hc : |c|<1) (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ N : ℕ, ∃ ω : Measure ℝ,
      IsProbabilityMeasure ω ∧ FourierMoments ω ∧ ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t,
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
  apply direction_law_on_interval_fourier hc irr q0 q1 U (lt_min hd zero_lt_one) (min_le_right d 1) (-(P 0)) mA
  intro w hw
  have small : |w|<d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hw; exact hw.trans_le (min_le_left _ _)
  have each (j : ℕ) : tentSlope (phaseLift (V j)+c^j*w)=tentSlope (phaseLift (V j)) := by
    simp only [tentSlope,clear w small j]
  simp [realConjugateSlope,each,U,P,sub_eq_add_neg]

end Takagi
