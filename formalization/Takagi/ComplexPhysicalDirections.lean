import Takagi.ComplexDirectionMeasure
import Takagi.PhaseMarginals

/-! The complex coefficient law at a physical center. On a common disc all
future corrections vanish at every truncation; the *joint* law on that disc
is supported on coefficients attainable under ordinary parameter area. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

def complexCenterSlope (b lam : ℝ) (c : ℂ) (V : PhaseSpace) (N : ℕ) (w : ℂ) : ℝ :=
  let P := complexPastSlope c (b*lam)⁻¹ (fun k => phaseLift (V (-(k:ℤ))))
  P w-P 0+∑ j ∈ Finset.range N, (b*lam)^j *
    (tentSlope (phaseLift (V j)+(c^j*w).re)-tentSlope (phaseLift (V j)))

private lemma shift_spatial_escape (ν : Measure (ℂ × ℝ)) {K : Set (ℂ × ℝ)} (h : SpatialMassEscape ν K)
    (s : ℝ) : let f (z : ℂ × ℝ) := (z.1,z.2+s)
    SpatialMassEscape (ν.map f) (f '' K) := by
  intro f
  have mf : Measurable f := measurable_fst.prodMk (measurable_snd.add_const s)
  obtain ⟨ε,ep,R,rp,est⟩ := h
  refine ⟨ε,ep,R,rp,?_⟩
  rintro _ ⟨z,hz,rfl⟩ r hr small A B C unit
  have ball : f ⁻¹' jointBall (f z) r=jointBall z r := by
    ext x; simp [jointBall,f]
  have plane : f ⁻¹' outsidePlane A B C (ε*r)=outsidePlane A B (C+B*s) (ε*r) := by
    ext x; change ε*r < |(A*x.1).re+B*(x.2+s)+C| ↔ ε*r < |(A*x.1).re+B*x.2+(C+B*s)|
    ring_nf
  have mb : MeasurableSet (jointBall (f z) r) := measurableSet_lt (by fun_prop) measurable_const
  have mo : MeasurableSet (outsidePlane A B C (ε*r)) := measurableSet_lt measurable_const (by fun_prop)
  rw [Measure.map_apply mf mb,Measure.map_apply mf (mb.inter mo),preimage_inter,ball,plane]
  exact est z hz r hr small A B (C+B*s) unit

/-- For almost every stationary center, one compact set works for all finite
cutoffs of the actual slope. Its joint law escapes planes, and every open
neighborhood of each coded coefficient has positive physical parameter area. -/
theorem complex_stationary_joint_directions {b lam : ℝ} {c : ℂ} (hb : 1<b)
    (nz : c≠0) (hc : ‖c‖<1) (equal : ‖c‖=(b*lam)⁻¹)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n≠(r:ℂ)) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ (K : Set ℂ) (ω : Measure ℂ),
      IsCompact K ∧ K ⊆ ball 0 1 ∧ IsProbabilityMeasure ω ∧ ω K=1 ∧
      ∀ N : ℕ, let F (w : ℂ) := (w,complexCenterSlope b lam c V N w)
      SpatialMassEscape (ω.map F) (F '' K) ∧
        ∀ w ∈ K, ∀ O ∈ 𝓝 (F w), ((volume.restrict (ball (0:ℂ) 1)).map F) O ≠ 0 := by
  let q := (b*lam)⁻¹
  have qp : 0<q := (norm_pos_iff.mpr nz).trans_eq equal
  have q1 : q<1 := equal.symm.trans_lt hc
  have bl := zero_lt_one.trans hb
  filter_upwards [stationary_scaled_avoids_knots bl.ne' (norm_nonneg c) hc μ inv
    (fun n => (n:ℤ)) (fun n => ‖c‖^n) (fun n => by rw [abs_of_nonneg (pow_nonneg (norm_nonneg c) _)])] with V h
  obtain ⟨d,hd,clear⟩ := h
  let R := min d 1
  let U (k : ℕ) := phaseLift (V (-(k:ℤ)))
  let P := complexPastSlope c q U
  have mP : Measurable P := complexPastSlope_measurable c qp.le q1 U
  obtain ⟨x,ω,emb,inc,cont,_,prob,full,_,joint⟩ := complex_past_direction_measure nz hc irr qp q1 U 0 R (lt_min hd zero_lt_one)
  let K := range x
  have inside : K ⊆ ball (0:ℂ) 1 := inc.trans (ball_subset_ball (min_le_right _ _))
  refine ⟨K,ω,isCompact_range emb.continuous,inside,prob,full,?_⟩
  intro N F
  have mt : Measurable tentSlope := (measurable_of_countable (f := fun k : ℤ => (-1:ℝ)^k)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have mA : Measurable (complexCenterSlope b lam c V N) := by
    apply (mP.sub_const _).add
    apply Finset.measurable_sum; intro j _
    exact measurable_const.mul ((mt.comp (measurable_const.add (Complex.continuous_re.measurable.comp
      (measurable_const.mul measurable_id)))).sub_const _)
  have mF : Measurable F := measurable_id.prodMk mA
  have agrees (w : ℂ) (hw : w ∈ ball 0 R) : complexCenterSlope b lam c V N w=P w-P 0 := by
    have wn : ‖w‖<d := (show ‖w‖<R by simpa [mem_ball,dist_zero_right] using hw).trans_le (min_le_left _ _)
    have each (j : ℕ) : tentSlope (phaseLift (V j)+(c^j*w).re)=tentSlope (phaseLift (V j)) := by
      let g := ‖c‖^j
      have gp : 0<g := pow_pos (norm_pos_iff.mpr nz) _
      have bound : |(c^j*w).re/g|<d := by
        rw [abs_div,abs_of_pos gp,div_lt_iff₀ gp]
        calc
          _ ≤ ‖c^j*w‖ := Complex.abs_re_le_norm _
          _ = g*‖w‖ := by simp [g,norm_mul,norm_pow]
          _ < _ := by simpa [mul_comm] using mul_lt_mul_of_pos_left wn gp
      have eq := clear ((c^j*w).re/g) bound j
      change ⌊2*(phaseLift (V j)+g*((c^j*w).re/g))⌋=_ at eq
      rw [mul_div_cancel₀ _ gp.ne'] at eq
      simp only [tentSlope,eq]
    simp only [complexCenterSlope,each,sub_self,mul_zero,Finset.sum_const_zero,add_zero,P,U,q]
  let T (u : ℂ × ℝ) := (u.1,u.2+(-P 0))
  let G (w : ℂ) := (w,P w)
  have ident (w : ℂ) (hw : w ∈ ball 0 R) : F w=T (G w) := Prod.ext rfl (agrees w hw)
  have comp : IsCompact K := isCompact_range emb.continuous
  letI := prob
  have carried : ∀ᵐ w ∂ω, w ∈ K := (mem_ae_iff_prob_eq_one comp.isClosed.measurableSet).2 full
  have equalLaw : ω.map F=(ω.map G).map T := by
    have mT : Measurable T := measurable_fst.prodMk (measurable_snd.add_const _)
    have mG : Measurable G := measurable_id.prodMk mP
    rw [Measure.map_map mT mG]
    exact Measure.map_congr (carried.mono fun w hw => ident w (inc hw))
  have image : F '' K=T '' (G '' K) := by
    rw [image_image]; exact Set.image_congr (fun w hw => ident w (inc hw))
  constructor
  · rw [equalLaw,image]
    exact shift_spatial_escape _ (joint equal) _
  · intro w hw O hO
    have localEq : F =ᶠ[𝓝 w] T ∘ G := mem_of_superset (isOpen_ball.mem_nhds (inc hw)) fun u hu => ident u hu
    have cg : ContinuousAt G w := continuousAt_id.prodMk (cont w hw)
    have ct : Continuous T := continuous_fst.prodMk (continuous_snd.add continuous_const)
    have cf : ContinuousAt F w := (ct.continuousAt.comp cg).congr_of_eventuallyEq localEq
    obtain ⟨S,sub,op,own⟩ := _root_.mem_nhds_iff.1 hO
    have pos := Measure.measure_pos_of_mem_nhds volume (inter_mem (cf (op.mem_nhds own)) (isOpen_ball.mem_nhds (inside hw)))
    have cmp := measure_mono (μ := (volume.restrict (ball (0:ℂ) 1)).map F) sub
    rw [Measure.map_apply mF op.measurableSet,Measure.restrict_apply (mF op.measurableSet)] at cmp
    exact (pos.trans_le cmp).ne'

end Takagi
