import Takagi.GoldenMarkedProjection
import Takagi.ProjectionDirectionSupport

/-! Recovering the marked upper rate at every slope in the essential support. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

def markProjectionScore (l : ℕ) (q : ℝ) (P : Measure PlanarPair) :=
  ∫ p, projectedInformation l q p.1*depthCost l ∂P

private theorem score_bound (l : ℕ) (q : ℝ) (p : PlanarPair) :
    ‖projectedInformation l q p.1*depthCost l‖≤depthCost l := by
  have lp : 0≤depthCost l := neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (projectedInformation_bounds ..).1 lp)]
  exact mul_le_of_le_one_left lp (projectedInformation_bounds ..).2

private theorem score_on_event {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (Q : Kernel Z PlanarPair) [IsMarkovKernel Q] (l : ℕ) (q C : ℝ) {D : Set Z} (mD : MeasurableSet D)
    (bound : ∀ B, MeasurableSet B → B ⊆ D →
      (∫ p in Prod.fst ⁻¹' B, projectedInformation l q p.2.1*depthCost l ∂μ ⊗ₘ Q) ≤ μ.real B*C) :
    ∀ᵐ z ∂μ, z ∈ D → markProjectionScore l q (Q z) ≤ C := by
  let f (p : PlanarPair) := projectedInformation l q p.1*depthCost l
  have mf : Measurable f := ((measurable_projectedInformation _).comp (measurable_const.prodMk measurable_fst)).mul_const _
  have mg : Measurable (fun z => markProjectionScore l q (Q z)) := mf.stronglyMeasurable.integral_kernel.measurable
  have ig : Integrable (fun z => markProjectionScore l q (Q z)) (μ.restrict D) := by
    apply (integrable_const (depthCost l)).mono' mg.aestronglyMeasurable
    exact ae_of_all _ fun z => (norm_integral_le_of_norm_le_const (μ := Q z) (ae_of_all _ (score_bound l q))).trans_eq (by simp)
  apply (ae_restrict_iff' mD).1
  apply ae_le_of_forall_setIntegral_le ig (integrable_const C)
  intro B mb _
  let U := B ∩ D
  have mU : MeasurableSet U := mb.inter mD
  have H := bound U mU inter_subset_right
  have iF : Integrable (fun p : Z × PlanarPair => f p.2) (μ ⊗ₘ Q) :=
    (integrable_const _).mono' (mf.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => score_bound l q p.2)
  have eql : U ×ˢ (univ : Set PlanarPair) = Prod.fst ⁻¹' U := by ext; simp
  have J := Measure.setIntegral_compProd (μ := μ) (κ := Q) mU (MeasurableSet.univ (α := PlanarPair)) iF.integrableOn
  rw [eql] at J
  simp only [Measure.restrict_univ] at J
  rw [Measure.restrict_restrict mb,setIntegral_const]
  change (∫ z in U, markProjectionScore l q (Q z) ∂μ) ≤ _
  rw [show (∫ z in U, markProjectionScore l q (Q z) ∂μ)=(∫ p in Prod.fst ⁻¹' U, f p.2 ∂μ ⊗ₘ Q) from J.symm]
  simpa only [smul_eq_mul] using H

/-- On one full set of marks, every direction in the support of the slope observations
satisfies a quantitative upper bound. Only the additive constant depends on the slope. -/
theorem marked_supported_slope_bound {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (Q : Kernel Z PlanarPair) [IsMarkovKernel Q] {A : Z × ℝ → ℝ} (mA : Measurable A) (t : ℝ)
    (upper : ∀ (v q : ℝ), |v|≤1 → ∀ (l m : ℕ) (B : Set Z), MeasurableSet B →
      (∀ z ∈ B, |A (z,v)|≤m ∧ |q-A (z,v)|≤((2:ℝ)^((l+1)+3))⁻¹) →
      (∫ p in Prod.fst ⁻¹' B, projectedInformation l q p.2.1 * depthCost l ∂μ ⊗ₘ Q) ≤
        μ.real B * (((l+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ))) :
    let τ := volume.restrict (ball (0:ℝ) 1)
    ∀ᵐ z ∂μ, ∀ a : ℝ, (∀ e ∈ 𝓝 a, (τ.map (fun v => A (z,v))) e≠0) →
      ∃ m : ℕ, ∀ l : ℕ, markProjectionScore l a (Q z) ≤
        (((l+1)+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ) := by
  intro τ
  let γ (l : ℕ) := ((2:ℝ)^((l+1)+3))⁻¹
  let C (l m : ℕ) : ℝ := ((l+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ)
  let test (q : ℚ) (l m : ℕ) (z : Z) (v : ℝ) :=
    |A (z,v)|≤m ∧ |(q:ℝ)-A (z,v)|≤γ l → markProjectionScore l q (Q z)≤C l m
  have point (q : ℚ) (l m : ℕ) : ∀ᵐ z ∂μ, ∀ᵐ v ∂τ, test q l m z v := by
    have mg : Measurable (fun z => markProjectionScore l q (Q z)) :=
      (((measurable_projectedInformation l).comp
        (measurable_const.prodMk (measurable_fst (β := ObservationCube 2)))).mul_const
        (depthCost l)).stronglyMeasurable.integral_kernel.measurable
    apply (Measure.ae_ae_comm (μ := μ) (ν := τ) (p := test q l m) _).2
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0:ℝ)) (ε := 1))] with v hv
      have hv' : |v|≤1 := (by simpa [mem_ball,Real.dist_eq] using hv : |v|<1).le
      have ma := mA.comp (measurable_id.prodMk (measurable_const (a := v)))
      have md := (measurableSet_le (continuous_abs.measurable.comp ma) (measurable_const (a := (m:ℝ)))).inter
        (measurableSet_le (continuous_abs.measurable.comp ((measurable_const (a := (q:ℝ))).sub ma)) (measurable_const (a := γ l)))
      exact score_on_event μ Q l q (C l m) md (fun B mb sub => upper v q hv' l m B mb sub)
    · have hD := (measurableSet_le (continuous_abs.measurable.comp mA) (measurable_const (a := (m:ℝ)))).inter
        (measurableSet_le (continuous_abs.measurable.comp ((measurable_const (a := (q:ℝ))).sub mA)) (measurable_const (a := γ l)))
      have hB : MeasurableSet {p : Z × ℝ | markProjectionScore l q (Q p.1)≤C l m} := measurableSet_le (mg.comp measurable_fst) (measurable_const (a := C l m))
      convert hD.compl.union hB using 1
      ext p; simp [test,imp_iff_not_or]
  have all : ∀ᵐ z ∂μ, ∀ᵐ v ∂τ, ∀ q l m, test q l m z v := by
    have H := ae_all_iff.2 fun q => ae_all_iff.2 fun l => ae_all_iff.2 fun m => point q l m
    filter_upwards [H] with z hz
    exact ae_all_iff.2 fun q => ae_all_iff.2 fun l => ae_all_iff.2 fun m => hz q l m
  filter_upwards [all] with z good
  intro a supp
  obtain ⟨m,hm⟩ := exists_nat_gt (|a|+1)
  refine ⟨m,fun l => ?_⟩
  let r := min 1 (γ (l+1)/2)
  have rp : 0<r := lt_min (by norm_num) (by dsimp [γ]; positivity)
  have pos := supp (ball a r) (ball_mem_nhds a rp)
  have mAz : Measurable (fun v => A (z,v)) := mA.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply mAz measurableSet_ball] at pos
  obtain ⟨v,hv,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos (ae_restrict_of_ae good)
  have near : |A (z,v)-a|<r := by simpa [Real.dist_eq,mem_ball] using hv
  have size : |A (z,v)|≤m := by
    have h := abs_sub_le (A (z,v)) a 0
    simp only [sub_zero] at h
    linarith [min_le_left 1 (γ (l+1)/2)]
  have gp : r≤γ (l+1)/2 := min_le_right _ _
  have frequent : ∃ᶠ q : ℝ in 𝓝 a, markProjectionScore (l+1) q (Q z)≤ C (l+1) m := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨e,he,heU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (ball_mem_nhds a rp))
    obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_dist_lt a he
    have qboth := heU (show (q:ℝ) ∈ ball a e from (dist_comm _ _).le.trans_lt hq)
    have qq : |(q:ℝ)-a|<r := by simpa [mem_ball,Real.dist_eq] using qboth.2
    refine ⟨q,qboth.1,hgood q (l+1) m ⟨size,?_⟩⟩
    have tri := abs_sub_le (q:ℝ) a (A (z,v))
    rw [abs_sub_comm a] at tri
    linarith
  have move (n : ℕ) (v : ℝ) : markProjectionScore n v (Q z) =
      ∫ η, projectedInformation n v η*depthCost n ∂(Q z).fst :=
    (integral_map measurable_fst.aemeasurable (((measurable_projectedInformation _).comp
      (measurable_const.prodMk measurable_id)).mul_const _).aestronglyMeasurable).symm
  rw [move]; apply projection_upper_of_approximating_slopes (Q z).fst l
  exact frequent.mono fun v hv => (move (l+1) v) ▸ hv

end Takagi
