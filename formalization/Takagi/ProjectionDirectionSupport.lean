import Takagi.MarkedVariableTest

/-! Extending finite-depth projected-information bounds to the support of
a direction law at a fixed mark. The displayed measure law is held fixed;
the new distribution of slopes may be singular to the original one. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- At fixed depth the unsmoothed projection test can be extended to every
direction in the essential support at the cost of one level. -/
theorem projection_upper_of_approximating_slopes (Q : Measure PlanarLaw) [IsFiniteMeasure Q]
    (l : ℕ) {B a : ℝ}
    (upper : ∃ᶠ v in 𝓝 a, (∫ η, projectedInformation (l+1) v η*depthCost (l+1) ∂Q) ≤ B) :
    (∫ η, projectedInformation l a η*depthCost l ∂Q) ≤ B := by
  let r := ((2:ℝ)⁻¹)^(l+2)
  have rp : 0<r := by positivity
  have half : 2*r=((2:ℝ)⁻¹)^(l+1) := by dsimp [r]; rw [pow_succ]; ring
  have small : 2*r≤1 := half ▸ pow_le_one₀ (by norm_num) (by norm_num)
  let F v η := smoothProjectionScore v r η
  have sandwich (v : ℝ) (η : PlanarLaw) :
      projectedInformation l v η*depthCost l ≤ F v η ∧
        F v η ≤ projectedInformation (l+1) v η*depthCost (l+1) := by
    rw [projected_nats,projected_nats]
    simpa only [half] using smoothProjectionScore_sandwich η v rp small
  have positive (j : ℕ) : 0 ≤ depthCost j :=
    neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have cap (v : ℝ) (η : PlanarLaw) : ‖F v η‖ ≤ depthCost (l+1) := by
    have low := (mul_nonneg (projectedInformation_bounds l v η).1 (positive l)).trans (sandwich v η).1
    rw [Real.norm_eq_abs,abs_of_nonneg low]
    exact (sandwich v η).2.trans (mul_le_of_le_one_left (positive _) (projectedInformation_bounds _ _ _).2)
  have mf (v : ℝ) : AEStronglyMeasurable (F v) Q := (smoothProjectionScore_continuous v rp).aestronglyMeasurable
  have ic (v : ℝ) : Integrable (F v) Q := (integrable_const (depthCost (l+1))).mono' (mf v) (ae_of_all _ (cap v))
  have ip (j : ℕ) (v : ℝ) : Integrable (fun η => projectedInformation j v η*depthCost j) Q := by
    apply Integrable.mul_const
    refine (integrable_const (1:ℝ)).mono' (((measurable_projectedInformation j).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun η => by simpa [Real.norm_eq_abs,abs_of_nonneg (projectedInformation_bounds j v η).1]
      using (projectedInformation_bounds j v η).2
  have cont : Continuous (fun v => ∫ η, F v η ∂Q) :=
    continuous_of_dominated mf (fun v => ae_of_all _ (cap v)) (integrable_const _)
      (ae_of_all _ fun η => (continuous_smoothProjectionScore rp).comp (continuous_id.prodMk continuous_const))
  have everywhere : (∫ η, F a η ∂Q) ≤ B := by
    exact le_of_tendsto_of_frequently cont.continuousAt (upper.mono fun v hv =>
      ((integral_mono (ic v) (ip _ v) (fun η => (sandwich v η).2)).trans hv))
  exact (integral_mono (ip l a) (ic a) (fun η => (sandwich a η).1)).trans everywhere

theorem projection_upper_at_support (Q : Measure PlanarLaw) [IsFiniteMeasure Q]
    (ρ : Measure ℝ) (l : ℕ) {B a : ℝ}
    (upper : ∀ᵐ v ∂ρ, (∫ η, projectedInformation (l+1) v η*depthCost (l+1) ∂Q) ≤ B)
    (support : ∀ s ∈ 𝓝 a, ρ s ≠ 0) :
    (∫ η, projectedInformation l a η*depthCost l ∂Q) ≤ B := by
  apply projection_upper_of_approximating_slopes Q l
  rw [Filter.frequently_iff]
  intro s hs
  by_contra! never
  have avoid : ∀ᵐ v ∂ρ, v ∉ s := upper.mono fun v hv h => (not_lt_of_ge hv) (never v h)
  exact support s hs (by simpa only [not_not] using ae_iff.1 avoid)

/-- A new slope law can be chosen separately at each mark. The same Q
appears on both sides, including when the two slope laws are singular. -/
theorem projection_upper_for_supported_directions (Q : Measure PlanarLaw) [IsFiniteMeasure Q]
    (ρ ω : Measure ℝ) [IsProbabilityMeasure ω] (l : ℕ) {B : ℝ}
    (upper : ∀ᵐ v ∂ρ, (∫ η, projectedInformation (l+1) v η*depthCost (l+1) ∂Q) ≤ B)
    (support : ∀ᵐ a ∂ω, ∀ s ∈ 𝓝 a, ρ s ≠ 0) :
    (∫ a, ∫ η, projectedInformation l a η*depthCost l ∂Q ∂ω) ≤ B := by
  have hh : Measurable (fun p : ℝ × PlanarLaw => projectedInformation l p.1 p.2*depthCost l) :=
    (measurable_projectedInformation l).mul_const _
  have md := hh.stronglyMeasurable.integral_prod_right' (ν := Q)
  have nonneg : 0 ≤ depthCost l := neg_nonneg.2 (Real.log_nonpos (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)))
  have integ : Integrable (fun a => ∫ η, projectedInformation l a η*depthCost l ∂Q) ω := by
    apply (integrable_const (depthCost l*(Q univ).toReal)).mono' md.aestronglyMeasurable
    apply ae_of_all; intro a
    have bnd (η : PlanarLaw) : ‖projectedInformation l a η*depthCost l‖≤depthCost l := by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (projectedInformation_bounds _ _ _).1 nonneg)]
      exact mul_le_of_le_one_left nonneg (projectedInformation_bounds _ _ _).2
    simpa [mul_comm,Measure.real] using norm_integral_le_of_norm_le_const (μ := Q) (ae_of_all _ bnd)
  simpa using integral_mono_ae integ (integrable_const B)
    (support.mono fun a h => projection_upper_at_support Q ρ l upper h)

/-- Localizing on measurable events of the joint mark/slope law gives
one full-measure set of marks on which every supported slope law works.
The alternative laws need not be selected measurably in the mark. -/
theorem marked_projection_upper_on_support {Z : Type*} [MeasurableSpace Z]
    (m : Measure Z) [IsProbabilityMeasure m] (Q : Kernel Z PlanarLaw) [IsMarkovKernel Q]
    (ρ : Kernel Z ℝ) [IsMarkovKernel ρ] (l : ℕ) {B : ℝ}
    (upper : ∀ E : Set (Z × ℝ), MeasurableSet E →
      (∫ p in E, ∫ η, projectedInformation (l+1) p.2 η*depthCost (l+1) ∂Q p.1 ∂m ⊗ₘ ρ)
        ≤ ∫ _ in E, B ∂m ⊗ₘ ρ) :
    ∀ᵐ z ∂m, ∀ (ω : Measure ℝ) [IsProbabilityMeasure ω],
      (∀ᵐ a ∂ω, ∀ s ∈ 𝓝 a, ρ z s ≠ 0) →
      (∫ a, ∫ η, projectedInformation l a η*depthCost l ∂Q z ∂ω) ≤ B := by
  let k := l+1
  let F (p : Z × ℝ) := ∫ η, projectedInformation k p.2 η*depthCost k ∂Q p.1
  let K : Kernel (Z × ℝ) PlanarLaw := Q.comap (Prod.fst : Z × ℝ → Z) measurable_fst
  have Kmeas : Measurable (fun p : (Z × ℝ) × PlanarLaw =>
      projectedInformation k p.1.2 p.2 * depthCost k) :=
    ((measurable_projectedInformation k).comp (measurable_fst.snd.prodMk measurable_snd)).mul_const _
  have mf : StronglyMeasurable F := Kmeas.stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  have nn : 0 ≤ depthCost k := neg_nonneg.2 (Real.log_nonpos (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)))
  have hF : Integrable F (m ⊗ₘ ρ) := by
    refine (integrable_const (depthCost k)).mono' mf.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have cap (η : PlanarLaw) : ‖projectedInformation k p.2 η*depthCost k‖≤depthCost k := by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (projectedInformation_bounds _ _ _).1 nn)]
      exact mul_le_of_le_one_left nn (projectedInformation_bounds _ _ _).2
    simpa [F] using norm_integral_le_of_norm_le_const (μ := Q p.1) (ae_of_all _ cap)
  have each : ∀ᵐ p ∂m ⊗ₘ ρ, F p ≤ B :=
    ae_le_of_forall_setIntegral_le hF (integrable_const B) fun s hs _ => upper s hs
  filter_upwards [Measure.ae_ae_of_ae_compProd (p := fun p => F p ≤ B) each] with z h
  intro ω prob support
  exact projection_upper_for_supported_directions (Q z) (ρ z) ω l h support

end Takagi
