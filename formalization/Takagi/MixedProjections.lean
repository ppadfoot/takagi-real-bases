import Takagi.ComponentBounds

/-! The last implication in the planar case, using a common law of
components and a possibly mark-dependent nonatomic direction kernel. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Average projected information of the measures displayed by C e, using
the direction law at e independently of the point and of the displayed measure. -/
def componentProjectionTest {E : Type*} [MeasurableSpace E] (C : Kernel E PlanarPair) [IsMarkovKernel C]
    (W : Kernel E ℝ) [IsMarkovKernel W] (n : ℕ) (e : E) :=
  ∫ a, ∫ η, projectedInformation n a η ∂(C e).fst ∂W e

/-- Wu's countable exceptional set can depend on the ergodic component.
All projected information averages use the displayed measures of that component. -/
theorem wu_mixture_projection_limit {E : Type*} [MeasurableSpace E] (wu : MengWuPlanarProjection)
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C]
    (W : Kernel E ℝ) [IsMarkovKernel W]
    (good : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) ∧ NoAtoms (W e) ∧
      ∀ᵐ p ∂C e, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) :
    Tendsto (fun n => ∫ e, componentProjectionTest C W n e ∂ν) atTop (𝓝 (∫ e, min 1 (cpEntropyDimension (C e)) ∂ν)) := by
  let K : Kernel (E × ℝ) PlanarLaw := C.fst.comap (Prod.fst : E × ℝ → E) measurable_fst
  have m (n : ℕ) : Measurable (componentProjectionTest C W n) := by
    have H : Measurable (fun z : (E × ℝ) × PlanarLaw => projectedInformation n z.1.2 z.2) :=
      (measurable_projectedInformation n).comp (measurable_fst.snd.prodMk measurable_snd)
    have h := H.stronglyMeasurable.integral_kernel_prod_right' (κ := K)
    exact (h.integral_kernel_prod_right' (κ := W)).measurable
  have cap n e : ‖componentProjectionTest C W n e‖≤1 := by
    refine (norm_integral_le_of_norm_le_const (μ := W e) (C := (1:ℝ)) ?_).trans_eq (by simp)
    apply Eventually.of_forall; intro a
    refine (norm_integral_le_of_norm_le_const (μ := (C e).fst) (C := (1:ℝ)) ?_).trans_eq (by simp)
    apply Eventually.of_forall; intro q
    have b := projectedInformation_bounds n a q
    simpa only [Real.norm_eq_abs,abs_of_nonneg b.1] using b.2
  have rate : ∀ᵐ e ∂ν, Tendsto (fun n => componentProjectionTest C W n e) atTop (𝓝 (min 1 (cpEntropyDimension (C e)))) := good.mono fun e h => by
    letI := h.2.2.1
    exact wu_direction_average wu (C e) h.1 h.2.1 h.2.2.2 (W e)
  exact tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun n => (m n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (cap n)) rate

/-- The measured upper estimate upgrades, before using mean dimension
at least one, to exact projected dimension t for almost every component,
almost every direction of that component and almost every displayed law. -/
theorem ae_same_component_projected_rate {E : Type*} [MeasurableSpace E] (wu : MengWuPlanarProjection)
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C] (W : Kernel E ℝ) [IsMarkovKernel W]
    (good : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) ∧ NoAtoms (W e) ∧
      ∀ᵐ p ∂C e, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0)
    {t : ℝ} (ht : 0≤t) (t1 : t≤1)
    (deficit : Tendsto (fun l => ∫ p, blockDeficit t l p ∂(ν ⊗ₘ C).snd) atTop (𝓝 0))
    (upper : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, (∫ e, componentProjectionTest C W n e ∂ν)≤t+ε) :
    ∀ᵐ e ∂ν, t≤cpEntropyDimension (C e) ∧ ∀ᵐ a ∂W e, ∀ᵐ η ∂(C e).fst,
      localProjectionRate (projectionKernel (a,η)) t := by
  obtain ⟨B,hB⟩ := dyadic_one_bounded 2
  have md := (measurable_dyadic_one_entropy 2).stronglyMeasurable.integral_kernel (κ := C.fst)
  have ig := (integrable_const (μ := ν) B).mono' md.aestronglyMeasurable
    (Eventually.of_forall fun e => (norm_integral_le_of_norm_le_const (μ := (C.fst e)) (C := B) (Eventually.of_forall hB)).trans_eq (by simp))
  have gd : Integrable (fun e => cpEntropyDimension (C e)) ν := ig.div_const _
  have low := ae_component_dimension_ge ν C (good.mono fun _ h => ⟨h.1,h.2.1⟩) ht deficit
  have limit := wu_mixture_projection_limit wu ν C W good
  have ub : (∫ e, min 1 (cpEntropyDimension (C e)) ∂ν) ≤ t := by
    apply le_of_forall_pos_le_add; intro ε hε; exact le_of_tendsto limit (upper ε hε)
  filter_upwards [low,good,ae_truncated_dimension_eq ν gd t1 low ub] with e le h eq
  refine ⟨le,?_⟩
  letI := h.2.2.1
  obtain ⟨A,count,rate⟩ := wu (C e) h.1 h.2.1 h.2.2.2
  filter_upwards [count.ae_not_mem (W e)] with a ha
  exact eq ▸ rate a ha

/-- The measured projection upper bound, the mean one-bit estimate and the
vanishing deficit imply t=1 for the same mixture. Wu is an explicit input. -/
theorem height_one_of_same_law_projection_bound {E : Type*} [MeasurableSpace E] (wu : MengWuPlanarProjection)
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C] (W : Kernel E ℝ) [IsMarkovKernel W]
    (good : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) ∧ NoAtoms (W e) ∧
      ∀ᵐ p ∂C e, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0)
    {t : ℝ} (ht : 0≤t) (t1 : t≤1)
    (deficit : Tendsto (fun l => ∫ p, blockDeficit t l p ∂(ν ⊗ₘ C).snd) atTop (𝓝 0))
    (mean : Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.1 ∂(ν ⊗ₘ C).snd)
    (upper : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, (∫ e, componentProjectionTest C W n e ∂ν)≤t+ε) : t=1 := by
  let H (p : PlanarPair) := dyadicEntropy 1 p.1
  have mh : Measurable H := (measurable_dyadic_one_entropy 2).comp measurable_fst
  obtain ⟨B,hB⟩ := dyadic_one_bounded 2
  have int : Integrable (fun p : E × PlanarPair => H p.2) (ν ⊗ₘ C) :=
    (integrable_const B).mono' (mh.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun p => hB p.2.1)
  have eH e : (∫ p, H p ∂C e) = ∫ η, dyadicEntropy 1 η ∂(C e).fst :=
    (integral_map measurable_fst.aemeasurable (measurable_dyadic_one_entropy 2).aestronglyMeasurable).symm
  have eq : (∫ p, H p ∂(ν ⊗ₘ C).snd)=∫ e, (∫ η, dyadicEntropy 1 η ∂(C e).fst) ∂ν := by
    rw [←funext eH]
    exact (integral_map measurable_snd.aemeasurable mh.aestronglyMeasurable).trans (Measure.integral_compProd int)
  have ig : Integrable (fun e => ∫ p, H p ∂C e) ν := (integrable_const B).mono'
    mh.stronglyMeasurable.integral_kernel.aestronglyMeasurable (Eventually.of_forall fun e =>
    (norm_integral_le_of_norm_le_const (μ := C e) (Eventually.of_forall fun p => hB p.1)).trans_eq (by simp))
  rw [funext eH] at ig
  apply height_one_of_component_estimates ν (ig.div_const _) t1
    (ae_component_dimension_ge ν C (good.mono fun _ h => ⟨h.1,h.2.1⟩) ht deficit)
  · change 1≤∫ e, (∫ η, dyadicEntropy 1 η ∂(C e).fst)/Real.log 2 ∂ν
    rw [integral_div,le_div_iff₀ (Real.log_pos (by norm_num)),one_mul,←eq]; exact mean
  · have limit := wu_mixture_projection_limit wu ν C W good
    apply le_of_forall_pos_le_add; intro ε hε
    exact le_of_tendsto limit (upper ε hε)

end Takagi
