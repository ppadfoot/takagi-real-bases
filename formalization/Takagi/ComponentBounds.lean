import Takagi.LimitDeficit

/-! Reading the two planar dimension tests on the same mixing law. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem component_test_limit {t : ℝ} (ht : 0≤t) {P : Measure PlanarPair} (cp : DyadicCP P)
    (erg : Ergodic dyadicMagnify P) : Tendsto (fun n => ∫ p, blockDeficit t n p ∂P) atTop
      (𝓝 (max 0 (t-cpEntropyDimension P))) := by
  letI := cp.1
  have ae : ∀ᵐ p ∂P, Tendsto (fun n => blockDeficit t n p) atTop (𝓝 (max 0 (t-cpEntropyDimension P))) := by
    filter_upwards [ergodic_cp_dyadic_information_rate cp erg] with p rate
    simpa only [blockDeficit,cpEntropyDimension,div_mul_eq_div_div] using
      (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := t)).sub (rate.div_const (Real.log 2)))
  have dom n p : ‖blockDeficit t n p‖≤t := by
    have h := blockDeficit_bounds ht n p
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  simpa using tendsto_integral_of_dominated_convergence (μ := P) (fun _ => t)
    (fun n => (measurable_blockDeficit t n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (dom n)) ae

/-- The expected deficit always converges on an ergodic CP mixture. -/
theorem mixture_deficit_limit {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (C : Kernel E PlanarPair) [IsMarkovKernel C] (erg : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e))
    {t : ℝ} (ht : 0≤t) :
    Tendsto (fun n => ∫ p, blockDeficit t n p ∂(ν ⊗ₘ C).snd) atTop
      (𝓝 (∫ e, max 0 (t-cpEntropyDimension (C e)) ∂ν)) := by
  let D n e := ∫ p, blockDeficit t n p ∂C e
  have md n : Measurable (D n) := ((measurable_blockDeficit t n).stronglyMeasurable.integral_kernel).measurable
  have dom n p : ‖blockDeficit t n p‖≤t := by
    have h := blockDeficit_bounds ht n p
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have bound n e : ‖D n e‖≤t := (norm_integral_le_of_norm_le_const (μ := C e) (Eventually.of_forall (dom n))).trans_eq (by simp)
  have lim := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => t)
    (fun n => (md n).aestronglyMeasurable) (integrable_const _) (fun n => Eventually.of_forall (bound n))
    (erg.mono fun e h => component_test_limit ht h.1 h.2)
  have eq n : (∫ e, D n e ∂ν) = ∫ p, blockDeficit t n p ∂(ν ⊗ₘ C).snd := by
    change _ = ∫ p, blockDeficit t n p ∂Measure.map Prod.snd (ν ⊗ₘ C)
    rw [integral_map measurable_snd.aemeasurable (measurable_blockDeficit t n).aestronglyMeasurable]
    apply (Measure.integral_compProd (f := fun p : E × PlanarPair => blockDeficit t n p.2) _).symm
    exact (integrable_const t).mono' ((measurable_blockDeficit t n).comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => dom n p.2)
  exact lim.congr eq

/-- For every ergodic CP decomposition of a measure with vanishing
block deficit, almost every individual component has dimension at least t. -/
theorem ae_component_dimension_ge {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (C : Kernel E PlanarPair) [IsMarkovKernel C] (erg : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e))
    {t : ℝ} (ht : 0≤t) (zero : Tendsto (fun l => ∫ p, blockDeficit t l p ∂(ν ⊗ₘ C).snd) atTop (𝓝 0)) :
    ∀ᵐ e ∂ν, t≤cpEntropyDimension (C e) := by
  let D n e := ∫ p, blockDeficit t n p ∂C e
  have md n : Measurable (D n) := ((measurable_blockDeficit t n).stronglyMeasurable.integral_kernel).measurable
  have dom n p : ‖blockDeficit t n p‖≤t := by
    have h := blockDeficit_bounds ht n p
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have bound n e : ‖D n e‖≤t := (norm_integral_le_of_norm_le_const (μ := C e) (Eventually.of_forall (dom n))).trans_eq (by simp)
  have z := tendsto_nhds_unique (mixture_deficit_limit ν C erg ht) zero
  have rate : ∀ᵐ e ∂ν, Tendsto (fun n => D n e) atTop (𝓝 (max 0 (t-cpEntropyDimension (C e)))) :=
    erg.mono fun e h => component_test_limit ht h.1 h.2
  have it := (integrable_const (μ := ν) t).mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (md n).aestronglyMeasurable) rate)
    (rate.mono fun e h => le_of_tendsto h.norm (Eventually.of_forall fun n => bound n e))
  have ae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun e => le_max_left 0 (t-cpEntropyDimension (C e))) it).1 z
  exact ae.mono fun e h => sub_nonpos.mp (le_trans (le_max_right ..) (le_of_eq h))

end Takagi
