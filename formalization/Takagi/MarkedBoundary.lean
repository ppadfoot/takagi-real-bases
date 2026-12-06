import Takagi.MarkedDyadicWindows
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Borel resampling, zero boundary mass and positive mass of the
observed cell for the adapted conditional distributions. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Sampling the displayed probability is a Borel kernel for the weak topology. -/
noncomputable def resampleLaw : Kernel (ProbabilityMeasure X) X where
  toFun := Subtype.val
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq isPiSystem_isOpen
    intro U hU
    apply LowerSemicontinuous.measurable
    exact lowerSemicontinuous_iff_le_liminf.2 fun p =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μ := p) tendsto_id hU

instance : IsMarkovKernel (resampleLaw (X := X)) := ⟨fun p => p.2⟩

/-- Adaptation for continuous tests identifies the entire joint Borel law. -/
theorem AdaptedPairLaw.disintegrate {P : Measure (ProbabilityMeasure X × X)} [IsProbabilityMeasure P]
    (h : AdaptedPairLaw P) : P = P.fst ⊗ₘ resampleLaw := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have int : Integrable f (P.fst ⊗ₘ resampleLaw) := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [Measure.integral_compProd int]
  have mm : Measurable (fun p : ProbabilityMeasure X => ∫ y, f (p,y) ∂resampleLaw p) :=
    f.continuous.stronglyMeasurable.integral_kernel_prod_right'.measurable
  rw [Measure.fst,integral_map measurable_fst.aemeasurable mm.aestronglyMeasurable]
  exact h f.toContinuousMap

/-- Under an adapted law the sampled point almost surely belongs only to
positive-mass members of any specified countable Borel family. -/
theorem AdaptedPairLaw.positive_cells {P : Measure (ProbabilityMeasure X × X)} [IsProbabilityMeasure P]
    (h : AdaptedPairLaw P) (cells : ℕ → Set X) (mc : ∀ i, MeasurableSet (cells i)) :
    ∀ᵐ p ∂P, ∀ i, p.2 ∈ cells i → 0 < p.1.val (cells i) := by
  rw [ae_all_iff]
  intro i
  have m : Measurable (fun p : ProbabilityMeasure X => p.val (cells i)) :=
    Kernel.measurable_coe resampleLaw (mc i)
  rw [h.disintegrate]
  apply Measure.ae_compProd_of_ae_ae
  · simp only [imp_iff_not_or]
    exact (measurable_snd (mc i)).compl.union ((measurableSet_lt (measurable_const (a := 0)) m).preimage measurable_fst)
  · apply Eventually.of_forall; intro η
    by_cases hz : η.val (cells i) = 0
    · exact (measure_zero_iff_ae_nmem.mp hz).mono (fun x hx hc => (hx hc).elim)
    · exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.2 hz

/-- A Borel set avoided by the point is null for almost every displayed measure. -/
theorem AdaptedPairLaw.null_set {P : Measure (ProbabilityMeasure X × X)} [IsProbabilityMeasure P]
    (h : AdaptedPairLaw P) (D : Set X) (avoid : ∀ᵐ p ∂P, p.2 ∉ D) :
    ∀ᵐ p ∂P, p.1.val D = 0 := by
  have eq := h.disintegrate
  have avoid' : ∀ᵐ p ∂P.fst ⊗ₘ resampleLaw, p.2 ∉ D := eq ▸ avoid
  have each : ∀ᵐ η ∂P.fst, η.val D = 0 := (Measure.ae_ae_of_ae_compProd avoid').mono
    fun _ hη => measure_zero_iff_ae_nmem.mpr hη
  exact ae_of_ae_map measurable_fst.aemeasurable each

omit [CompactSpace X] in
/-- An unchanged point marginal at each window remains the point marginal
of the marked limiting law averaged over the marks. -/
theorem MarkedSampleLimit.point_marginal {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z}
    {Yₙ : ℕ → Ω → Y} {k : ℕ → ℕ} {Q : Kernel Z Y} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Yₙ k Q) (v : C(Y,X)) (ρ : Measure X)
    (same : ∀ n, MeasurePreserving (fun x => v (Yₙ n x)) μ ρ) :
    (μ.map z ⊗ₘ Q).map (fun p => v p.2) = ρ := by
  letI : IsProbabilityMeasure ρ := (same 0).map_eq ▸ isProbabilityMeasure_map (same 0).measurable.aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (f.toContinuousMap.comp v)
  have H := lim (fun _ => 1) measurable_const (integrable_const _) g
  simp only [one_mul] at H
  have eq (n : ℕ) : (∫ x, g (Yₙ n x) ∂μ) = ∫ y, f y ∂ρ :=
    by rw [←(same n).map_eq,integral_map (same n).measurable.aemeasurable f.continuous.aestronglyMeasurable]; rfl
  rw [integral_map (φ := fun p : Z × Y => v p.2) (v.continuous.measurable.comp measurable_snd).aemeasurable f.continuous.aestronglyMeasurable]
  apply tendsto_nhds_unique H
  exact tendsto_const_nhds.congr (fun n => (eq _).symm)

end Takagi
