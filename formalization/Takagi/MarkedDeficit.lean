import Takagi.ErgodicMarkLift

/-! Locating one mark at which the deficit vanishes and mean entropy reaches one bit. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Ordinary CP decomposition implies convergence of the local deficit before
integrating over the marks. Nonnegativity then localizes the zero global limit. -/
theorem ae_zero_mark_deficit {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (Q : Kernel Z PlanarPair) [IsMarkovKernel Q] (dec : PlanarCPErgodicDecomposition)
    (cp : ∀ᵐ z ∂μ, DyadicCP (Q z)) {t : ℝ} (tp : 0≤t)
    (zero : Tendsto (fun n => ∫ p, blockDeficit t n p.2 ∂(μ ⊗ₘ Q)) atTop (𝓝 0)) :
    ∀ᵐ z ∂μ, Tendsto (fun n => ∫ p, blockDeficit t n p ∂Q z) atTop (𝓝 0) := by
  let f n z := ∫ p, blockDeficit t n p ∂Q z
  have bound n p : ‖blockDeficit t n p‖≤t := by
    have H := blockDeficit_bounds tp n p; simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  have bnd n z : ‖f n z‖≤t := (norm_integral_le_of_norm_le_const (μ := Q z) (ae_of_all _ (bound n))).trans_eq (by simp)
  have ex (z : Z) (hz : DyadicCP (Q z)) : ∃ c : ℝ, Tendsto (fun n => f n z) atTop (𝓝 c) := by
    obtain ⟨ν,C,mC,same,good⟩ := dec (Q z) hz
    letI := mC
    exact ⟨_,by simpa only [same,f] using mixture_deficit_limit (ν : Measure PlanarPair) C good tp⟩
  classical
  let g (z : Z) : ℝ := if h : DyadicCP (Q z) then (ex z h).choose else 0
  have conv : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 (g z)) := cp.mono fun z h =>
    by simpa only [g,dif_pos h] using (ex z h).choose_spec
  have mf n : Measurable (f n) := (measurable_blockDeficit t n).stronglyMeasurable.integral_kernel.measurable
  have ig : Integrable g μ := (integrable_const t).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (mf n).aestronglyMeasurable) conv)
    (conv.mono fun z h => le_of_tendsto h.norm (Eventually.of_forall (fun n => bnd n z)))
  have lim := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => t)
    (fun n => (mf n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (bnd n)) conv
  have eq n : (∫ p, blockDeficit t n p.2 ∂(μ ⊗ₘ Q))=∫ z, f n z ∂μ :=
    Measure.integral_compProd ((integrable_const t).mono' ((measurable_blockDeficit t n).comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => bound n p.2))
  have gz := tendsto_nhds_unique lim (zero.congr eq)
  have nonneg : 0≤ᵐ[μ] g := conv.mono fun z h => ge_of_tendsto h (Eventually.of_forall fun n =>
    integral_nonneg (fun p => (blockDeficit_bounds tp n p).1))
  have ae := (integral_eq_zero_iff_of_nonneg_ae nonneg ig).1 gz
  filter_upwards [conv,ae] with z h e; simpa only [e,Pi.zero_apply] using h

/-- A full-measure family of marks contains one with mean entropy at least one bit. -/
theorem exists_mark_one_bit {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (Q : Kernel Z PlanarPair) [IsMarkovKernel Q] {p : Z → Prop} (good : ∀ᵐ z ∂μ, p z)
    (mean : Real.log 2≤∫ v, dyadicEntropy 1 v.2.1 ∂(μ ⊗ₘ Q)) :
    ∃ z, p z ∧ Real.log 2≤∫ v, dyadicEntropy 1 v.1 ∂Q z := by
  let H (z : Z) := ∫ v, dyadicEntropy 1 v.1 ∂Q z
  have m : Measurable (fun p : PlanarPair => dyadicEntropy 1 p.1) := (measurable_dyadic_one_entropy 2).comp measurable_fst
  obtain ⟨B,hB⟩ := dyadic_one_bounded 2
  have int : Integrable (fun v : Z × PlanarPair => dyadicEntropy 1 v.2.1) (μ ⊗ₘ Q) :=
    (integrable_const B).mono' (m.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun v => hB v.2.1)
  have ih : Integrable H μ := (integrable_const B).mono' m.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    (ae_of_all _ fun z => (norm_integral_le_of_norm_le_const (μ := Q z) (ae_of_all _ fun v => hB v.1)).trans_eq (by simp))
  rw [Measure.integral_compProd int] at mean
  by_contra! contra
  have lt : ∀ᵐ z ∂μ, H z < Real.log 2 := good.mono fun z hz => contra z hz
  have nn : ∀ᵐ z ∂μ, 0≤Real.log 2-H z := lt.mono fun z h => sub_nonneg.2 h.le
  have zero : (∫ z, Real.log 2-H z ∂μ)=0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae nn)
    rw [integral_sub (integrable_const _) ih]
    simpa using sub_nonpos.2 mean
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn ((integrable_const _).sub ih)).1 zero
  obtain ⟨z,hz,he⟩ := (lt.and eq).exists
  change H z<Real.log 2 at hz
  change Real.log 2-H z=0 at he
  linarith

end Takagi
