import Takagi.HPieceEvent

/-! # From eventwise bounds at variable slopes to supported directions

If for almost every parameter the projected information at the slope
selected by the parameter is bounded on every mark event, then at almost
every mark every direction in the essential support of the slope law obeys
the bound one level lower. The direction law may be singular with respect
to the parameter law. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb weakLawNonempty

variable {a : ℕ}

/-- Eventwise integral bounds for a variable direction give pointwise bounds. -/
theorem h_score_on_events {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (Q : Kernel Z (HPair a)) [IsMarkovKernel Q] (l : ℕ) {θ : Z → HSpace a} (mθ : Measurable θ) (C : ℝ)
    (bound : ∀ B, MeasurableSet B →
      (∫ p in Prod.fst ⁻¹' B, hProjectedInformation l (θ p.1) p.2.1 * depthCost l ∂μ ⊗ₘ Q) ≤ μ.real B * C) :
    ∀ᵐ z ∂μ, hMarkProjectionScore l (θ z) (Q z) ≤ C := by
  let f (p : Z × HPair a) := hProjectedInformation l (θ p.1) p.2.1 * depthCost l
  have lp : 0 ≤ depthCost l := neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have fb (p : Z × HPair a) : ‖f p‖ ≤ depthCost l := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hProjectedInformation_bounds ..).1 lp)]
    exact mul_le_of_le_one_left lp (hProjectedInformation_bounds ..).2
  have mf : Measurable f :=
    (measurable_hProjectedInformation_gen l (mθ.comp measurable_fst) measurable_snd.fst).mul_const _
  let g (z : Z) := ∫ q, f (z, q) ∂Q z
  have mg : Measurable g := mf.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have ig : Integrable g μ := by
    apply (integrable_const (depthCost l)).mono' mg.aestronglyMeasurable
    exact ae_of_all _ fun z => (norm_integral_le_of_norm_le_const (μ := Q z) (ae_of_all _ fun q => fb (z, q))).trans_eq
      (by simp)
  have iF : Integrable f (μ ⊗ₘ Q) := (integrable_const _).mono' mf.aestronglyMeasurable (ae_of_all _ fb)
  have eqg (z : Z) : hMarkProjectionScore l (θ z) (Q z) = g z := rfl
  simp_rw [eqg]
  apply ae_le_of_forall_setIntegral_le ig (integrable_const C)
  intro B mb _
  have eql : B ×ˢ (univ : Set (HPair a)) = Prod.fst ⁻¹' B := by ext; simp
  have J := Measure.setIntegral_compProd (μ := μ) (κ := Q) mb (MeasurableSet.univ (α := HPair a)) iF.integrableOn
  rw [eql] at J
  simp only [Measure.restrict_univ] at J
  rw [setIntegral_const]
  change (∫ z in B, g z ∂μ) ≤ _
  rw [show (∫ z in B, g z ∂μ) = (∫ p in Prod.fst ⁻¹' B, f p ∂μ ⊗ₘ Q) from J.symm]
  rw [smul_eq_mul]; exact bound B mb

/-- On one full set of marks, every direction in the essential support of the
slope law satisfies the bound, one level lower. -/
theorem h_marked_supported_slope_bound {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    (μ : Measure Z) [IsProbabilityMeasure μ] (Q : Kernel Z (HPair a)) [IsMarkovKernel Q]
    (ρ : Measure U) [IsProbabilityMeasure ρ] {Θ : Z × U → HSpace a} (mΘ : Measurable Θ) (C : ℕ → ℝ)
    (upper : ∀ᵐ v ∂ρ, ∀ l : ℕ, ∀ B : Set Z, MeasurableSet B →
      (∫ p in Prod.fst ⁻¹' B, hProjectedInformation l (Θ (p.1, v)) p.2.1 * depthCost l ∂μ ⊗ₘ Q) ≤
        μ.real B * C l) :
    ∀ᵐ z ∂μ, ∀ θ : HSpace a, (∀ e ∈ 𝓝 θ, (ρ.map (fun v => Θ (z, v))) e ≠ 0) →
      ∀ l, hMarkProjectionScore l θ (Q z) ≤ C (l+1) := by
  let test (l : ℕ) (z : Z) (v : U) := hMarkProjectionScore l (Θ (z, v)) (Q z) ≤ C l
  have lp (l : ℕ) : 0 ≤ depthCost l :=
    neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have msc (l : ℕ) : Measurable (fun q : Z × U => hMarkProjectionScore l (Θ q) (Q q.1)) := by
    let K : Kernel (Z × U) (HPair a) := Q.comap Prod.fst measurable_fst
    have mf : Measurable (fun p : (Z × U) × HPair a => hProjectedInformation l (Θ p.1) p.2.1 * depthCost l) :=
      (measurable_hProjectedInformation_gen l (mΘ.comp measurable_fst) measurable_snd.fst).mul_const _
    exact mf.stronglyMeasurable.integral_kernel_prod_right' (κ := K) |>.measurable
  have point (l : ℕ) : ∀ᵐ z ∂μ, ∀ᵐ v ∂ρ, test l z v := by
    have mset : MeasurableSet {q : Z × U | test l q.1 q.2} := measurableSet_le (msc l) measurable_const
    apply (Measure.ae_ae_comm (μ := μ) (ν := ρ) (p := test l) mset).2
    filter_upwards [upper] with v hv
    exact h_score_on_events μ Q l (mΘ.comp (measurable_id.prodMk measurable_const)) (C l) (hv l)
  have all : ∀ᵐ z ∂μ, ∀ᵐ v ∂ρ, ∀ l, test l z v := by
    filter_upwards [ae_all_iff.2 point] with z hz
    exact ae_all_iff.2 hz
  filter_upwards [all] with z good θ supp l
  have move (n : ℕ) (w : HSpace a) : hMarkProjectionScore n w (Q z) =
      ∫ η, hProjectedInformation n w η * depthCost n ∂(Q z).fst :=
    (integral_map measurable_fst.aemeasurable
      ((measurable_hProjectedInformation_gen n measurable_const measurable_id).mul_const _).aestronglyMeasurable).symm
  have mΘz : Measurable (fun v => Θ (z, v)) := mΘ.comp (measurable_const.prodMk measurable_id)
  have frequent : ∃ᶠ w in 𝓝 θ, (∫ η, hProjectedInformation (l+1) w η * depthCost (l+1) ∂(Q z).fst) ≤ C (l+1) := by
    rw [Filter.frequently_iff]; intro e he
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 he
    have pos := supp (ball θ r) (ball_mem_nhds θ hr)
    rw [Measure.map_apply mΘz measurableSet_ball] at pos
    obtain ⟨v, hv, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos (ae_restrict_of_ae good)
    refine ⟨Θ (z, v), hball hv, ?_⟩
    rw [← move]; exact hg (l+1)
  rw [move]
  exact h_projection_upper_of_approximating_slopes (Q z).fst l frequent

end Takagi
