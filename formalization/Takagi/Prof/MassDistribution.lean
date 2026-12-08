import Takagi.Prof.Basic
import Takagi.MassDistribution
import Takagi.Prof.MeasureUpper

/-! The mass-distribution step, adapted from the author's Weierstrass
formalization. The small-radius threshold may depend on the center. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

private theorem open_ball_mass_eventually {μ : Measure ℂ} {x : ℂ} {s d : ℝ}
    (hd : Tendsto (fun r : ℝ => Real.log (μ (Metric.ball x r)).toReal / Real.log r)
      (𝓝[>] 0) (𝓝 d)) (hs : s < d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (Metric.ball x r)).toReal ≤ r ^ s := by
  filter_upwards [hd.eventually (eventually_gt_nhds hs), Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
    with r hr hr01
  by_cases hm : (μ (Metric.ball x r)).toReal = 0
  · rw [hm]
    exact Real.rpow_nonneg hr01.1.le _
  · have hpos := (ENNReal.toReal_nonneg (a := μ (Metric.ball x r))).lt_of_ne' hm
    apply (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hr01.1 _)).mp
    rw [Real.log_rpow hr01.1]
    exact ((lt_div_iff_of_neg (Real.log_neg hr01.1 hr01.2)).mp hr).le

private theorem closed_ball_mass_of_open_bounds (μ : Measure ℂ) [IsFiniteMeasure μ]
    (x : ℂ) {s δ r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hrδ : r < δ)
    (hb : ∀ a ∈ Ioo 0 δ, (μ (Metric.ball x a)).toReal ≤ a ^ s) :
    μ (EMetric.closedBall x (ENNReal.ofReal r)) ≤ ENNReal.ofReal r ^ s := by
  rw [Metric.emetric_closedBall hr, ENNReal.ofReal_rpow_of_nonneg hr hs]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Metric.closedBall x r))]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => (μ (Metric.closedBall x r)).toReal)
    (b := 𝓝[>] r) tendsto_const_nhds
    ((Real.continuous_rpow_const hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT hrδ] with a ha
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Metric.closedBall_subset_ball ha.1))).trans (hb a ⟨hr.trans_lt ha.1, ha.2⟩)

/-- The normalized pushforward gives the graph outer mass one on every
bounded parameter set having nonempty interior. -/
theorem graphMeasure_self {b lam : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1)
    (phase : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) (hbd : Bornology.IsBounded I) :
    graphMeasure b lam phase I (graph b lam phase I) = 1 := by
  letI := graphMeasure_probability (b:=b) hl h1 phase hi hbd
  refine le_antisymm ((measure_mono (subset_univ _)).trans (measure_univ.le)) ?_
  have h := Measure.le_map_apply_image (μ := (volume I)⁻¹ • volume.restrict I)
    (graphMap_continuous hl h1 b phase).measurable.aemeasurable I
  rw [Measure.smul_apply, Measure.restrict_apply_self, smul_eq_mul,
    ENNReal.inv_mul_cancel (Measure.measure_pos_of_nonempty_interior volume hi).ne'
      (hbd.measure_lt_top (μ := volume)).ne] at h
  exact h

/-- On a bounded interval, the lower local ball estimate missing from Theorem A
suffices for both of its conclusions, including the graph lower bound. -/
theorem supercritical_conclusions_iff_lower {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam)
    (h1 : lam < 1) (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty)
    (hI : Bornology.IsBounded I) :
    let d := 2 + Real.log lam / Real.log b
    (dimH (graph b lam p I) = ENNReal.ofReal d ∧ ExactDimensional (graphMeasure b lam p I) d) ↔
      ∀ᵐ z ∂graphMeasure b lam p I, ∀ s : ℝ, s < d → ∀ᶠ r : ℝ in 𝓝[>] 0,
        s ≤ Real.log ((graphMeasure b lam p I) (Metric.ball z r)).toReal / Real.log r := by
  constructor
  · intro h
    exact (graphMeasure_exact_iff_lower hb hs h1 p hi hI).mp h.2
  · intro h
    have hex := (graphMeasure_exact_iff_lower hb hs h1 p hi hI).mpr h
    have hl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
    letI := graphMeasure_probability (b:=b) hl.le h1 p hi hI
    have full := graphMeasure_self (b:=b) hl.le h1 p hi hI
    exact ⟨le_antisymm (graph_dim_supercritical_upper hb hs h1 p I)
      (hex.le_dimH_of_positive_mass (full ▸ one_ne_zero)), hex⟩

end Takagi.Prof