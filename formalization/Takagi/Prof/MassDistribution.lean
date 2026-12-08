import Takagi.Prof.PLBasic
import Takagi.Prof.OrbitHarmonic
import Takagi.MassDistribution
import Takagi.Prof.Series
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper

/-! The mass-distribution step, adapted from the author's Weierstrass
formalization. The small-radius threshold may depend on the center. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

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