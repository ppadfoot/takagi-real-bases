import Takagi.Prof.PLBasic
import Takagi.Prof.OrbitHarmonic
import Takagi.Measure
import Takagi.Prof.Series
import Takagi.Prof.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

def graphMap (b lam : ℝ) (phase : ℕ → ℝ) (x : ℝ) : ℂ := ⟨x, series b lam phase x⟩

def graphMeasure (b lam : ℝ) (phase : ℕ → ℝ) (I : Set ℝ) : Measure ℂ :=
  Measure.map (graphMap b lam phase) ((volume I)⁻¹ • volume.restrict I)

theorem graphMap_continuous {lam : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1) (b : ℝ) (p : ℕ → ℝ) :
    Continuous (graphMap b lam p) := by
  change Continuous (fun x : ℝ => (⟨x, series b lam p x⟩ : ℂ))
  simp only [Complex.mk_eq_add_mul_I]
  exact Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp (continuous_series hl h1 b p)).mul continuous_const)

theorem graphMeasure_probability {b lam : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    IsProbabilityMeasure (graphMeasure b lam p I) := by
  constructor
  rw [graphMeasure, Measure.map_apply (graphMap_continuous hl h1 b p).measurable MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Measure.measure_pos_of_nonempty_interior volume hi).ne' (hI.measure_lt_top (μ:=volume)).ne

end Takagi.Prof