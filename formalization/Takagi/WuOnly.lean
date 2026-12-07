import Takagi.CPErgodicDecomposition
import Takagi.PlanarStationaryHeight
import Takagi.GoldenHeightOne

/-! # The planar cases of Theorem A from Meng Wu's projection theorem alone

`PlanarCPErgodicDecomposition` is proved in `Takagi.CPErgodicDecomposition`.
Every result below therefore keeps a single external hypothesis,
`MengWuPlanarProjection`. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory

/-- The marked decomposition used by the exponential example, now unconditional. -/
theorem markedPlanarCPDecomposition (Z : Type*) [MeasurableSpace Z] :
    MarkedPlanarCPDecomposition Z :=
  lift_ordinary_cp_decomposition planarCPErgodicDecomposition

/-- Theorem A at every transcendental real base, every supercritical
amplitude and every prescribed phase, given only Wu's projection theorem. -/
theorem transcendental_graph_of_wu {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (ht : Transcendental ℤ b) (wu : MengWuPlanarProjection)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph b lam p I)=ENNReal.ofReal (2+Real.log lam/Real.log b) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure b lam p I) (2+Real.log lam/Real.log b)) :=
  transcendental_graph_of_wu_and_decomposition hb hs hl ht wu planarCPErgodicDecomposition p hi

/-- Theorem A at the golden ratio for every supercritical amplitude and every
prescribed phase, given only Wu's projection theorem. -/
theorem golden_prescribed_phase_sharp_of_wu (wu : MengWuPlanarProjection)
    {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) (p : ℕ → ℝ)
    {I : Set ℝ} (hi : (interior I).Nonempty) :
    let d := 2+Real.log lam/Real.log goldenRatio
    dimH (graph goldenRatio lam p I)=ENNReal.ofReal d ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure goldenRatio lam p I) d) :=
  golden_prescribed_phase_sharp wu planarCPErgodicDecomposition hs h1 p hi

/-- The golden 5/4 example for every prescribed phase, given only Wu's theorem. -/
theorem golden_five_fourths_every_phase_of_wu (wu : MengWuPlanarProjection)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph goldenRatio (goldenRatio^(-(3/4:ℝ))) p I)=ENNReal.ofReal (5/4) ∧
      (Bornology.IsBounded I →
        ExactDimensional (graphMeasure goldenRatio (goldenRatio^(-(3/4:ℝ))) p I) (5/4)) :=
  golden_five_fourths_every_phase wu planarCPErgodicDecomposition p hi

/-- The exponential 3/2 example for every prescribed phase, given only Wu's theorem. -/
theorem exp_four_all_phases_of_wu (wu : MengWuPlanarProjection)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph (Real.exp 4) (Real.exp (-2)) p I)=ENNReal.ofReal (3/2) ∧
    (Bornology.IsBounded I → ExactDimensional (graphMeasure (Real.exp 4) (Real.exp (-2)) p I) (3/2)) :=
  exp_four_all_phases_of_wu_and_decomposition wu (markedPlanarCPDecomposition _) p hi

end Takagi
