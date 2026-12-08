import Takagi.ComplexPhysicalDirections
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ComplexPlacement
import Takagi.Prof.ComplexRescaling
import Takagi.Prof.ComplexChildren
import Takagi.Prof.ComplexCantorCoding
import Takagi.Prof.ComplexCantorGeometry
import Takagi.Prof.ComplexCantorEscape
import Takagi.Prof.GoodScales
import Takagi.Prof.ZeroPhaseLaw
import Takagi.Prof.ComplexDirectionMeasure
import Takagi.PhaseMarginals

/-! The complex coefficient law at a physical center. On a common disc all
future corrections vanish at every truncation; the *joint* law on that disc
is supported on coefficients attainable under ordinary parameter area. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

def complexCenterSlope (b lam : ℝ) (c : ℂ) (V : PhaseSpace) (N : ℕ) (w : ℂ) : ℝ :=
  let P := complexPastSlope c (b*lam)⁻¹ (fun k => phaseLift (V (-(k:ℤ))))
  P w-P 0+∑ j ∈ Finset.range N, (b*lam)^j *
    (tentSlope (phaseLift (V j)+(c^j*w).re)-tentSlope (phaseLift (V j)))

end Takagi.Prof