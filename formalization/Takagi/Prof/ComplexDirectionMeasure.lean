import Takagi.Prof.PLBasic
import Takagi.ComplexDirectionMeasure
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
import Takagi.ComplexCantorEscape
import Takagi.DirectionDecay

/-! The direction measure for complex conjugates. A single physical parameter
provides both coefficients in the equal-scale joint projection. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set MeasureTheory Filter
open scoped ENNReal Topology

def complexPastSlope (c : ℂ) (q : ℝ) (U : ℕ → ℝ) (x : ℂ) : ℝ :=
  ∑' i : ℕ, q^(i+1)*tentSlope (U (i+1)+(x/c^(i+1)).re)

theorem complexPastSlope_shift (c : ℂ) (q : ℝ) (U : ℕ → ℝ) (x : ℂ) :
    complexPastSlope c q U x=q*complexSlopeSeries c q (fun i => U (i+1)) (x/c) := by
  unfold complexPastSlope complexSlopeSeries
  rw [←tsum_mul_left]; apply tsum_congr; intro i
  rw [pow_succ,pow_succ,div_div,mul_comm c]; ring

end Takagi.Prof