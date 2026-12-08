import Takagi.ConjugateDirectionLaw
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.GoodScales
import Takagi.Prof.ZeroPhaseLaw
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.StripMass
import Takagi.Prof.WitnessGrid
import Takagi.Prof.DyadicTransfer
import Takagi.Prof.WindowSquare
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.Prof.TransferDensity
import Takagi.Prof.SharpTransfer
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ConjugateLocalHeight
import Takagi.DirectionDecay

/-! A nonatomic direction law in the essential support of the physical
coefficient. On a mark-dependent interval around zero the finite future
correction is identically zero at every level, including the early ones. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

theorem slope_of_circle_eq {x y : ℝ} (eq : (x:PhaseCircle)=(y:PhaseCircle)) :
    tentSlope x=tentSlope y := by
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 eq)
  have ex : (k:ℝ)=x-y := by simpa [zsmul_eq_mul] using hk
  rw [show x=y+(k:ℝ) by linarith only [ex],tentSlope_add_int]

end Takagi.Prof