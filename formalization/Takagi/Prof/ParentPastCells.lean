import Takagi.Prof.PLBasic
import Takagi.ParentPastCells
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindowMass
import Takagi.Prof.FiniteStateLaw
import Takagi.Prof.FullPastLaw
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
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
import Takagi.Prof.ConjugateLocalHeight
import Takagi.Prof.KinkPlacement
import Takagi.Prof.PastEndpoints
import Takagi.Prof.PastWindow
import Takagi.Prof.ConjugateDirectionLaw

/-! # Past half-cells are constant on the parent interval

On the surviving interval at time `j` every past level of the phase at time
`j` stays in one half-period of the tent. The observed pieces of the past
trajectory are exactly these half-periods. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set MeasureTheory

theorem floor_two_add_int (x : ℝ) (k : ℤ) : pidx (x+k) = pidx (x) + PLProfile.N*k :=
  pidx_add_int x k

end Takagi.Prof