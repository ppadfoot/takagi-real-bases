import Takagi.Prof.PLBasic
import Takagi.MarkedFlip
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindow
import Takagi.Prof.PastWindowMass
import Takagi.Prof.FiniteStateLaw
import Takagi.Prof.FullPastLaw
import Takagi.Prof.PastEndpoints
import Takagi.Prof.ParentSampling
import Takagi.Prof.LabelledSampling
import Takagi.Prof.HeightEntropy
import Takagi.Prof.StationaryCoding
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
import Takagi.Prof.HeightPower
import Takagi.Prof.IntervalHeightBound
import Takagi.Prof.TrajectoryEntropy
import Takagi.Prof.PrefixGraphLaw
import Takagi.Prof.HeightWindowSampling
import Takagi.Prof.PhaseHeightDimension
import Takagi.Prof.HeightGridEntropy
import Takagi.Prof.HorizontalGridEntropy
import Takagi.Prof.PlanarEntropyWindow
import Takagi.Prof.PrefixEntropyWindow
import Takagi.Prof.RandomPrefixInformation
import Takagi.Prof.LongPlanarWindow
import Takagi.Prof.PlanarCP
import Takagi.Prof.VerticalRefinement
import Takagi.Prof.ComponentDeficit
import Takagi.Prof.PlanarCPLower
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.PieceHeight
import Takagi.ResampledHeight

/-! The explicit exponential resampling directions, measured at the
actual centers and expressed in the marked chart of the CP limit. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem torus_recenter {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (V : PhaseSpace) (x h : ℝ) :
    torusHeight b lam (V+translationOrbit b x) h = torusHeight b lam V (x+h) - torusHeight b lam V x := by
  let U j := phaseLift (V j)
  have e : (fun j => (U j : PhaseCircle))=V := funext fun j => (phaseLift_spec _).2
  have E : (fun j => (physical U b x j : PhaseCircle))=V+translationOrbit b x := by
    rw [←e]; funext j; exact AddCircle.coe_add ..
  rw [←E,←e,torusHeight_of_real,torusHeight_of_real,torusHeight_of_real]
  exact height_translate tent_lipschitz tent_norm_le hb hs h1 U x h

end Takagi.Prof