import Takagi.Prof.PLBasic
import Takagi.LiftedSample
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
import Takagi.Prof.ComplexDirectionMeasure
import Takagi.Prof.GoodScales
import Takagi.Prof.ComplexPhysicalDirections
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
import Takagi.Prof.ConjugateDirectionLaw
import Takagi.Prof.ComplexHeightPieces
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
import Takagi.Prof.ParentPastCells
import Takagi.Prof.ParentSampling
import Takagi.Prof.LabelledSampling
import Takagi.Prof.HeightEntropy
import Takagi.Prof.StationaryCoding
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
import Takagi.Prof.MarkedFlip
import Takagi.Prof.ExponentialPieceModel
import Takagi.Prof.ConjugateSampling
import Takagi.Prof.ConjugateFullDerivative
import Takagi.Prof.ExternalEventHeight
import Takagi.Prof.ParentPieces
import Takagi.HPieceEvent

/-! # The lifted sample `(X, Re D, Im D, Y)`

For the interval source, `X` is the input at time zero, `Y` the sampled height,
and `D` the complex coordinate of the future levels of the parent phase at `X`
with ratio `λc`. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology InnerProductSpace

theorem measurable_complexCoordinate_joint {a : ℂ} (ha : ‖a‖ < 1) (b : ℝ) :
    Measurable (fun p : (ℕ → ℝ) × ℝ => complexCoordinate a b p.1 p.2) := by
  let f (i : ℕ) (p : (ℕ → ℝ) × ℝ) := a^i*(tentSlope (p.1 i+b^i*p.2):ℂ)
  have mt : Measurable tentSlope := measurable_tentSlope
  have each (i : ℕ) : Measurable (f i) :=
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (mt.comp (((measurable_pi_apply i).comp measurable_fst).add (measurable_const.mul measurable_snd))))
  apply measurable_of_tendsto_metrizable (f := fun n p => ∑ i ∈ Finset.range n, f i p)
    (fun n => Finset.measurable_sum _ fun i _ => each i)
  apply tendsto_pi_nhds.mpr; intro p
  exact (complex_coordinate_summable ha (fun i => p.1 i+b^i*p.2)).hasSum.tendsto_sum_nat

theorem norm_complexCoordinate_le {a : ℂ} (ha : ‖a‖ < 1) (b : ℝ) (U : ℕ → ℝ) (x : ℝ) :
    ‖complexCoordinate a b U x‖ ≤ 1 / (1 - ‖a‖) := by
  unfold complexCoordinate
  have bound (j : ℕ) : ‖a^j*(tentSlope (U j+b^j*x):ℂ)‖ ≤ ‖a‖^j := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (abs_tentSlope_le _)
  have sm := summable_geometric_of_lt_one (norm_nonneg a) ha
  calc ‖∑' j, a^j*(tentSlope (U j+b^j*x):ℂ)‖ ≤ ∑' j, ‖a‖^j :=
        tsum_of_norm_bounded sm.hasSum bound
    _ = 1 / (1 - ‖a‖) := by rw [tsum_geometric_of_lt_one (norm_nonneg a) ha, one_div]

/-- The complex coordinate at the sampled input. -/
def liftedD (b lam : ℝ) (c : ℂ) (z : IntervalSource) : ℂ :=
  complexCoordinate ((lam:ℂ)*c) b (futureLift (timePhase b 0 z)) (timeInput 0 z)

/-- The lifted sample `(X, Re D, Im D, Y)`. -/
def liftedSample (b lam : ℝ) (c : ℂ) (z : IntervalSource) : Fin 4 → ℝ :=
  ![timeInput 0 z, (liftedD b lam c z).re, (liftedD b lam c z).im, sampledHeight b lam z]

theorem measurable_liftedD {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    Measurable (liftedD b lam c) := by
  have m := measurable_complexCoordinate_joint (lam_c_lt_one hb hs h1 hc) b
  have mf : Measurable (fun z : IntervalSource => futureLift (timePhase b 0 z)) :=
    measurable_futureLift.comp (timePhase_measurable b 0)
  have mm : Measurable (fun z : IntervalSource => (futureLift (timePhase b 0 z), timeInput 0 z)) :=
    mf.prodMk (timeInput_measurable 0)
  have h := m.comp mm
  exact h

theorem measurable_liftedSample {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    Measurable (liftedSample b lam c) := by
  have mD := measurable_liftedD hb hs h1 hc
  apply measurable_pi_lambda; intro i
  fin_cases i
  · exact timeInput_measurable 0
  · exact Complex.continuous_re.measurable.comp mD
  · exact Complex.continuous_im.measurable.comp mD
  · exact measurable_sampledHeight hb hs h1

end Takagi.Prof