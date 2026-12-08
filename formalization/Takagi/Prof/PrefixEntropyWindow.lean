import Takagi.Prof.PLBasic
import Takagi.PrefixEntropyWindow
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
import Takagi.Prof.HeightWindowSampling
import Takagi.Prof.PhaseHeightDimension
import Takagi.Prof.HeightGridEntropy
import Takagi.Prof.HorizontalGridEntropy
import Takagi.Prof.PrefixGraphLaw
import Takagi.Prof.PlanarEntropyWindow

/-! Endpoint entropy bounds in the original coordinates of the graph,
conditional on the fixed prefix at every depth of the window. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- Conditional probability of the original graph point at a prefix,
with its terminal parent state and horizontal translation. The sampling
identity with any additional past mark is in prefix_graph_marked_joint. -/
def prefixGraphMeasure (b lam : ℝ) (N : ℕ) (s : PrefixGraphState) : Measure (ℝ × ℝ) :=
  (parentKernel s.1).map (fun u => prefixGraphPoint b lam N (s,u))

def prefixGridEntropy (b lam : ℝ) (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) (a c h : ℝ) : ℝ :=
  ∫ z, observationEntropy (prefixGraphMeasure b lam N (prefixGraphState b N z))
    (fun p => (scalarGridIndex a h p.1,scalarGridIndex c h p.2)) ∂intervalSourceLaw (μ : Measure PhaseSpace)

private theorem affine_grid_index (a d y : ℝ) {h s : ℝ} (hh : h≠0) (hs : s≠0) :
    scalarGridIndex a h (d+s*y) = scalarGridIndex ((a-d)/s) (h/s) y := by
  unfold scalarGridIndex; congr 1; field_simp; ring

/-- The same translated square grid becomes a pair of rectangular
grids in the terminal coordinates. The equality is exact at boundaries. -/
theorem prefix_grid_entropy_recenter {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) (a c : ℝ) {h : ℝ} (hh : 0<h) :
    let A z := (a-prefixInputOrigin b N z)/(b⁻¹)^N
    let C z := (c-prefixHeightOrigin b lam N (timePhase b N z) (prefixInputOrigin b N z))/lam^N
    prefixGridEntropy b lam μ N a c h =
      terminalGraphGridEntropy b lam μ N A C (h*b^N) (h/lam^N) := by
  intro A C; apply integral_congr_ae; apply Eventually.of_forall; intro z
  let s := prefixGraphState b N z
  let label (p : ℝ × ℝ) := (scalarGridIndex a h p.1,scalarGridIndex c h p.2)
  have ml : Measurable label := (Int.measurable_floor.comp ((measurable_fst.sub_const a).div_const h)).prodMk
    (Int.measurable_floor.comp ((measurable_snd.sub_const c).div_const h))
  have mp : Measurable (fun u => prefixGraphPoint b lam N (s,u)) := (measurable_prefixGraphPoint hb hs h1 N).comp (measurable_prodMk_left (x := s))
  change observationEntropy ((parentKernel s.1).map (fun u => prefixGraphPoint b lam N (s,u))) label = observationEntropy (parentKernel s.1) _
  rw [observationEntropy_map _ mp ml]
  congr 1; funext u
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  have dx := affine_grid_index a (prefixInputOrigin b N z) u hh.ne' (pow_pos (inv_pos.mpr bp) N).ne'
  apply Prod.ext
  · change scalarGridIndex a h (prefixInputOrigin b N z+(b⁻¹)^N*u) =
        scalarGridIndex ((a-prefixInputOrigin b N z)/(b⁻¹)^N) (h*b^N) u
    simpa only [inv_pow,div_inv_eq_mul] using dx
  · exact affine_grid_index _ _ _ hh.ne' (pow_pos lp N).ne'


theorem measurable_prefix_grid_origins {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (N : ℕ) (a c : ℝ) :
    Measurable (fun z => (a-prefixInputOrigin b N z)/(b⁻¹)^N) ∧
    Measurable (fun z => (c-prefixHeightOrigin b lam N (timePhase b N z) (prefixInputOrigin b N z))/lam^N) := by
  have md := (prefixInputOrigin_wholePast b N).mono (wholePast_le b N) le_rfl
  refine ⟨(measurable_const.sub md).div_const _,?_⟩
  let obs z := (timePhase b N z,-prefixInputOrigin b N z/(b⁻¹)^N)
  have m : Measurable obs := (timePhase_measurable b _).prodMk (md.neg.div_const _)
  have h := (measurable_torusHeight hb hs h1).comp (f := obs) m
  exact (measurable_const.sub (measurable_const.mul h).neg).div_const _

end Takagi.Prof