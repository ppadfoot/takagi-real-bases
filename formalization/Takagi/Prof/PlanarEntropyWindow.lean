import Takagi.Prof.PLBasic
import Takagi.PlanarEntropyWindow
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
import Takagi.JointGridEntropy

/-! The finite-window planar entropies for the Takagi terminal graph.
Entropy is in nats. The horizontal cell at the coarse endpoint costs
uniformly bounded entropy for every translated grid. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- Mean joint entropy under the conditional terminal graph law. -/
def terminalGraphGridEntropy (b lam : ℝ) (μ : ProbabilityMeasure PhaseSpace) (N : ℕ)
    (a c : IntervalSource → ℝ) (r h : ℝ) : ℝ :=
  ∫ z, let s := parentObservation b N z
       graphGridEntropy (parentKernel s) (torusHeight b lam s.1.1) (a z) (c z) r h
    ∂intervalSourceLaw (μ : Measure PhaseSpace)

set_option maxHeartbeats 1200000 in
/-- Uniform cost of retaining the horizontal address. Neither a lower
bound on the terminal interval length nor regularity of its height
distribution is required. -/
theorem terminal_graph_entropy_bounds {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) {a c : IntervalSource → ℝ} (ma : Measurable a)
    (mc : Measurable c) {r h : ℝ} (hr : 0<r) (hh : 0<h) (hsmall : h≤1) :
    let G := terminalGraphGridEntropy b lam μ N a c r h
    let V := terminalHeightGridEntropy hb hs h1 μ N c h
    (0≤G-V ∧ G-V≤r⁻¹+2) ∧
    (∫ z, scalarGridEntropy (parentKernel (parentObservation b N z)) (a z) r
      ∂intervalSourceLaw (μ : Measure PhaseSpace)) ≤ G := by
  intro G V
  let s := parentObservation b (N : ℤ)
  have ms : Measurable s := measurable_parentObservation b N
  let P := intervalSourceLaw (μ : Measure PhaseSpace)
  let κ := parentHeightKernel hb hs h1
  let F (z : IntervalSource) := torusHeight b lam (s z).1.1
  let joint z := graphGridEntropy (parentKernel (s z)) (F z) (a z) (c z) r h
  let vertical z := scalarGridEntropy (κ (s z)) (c z) h
  have mv : Measurable vertical := measurable_scalarGridEntropy (κ.comap s ms) mc _
  have mg : Measurable joint := by
    let label (p : IntervalSource × ℝ) := (scalarGridIndex (a p.1) r p.2,scalarGridIndex (c p.1) h (F p.1 p.2))
    have mF : Measurable (fun p : IntervalSource × ℝ => F p.1 p.2) :=
      measurable_height_state (fun z => (s z).1.1) ms.fst.fst hb hs h1
    have ml : Measurable label :=
      (Int.measurable_floor.comp ((measurable_snd.sub (ma.comp measurable_fst)).div_const r)).prodMk
      (Int.measurable_floor.comp ((mF.sub (mc.comp measurable_fst)).div_const h))
    have M := measurable_observationEntropy (parentKernel.comap s ms) (f := label) ml
    simpa only [Kernel.comap_apply, joint, graphGridEntropy, label] using M
  obtain ⟨R,Rp,H⟩ := torus_unit_bound hb hs h1
  have bounded z : ∀ᵐ x ∂parentKernel (s z), F z x∈Icc (-R) R :=
    (parent_input_unit _).mono fun x hx => abs_le.1 (H _ x hx)
  have gap z : 0≤joint z-vertical z ∧ joint z-vertical z≤r⁻¹+2 :=
    graph_grid_entropy_cost _ (measurable_fixed_height hb hs h1 _) (parent_input_unit _) (bounded z) _ _ hr hh
  have cap z : 0≤vertical z ∧ vertical z≤ -Real.log h + (2*R+5) := by
    have supp : ∀ᵐ y ∂κ (s z), y∈Icc (-R) R :=
      (ae_map_iff (measurable_fixed_height hb hs h1 _).aemeasurable measurableSet_Icc).2 (bounded z)
    exact scalarGridEntropy_bounds (κ (s z)) Rp.le supp (c z) hh hsmall
  have iv : Integrable vertical P := (integrable_const (-Real.log h+(2*R+5))).mono' mv.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg (cap z).1] using (cap z).2)
  have idiff : Integrable (joint-vertical) P := (integrable_const (r⁻¹+2)).mono' (mg.sub mv).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg (gap z).1] using (gap z).2)
  have ij : Integrable joint P := by simpa using idiff.add iv
  constructor
  · change 0 ≤ (∫ z, joint z ∂P) - (∫ z, vertical z ∂P) ∧ (∫ z, joint z ∂P) - (∫ z, vertical z ∂P) ≤ r⁻¹+2
    rw [←integral_sub ij iv]
    refine ⟨integral_nonneg (fun z => (gap z).1),?_⟩
    simpa using integral_mono idiff (integrable_const (r⁻¹+2)) (fun z => (gap z).2)
  · let input (z : IntervalSource) := scalarGridEntropy (parentKernel (s z)) (a z) r
    have low z : input z ≤ joint z := (graph_grid_entropy_bounds _ (measurable_fixed_height hb hs h1 _)
      (parent_input_unit _) (bounded z) _ _ hr hh).2
    have nn z : 0 ≤ input z := integral_nonneg fun x => neg_nonneg.2 (Real.log_nonpos measureReal_nonneg
      ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one))
    have mi : Measurable input := measurable_scalarGridEntropy (parentKernel.comap s ms) ma _
    have ii : Integrable input P := ij.mono mi.aestronglyMeasurable (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (nn z),abs_of_nonneg ((nn z).trans (low z))] using low z)
    exact integral_mono ii ij low

theorem terminal_graph_entropy_cost {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) {a c : IntervalSource → ℝ} (ma : Measurable a)
    (mc : Measurable c) {r h : ℝ} (hr : 0<r) (hh : 0<h) (hsmall : h≤1) :
    let G := terminalGraphGridEntropy b lam μ N a c r h
    let V := terminalHeightGridEntropy hb hs h1 μ N c h
    0≤G-V ∧ G-V≤r⁻¹+2 :=
  (terminal_graph_entropy_bounds hb hs h1 μ N ma mc hr hh hsmall).1

end Takagi.Prof