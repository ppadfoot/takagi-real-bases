import Takagi.Prof.PLBasic
import Takagi.HeightGridEntropy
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
import Takagi.ScalarGridEntropy
import Takagi.Prof.PhaseHeightDimension

/-! The vertical entropy contribution in the projection window. The
terminal time, both observation depths and the translation of each
endpoint grid may vary with the window. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

theorem parent_at_iterate (b : ℝ) (N : ℕ) (j : ℤ) (x : IntervalSource) :
    parentObservation b j (intervalShift^[N] x) = parentObservation b (j+N) x := by
  induction N generalizing j with
  | zero => simp
  | succ N ih => rw [Function.iterate_succ_apply',parentObservation_shift,ih]; push_cast; ring_nf

theorem parent_height_bounded {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ R : ℝ, 0≤R ∧ ∀ s, ∀ᵐ y ∂parentHeightKernel hb hs h1 s, y∈Icc (-R) R := by
  obtain ⟨R,Rp,H⟩ := torus_unit_bound hb hs h1
  refine ⟨R,Rp.le,fun s => ?_⟩
  let f := torusHeight b lam s.1.1
  change ∀ᵐ y ∂(parentKernel s).map f, y∈Icc (-R) R
  apply (ae_map_iff (measurable_fixed_height hb hs h1 _).aemeasurable measurableSet_Icc).2
  change ∀ᵐ x ∂(ENNReal.ofReal (s.2.val.2-s.2.val.1))⁻¹ • volume.restrict (Icc s.2.val.1 s.2.val.2), f x ∈ Icc (-R) R
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
  exact abs_le.1 (H _ x ⟨s.2.property.1.trans hx.1,hx.2.trans s.2.property.2.2⟩)

/-- Mean grid entropy of the conditional Takagi height at the terminal
state of the length-N prefix. The grid origin may depend on the sample. -/
def terminalHeightGridEntropy {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) (a : IntervalSource → ℝ) (r : ℝ) : ℝ :=
  ∫ x, scalarGridEntropy (parentHeightKernel hb hs h1 (parentObservation b N x)) (a x) r
    ∂intervalSourceLaw (μ : Measure PhaseSpace)

theorem terminal_height_entropy_bound {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ B : ℝ, ∀ (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) {a : IntervalSource → ℝ}, Measurable a →
      ∀ {r : ℝ}, 0<r → r≤1 → terminalHeightGridEntropy hb hs h1 μ N a r ≤ -Real.log r+B := by
  obtain ⟨R,Rp,H⟩ := parent_height_bounded hb hs h1
  refine ⟨2*R+5,?_⟩
  intro μ N a ma r hr hsmall
  let s := parentObservation b (N : ℤ)
  let κ := parentHeightKernel hb hs h1
  let V z := scalarGridEntropy (κ (s z)) (a z) r
  have mv : Measurable V := measurable_scalarGridEntropy (κ.comap s (measurable_parentObservation b N)) ma r
  have cap z := scalarGridEntropy_bounds (κ (s z)) Rp (H _) (a z) hr hsmall
  have iv : Integrable V (intervalSourceLaw (μ : Measure PhaseSpace)) :=
    (integrable_const (-Real.log r+(2*R+5))).mono' mv.aestronglyMeasurable (Eventually.of_forall fun z => by
      simpa only [V,Real.norm_eq_abs,abs_of_nonneg (cap z).1] using (cap z).2)
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using integral_mono iv
    (integrable_const (-Real.log r+(2*R+5))) (fun z => (cap z).2)

end Takagi.Prof