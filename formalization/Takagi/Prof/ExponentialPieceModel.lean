import Takagi.Prof.PLBasic
import Takagi.ExponentialPieceModel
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
import Takagi.Prof.MarkedFlip
import Takagi.AffinePieces
import Takagi.ScalarPieceConstruction
import Takagi.Prof.PhaseHeightDimension

/-! The exponential test supplies the original scalar laws on the affine
pieces. Only the marked ergodic decomposition is needed to invoke Wu. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem parent_input_ac (s : ParentObservation) : parentKernel s ≪ volume.restrict (Icc (0:ℝ) 1) := by
  apply Measure.AbsolutelyContinuous.smul_left
  apply Measure.absolutelyContinuous_of_le
  apply Measure.restrict_mono_set
  exact Icc_subset_Icc s.2.property.1 s.2.property.2.2

set_option maxHeartbeats 650000 in
/-- The perturbed scalar height at the actual parent observation retains
the stationary unit-height dimension under any fixed physical shift. -/
theorem physical_external_scalar_rate {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (flip : PhaseSpace) (phys : flip ∈ orbitGroup b) {t : ℝ}
    (typ : ∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs hl V) t) :
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    ∀ᵐ p ∂P, localProjectionRate (condDistrib
      (fun p : ShiftedPlanarSource => torusHeight b lam ((s p).1.1 + flip) (timeInput 0 p.1)) s P (s p)) t := by
  intro P₀ P s
  let W (p : ParentObservation) := p.1.1 + flip
  let X (p : ShiftedPlanarSource) := timeInput 0 p.1
  let Y (p : ShiftedPlanarSource) := torusHeight b lam (W (s p)) (X p)
  change ∀ᵐ p ∂P, localProjectionRate (condDistrib Y s P (s p)) t
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have mW : Measurable W := measurable_fst.fst.add measurable_const
  have mx : Measurable X := (timeInput_measurable 0).comp measurable_fst
  have mfirst : Measurable (Prod.fst : ParentObservation × ℝ → ParentObservation) := measurable_fst
  have msecond : Measurable (Prod.snd : ParentObservation × ℝ → ℝ) := measurable_snd
  have mf0 := (measurable_torusHeight hb hs hl).comp ((mW.comp mfirst).prodMk msecond)
  have mf : Measurable (fun z : ParentObservation × ℝ => torusHeight b lam (W z.1) z.2) := mf0
  have my0 := mf.comp (ms.prodMk mx)
  have my : Measurable Y := my0
  have stLaw := stat
  have fp : MeasurePreserving (Prod.fst : ShiftedPlanarSource → _) P P₀ := ⟨measurable_fst,by simp [P]⟩
  have xjoint : P.map (fun p => (s p,X p)) = P.map s ⊗ₘ parentKernel := by
    let s₀ := parentObservation b 0
    have pp := parentObservation_joint hb η stLaw (0:ℤ)
    have jointm : Measurable (fun z : IntervalSource => (s₀ z,timeInput 0 z)) := (measurable_parentObservation b 0).prodMk (timeInput_measurable 0)
    change P.map ((fun z => (s₀ z,timeInput 0 z)) ∘ Prod.fst) = P.map (s₀ ∘ Prod.fst) ⊗ₘ _
    rw [←Measure.map_map jointm measurable_fst,←Measure.map_map (measurable_parentObservation b 0) measurable_fst,fp.map_eq]
    exact pp
  let K := observableKernel parentKernel (fun z => torusHeight b lam (W z.1) z.2) mf
  have joint := observableKernel_joint P (P.map s) parentKernel s X ms mx xjoint
    (fun z => torusHeight b lam (W z.1) z.2) mf
  have eq := ae_of_ae_map ms.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd ms my K joint)
  have Vpres : MeasurePreserving (fun p : ShiftedPlanarSource => (s p).1.1) P (η : Measure PhaseSpace) := by
    let H := timePhase_path_law b stLaw.1 (fun d => stLaw.2 ⟨translationOrbit b d,(translationOrbit b).range.le_topologicalClosure ⟨d,rfl⟩⟩) (0:ℤ)
    have first : MeasurePreserving (Prod.fst : IntervalSource → PhaseSpace) (intervalSourceLaw (η : Measure PhaseSpace)) (η : Measure PhaseSpace) :=
      ⟨measurable_fst,by simp [intervalSourceLaw]⟩
    exact (first.comp H).comp fp
  have moved := ((stLaw.2 ⟨flip,phys⟩).comp Vpres).quasiMeasurePreserving.ae typ
  filter_upwards [eq,moved] with p h g
  rw [←h]
  apply localProjectionRate_of_absolutelyContinuous _ _ _ g
  exact (parent_input_ac (s p)).map (measurable_fixed_height hb hs hl (W (s p)))

end Takagi.Prof