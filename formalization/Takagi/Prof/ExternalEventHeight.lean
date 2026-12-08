import Takagi.Prof.PLBasic
import Takagi.ExternalEventHeight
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
import Takagi.Prof.MarkedFlip
import Takagi.Prof.ConjugateLocalHeight
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ConjugateDirectionLaw
import Takagi.Prof.ConjugateSampling
import Takagi.Prof.ConjugateFullDerivative
import Takagi.Prof.ExponentialPieceModel
import Takagi.ExternalWindowEntropy

/-! The reference-rate hypothesis for the external scalar observation
on the genuine stationary source after recording any countable event
label. The reference law is constructed, including its values away from
sampled states. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

/-- Exact external scalar laws after a countable observation of the source. -/
def ExternalEventReference (b lam : ℝ) (η : ProbabilityMeasure PhaseSpace) (t : ℝ) : Prop :=
    let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    ∀ (T : PhaseSpace), T ∈ orbitGroup b → ∀ (label : ShiftedPlanarSource → ℕ), Measurable label →
      let S p := (s p,label p)
      let Y (p : ShiftedPlanarSource) := torusHeight b lam ((s p).1.1+T) (timeInput 0 p.1)
      ∃ (R : ℝ) (κ : Kernel (ParentObservation × ℕ) ℝ), IsMarkovKernel κ ∧ 0≤R ∧
        (∀ z, ∀ᵐ y ∂κ z, y ∈ Icc (-R) R) ∧
        P.map (fun p => (S p,Y p))=P.map S ⊗ₘ κ ∧
        (∀ᵐ p ∂P, Tendsto (fun r : ℝ => Real.log ((κ (S p)).real (ball (Y p) r))/Real.log r)
          (𝓝[>] 0) (𝓝 t))

set_option maxHeartbeats 850000 in
/-- At every physical shift and measurable countable labeling, the
joint external-height law of label and parent state has a bounded-support
conditional kernel with the stationary exact dimension at the sampled
point. The same t works simultaneously for the choice of shift and
label, with almost-everywhere conclusions for each choice. -/
theorem stationary_external_event_height_with_rate {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1) [NoCancel b lam]
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (er : Ergodic phaseShift (η : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam η t ∧
      (∀ᵐ z ∂intervalSourceLaw (η : Measure PhaseSpace), Tendsto (fun r : ℝ =>
        Real.log ((parentHeightKernel hb hs hl (parentObservation b 0 z)).real (ball (sampledHeight b lam z) r))/Real.log r)
          (𝓝[>] 0) (𝓝 t)) ∧ ExternalEventReference b lam η t := by
  obtain ⟨t,t0,t1,lower,parent,typ⟩ := ergodic_phase_paired_exact_height hb hs hl η stat er
  refine ⟨t,t0,t1,lower,parent,?_⟩
  unfold ExternalEventReference
  intro P s T phys label ml S Y
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have mS : Measurable S := ms.prodMk ml
  have mphase : Measurable (fun p : ShiftedPlanarSource => (s p).1.1 + T) := ms.fst.fst.add_const T
  have minput : Measurable (fun p : ShiftedPlanarSource => timeInput 0 p.1) :=
    (timeInput_measurable 0).comp measurable_fst
  have my0 := (measurable_torusHeight hb hs hl).comp (mphase.prodMk minput)
  have my : Measurable Y := my0
  let K := condDistrib Y S P
  have joint : P.map (fun p => (S p,Y p))=P.map S ⊗ₘ K := (compProd_map_condDistrib my.aemeasurable).symm
  have base := physical_external_scalar_rate hb hs hl η stat T phys typ
  have ac := conditional_piece_ac P ms ml my
  have localRate : ∀ᵐ p ∂P, localProjectionRate (K (S p)) t := by
    filter_upwards [base,ac] with p hp ha
    exact localProjectionRate_of_absolutelyContinuous _ _ ha hp
  have typical : ∀ᵐ z ∂P.map S, localProjectionRate (K z) t :=
    (ae_map_iff mS.aemeasurable (measurableSet_localProjectionRate K t)).2 localRate
  have samples := sample_of_scalar_dimension P mS my K joint typical
  obtain ⟨R,pos,bnd⟩ := torus_unit_bound hb hs hl
  let clip (v : ℝ) := max (-R) (min R v)
  have mc : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  let κ := observableKernel K (fun z => clip z.2) (mc.comp measurable_snd)
  have bounds z : ∀ᵐ y ∂κ z, y ∈ Icc (-R) R := by
    change ∀ᵐ y ∂(K z).map clip, y ∈ Icc (-R) R
    apply (ae_map_iff (p := fun y => y ∈ Icc (-R) R) mc.aemeasurable measurableSet_Icc).2
    exact ae_of_all _ fun x => ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have j' : P.map (fun p => (S p,Y p))=P.map S ⊗ₘ κ := by
    apply (Measure.map_congr ?_).trans (observableKernel_joint P (P.map S) K S Y mS my joint
      (fun z => clip z.2) (mc.comp measurable_snd))
    apply ae_of_all; intro p
    have B : |Y p|≤R := bnd _ _ ⟨(unitRep_spec _).1.1,(unitRep_spec _).1.2.le⟩
    have h := abs_le.1 B
    simp [clip,min_eq_right h.2,max_eq_right h.1]
  have eq := ae_of_ae_map mS.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd mS my κ j')
  refine ⟨R,κ,observableKernel_markov ..,pos.le,bounds,j',?_⟩
  filter_upwards [eq,samples] with p e hp
  change κ (S p)=K (S p) at e
  rw [e]; exact hp.2

end Takagi.Prof