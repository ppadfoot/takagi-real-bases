import Takagi.Prof.PLBasic
import Takagi.TrajectoryEntropy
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
import Takagi.Prof.StationaryCoding
import Takagi.Prof.IntervalHeightBound
import Takagi.HaarErgodic

/-! The height entropy formula on the constructed process. Its input is
only the stationary, shift-ergodic phase law. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ProbabilityTheory Topology

noncomputable def parentHeightKernel {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) : Kernel ParentObservation ℝ :=
  observableKernel parentKernel (fun z => torusHeight b lam z.1.1.1 z.2)
    (measurable_height_state (fun p : ParentObservation => p.1.1) (measurable_fst.comp measurable_fst) hb hs h1)

instance {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) : IsMarkovKernel (parentHeightKernel hb hs h1) := by
  unfold parentHeightKernel; infer_instance

def sampledHeight (b lam : ℝ) : IntervalSource → ℝ :=
  (fun v : PhaseSpace × ℝ => torusHeight b lam v.1 v.2) ∘ (fun z => (timePhase b 0 z,timeInput 0 z))

theorem parentHeight_joint {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    P.map (fun z => (parentObservation b 0 z,sampledHeight b lam z))=
      P.map (parentObservation b 0) ⊗ₘ parentHeightKernel hb hs h1 := by
  intro P
  exact observableKernel_joint P (P.map (parentObservation b 0)) parentKernel (parentObservation b 0) (timeInput 0) ((parentObservation_wholePast b 0).mono (wholePast_le b 0) le_rfl)
    (timeInput_measurable 0) (parentObservation_joint hb μ hμ 0)
    (fun z : ParentObservation × ℝ => torusHeight b lam z.1.1.1 z.2)
    (measurable_height_state (fun p : ParentObservation => p.1.1) (measurable_fst.comp measurable_fst) hb hs h1)

private theorem support_of_joint {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] (P : Measure X)
    (m : Measure S) [IsFiniteMeasure m] (η : Kernel S ℝ) [IsMarkovKernel η] (s : X → S) (y : X → ℝ)
    (ms : Measurable s) (my : Measurable y) (joint : P.map (fun z => (s z,y z))=m ⊗ₘ η) :
    ∀ᵐ z ∂P, ∀ u>0, 0<η (s z) (ball (y z) u) := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have mr : MeasurableSet {v : S × ℝ | ∀ n, 0<η v.1 (closedBall v.2 (r n))} := by
    simp only [setOf_forall]; exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_ball_kernel η _)
  have T := Measure.ae_compProd_of_ae_ae (μ := m) mr (Eventually.of_forall fun a =>
    (ae_positive_balls (η a)).mono (fun x hx n => (hx (r n) (by dsimp [r]; positivity)).trans_le
      (measure_mono ball_subset_closedBall)))
  rw [←joint] at T
  have source := ae_of_ae_map (μ := P) (ms.prodMk my).aemeasurable T
  filter_upwards [source] with z h
  intro u hu
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hu
  exact (h n).trans_le (measure_mono (closedBall_subset_ball hn))

theorem measurable_sampledHeight {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    Measurable (sampledHeight b lam) :=
  (measurable_torusHeight hb hs h1).comp ((timePhase_measurable b 0).prodMk (timeInput_measurable 0))

theorem measurable_parentObservation (b : ℝ) (j : ℤ) : Measurable (parentObservation b j) :=
  (parentObservation_wholePast b j).mono (wholePast_le b j) le_rfl

set_option maxHeartbeats 1200000 in
theorem sampledHeight_support {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) :
    ∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace), ∀ r>0,
      0<parentHeightKernel hb hs h1 (parentObservation b 0 z) (ball (sampledHeight b lam z) r) :=
  support_of_joint (intervalSourceLaw (μ : Measure PhaseSpace))
    ((intervalSourceLaw (μ : Measure PhaseSpace)).map (parentObservation b 0)) (parentHeightKernel hb hs h1) (parentObservation b 0) (sampledHeight b lam)
    (measurable_parentObservation b 0) (measurable_sampledHeight hb hs h1)
    (parentHeight_joint hb hs h1 μ hμ)

/-- The prior entropy is log b, the posterior entropy is log b+t log λ,
and the actual conditional heights have one common positive dimension.
No interval coding is supplied by the caller. -/
theorem ergodic_phase_height_entropy {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let s := labelledObservation hb 0
    let F := fun z : LabelledParent b × ℝ => torusHeight b lam (parentPhase z.1) z.2
    let mf := measurable_height_state (parentPhase (b := b)) (measurable_fst.comp (measurable_fst.comp measurable_fst)) hb hs h1
    let η := observableKernel (unlabelledKernel b) F mf
    let κ := observableKernel (labelledKernel b) F mf
    ∃ R t : ℝ, 0<R ∧ 0<t ∧ t≤1 ∧
      (∫ z, -Real.log (labelledKernel b (s z) univ).toReal ∂P)=Real.log b ∧
      (∫ z, limitingInfo κ η s (sampledHeight b lam) (fun n => R*lam^n) z ∂P)=Real.log b+t*Real.log lam ∧
      0<Real.log b+t*Real.log lam ∧ ∀ᵐ z ∂P,
        Tendsto (fun u : ℝ => Real.log (parentHeightKernel hb hs h1 (parentObservation b 0 z)
          (ball (sampledHeight b lam z) u)).toReal/Real.log u) (𝓝[>] 0) (𝓝 t) := by
  intro P s F mf η κ
  let code := trajectoryCoding hb μ hμ
  obtain ⟨R,t,Rpos,_,t1,prior,post,hp,rate⟩ := stationary_takagi_height_entropy
    (intervalShift_ergodic erg) _ _ _ _ _ _ hb hs h1 code
  obtain ⟨e,ep,power⟩ := conditional_height_dimension_lower hb hs h1
  obtain ⟨z,lim,balls⟩ := (rate.and (sampledHeight_support hb hs h1 μ hμ)).exists
  let a := (parentObservation b 0 z).2
  have h := power (parentPhase (s z)) a.val.1 a.val.2 (sampledHeight b lam z) t
    a.property.1 a.property.2.1 a.property.2.2 balls lim
  exact ⟨R,t,Rpos,ep.trans_le h,t1,prior,post,hp,rate⟩

end Takagi.Prof