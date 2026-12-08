import Takagi.Prof.PLBasic
import Takagi.HeightWindowSampling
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
import Takagi.Prof.HeightPower
import Takagi.Prof.IntervalHeightBound
import Takagi.Prof.TrajectoryEntropy
import Takagi.Prof.SharpTransfer
import Takagi.HeightDifferentiation

/-! Differentiation compares an interval-conditioned height with the full
height window at the same sampled point. Rational radii supply measurable
tests without dropping any real radius. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ProbabilityTheory Topology

/-- Unnormalized height distribution of the whole testing window [-1,2]. -/
noncomputable def fullHeightWindow {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) : Kernel PhaseSpace ℝ :=
  observableKernel (Kernel.const _ (volume.restrict (Icc (-1:ℝ) 2))) (fun z => torusHeight b lam z.1 z.2)
    (measurable_torusHeight hb hs h1)

instance {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) : IsFiniteKernel (fullHeightWindow hb hs h1) := by
  unfold fullHeightWindow; infer_instance

private theorem sampled_window_bounds {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (P : Measure X) (m : Measure S) [IsFiniteMeasure m] (s : X → S) (y : X → ℝ)
    (ms : Measurable s) (my : Measurable y) (ν θ : Kernel S ℝ) [IsMarkovKernel ν] [IsFiniteKernel θ]
    (J : P.map (fun x => (s x,y x))=m ⊗ₘ ν) {t : ℝ}
    (rate : ∀ᵐ x ∂P, Tendsto (fun u : ℝ => Real.log (ν (s x) (ball (y x) u)).toReal/Real.log u) (𝓝[>] 0) (𝓝 t)) :
    ∀ᵐ x ∂P, ∀ a : ℝ, 0<a → a<t → ∀ᶠ r : ℝ in 𝓝[>] 0, θ (s x) (closedBall (y x) r)≤ENNReal.ofReal (r^a) := by
  have H := sampled_height_mass_ratio ν θ m
  rw [←J] at H
  filter_upwards [ae_of_ae_map (ms.prodMk my).aemeasurable H,rate] with x R D
  exact fun a ha ht => height_power_of_comparison _ _ _ D R ha ht

private theorem transport_window_bounds {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (P : Measure X) (m : Measure S) (s : X → S) (pres : MeasurePreserving s P m)
    (f : ℝ → S → ℝ≥0∞) (mf : ∀ q : ℚ, Measurable (f q)) (mono : ∀ v, Monotone (fun r => f r v))
    {t : ℝ} (onSrc : ∀ᵐ z ∂P, ∀ a : ℝ, 0<a → a<t → ∀ᶠ r : ℝ in 𝓝[>] 0, f r (s z)≤ENNReal.ofReal (r^a)) :
    ∀ᵐ v ∂m, ∀ a : ℝ, 0<a → a<t → ∀ᶠ r : ℝ in 𝓝[>] 0, f r v≤ENNReal.ofReal (r^a) := by
  let G (v : S) := ∀ a : ℚ, 0<(a:ℝ) → (a:ℝ)<t → ∀ᶠ r : ℝ in 𝓝[>] 0, f r v≤ENNReal.ofReal (r^(a:ℝ))
  have mG : MeasurableSet {v | G v} := by
    simp only [G,setOf_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun ha => MeasurableSet.iInter fun _ =>
      measurable_window_test f mf mono (le_of_lt ha)
  have both : ∀ᵐ v ∂m, G v := by
    rw [←pres.map_eq,ae_map_iff pres.measurable.aemeasurable mG]
    exact onSrc.mono fun z h a => h a
  filter_upwards [both] with v hv
  intro a ha ht
  obtain ⟨q,aq,qt⟩ := exists_rat_btwn ht
  filter_upwards [hv q (ha.trans aq) qt,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r h hr
  exact h.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le aq.le))

private def heightAtPair (b lam : ℝ) : ℝ × PhaseSpace → ℝ :=
  (fun z : PhaseSpace × ℝ => torusHeight b lam z.1 z.2) ∘ Prod.swap

private theorem measurable_heightAtPair {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    Measurable (heightAtPair b lam) := (measurable_torusHeight hb hs h1).comp measurable_swap

theorem window_ball_volume {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (V : PhaseSpace) (y r : ℝ) :
    fullHeightWindow hb hs h1 V (closedBall y r)=volume {u : ℝ | u∈Icc (-1) 2 ∧ |torusHeight b lam V u-y|≤r} := by
  have mg : Measurable (Prod.mk V : ℝ → PhaseSpace × ℝ) := measurable_prodMk_left
  have mf := (measurable_torusHeight hb hs h1).comp mg
  change Measurable (torusHeight b lam V) at mf
  change (Measure.map _ (volume.restrict (Icc (-1:ℝ) 2))) _=_
  rw [Measure.map_apply mf measurableSet_closedBall,Measure.restrict_apply (mf measurableSet_closedBall),inter_comm]; rfl

/-- The conditional dimension gives a lower height dimension on the full
window [-1,2], at centres drawn from the product of phase and length. -/
theorem conditional_height_to_window {b lam t : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b)
    (rate : ∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace),
      Tendsto (fun u : ℝ => Real.log (parentHeightKernel hb hs h1 (parentObservation b 0 z)
        (ball (sampledHeight b lam z) u)).toReal/Real.log u) (𝓝[>] 0) (𝓝 t)) :
    HeightLowerForLaw b lam μ t := by
  let P := intervalSourceLaw (μ : Measure PhaseSpace)
  let s := parentObservation b 0
  let θ := fullHeightWindow hb hs h1
  let φ (w : ParentObservation) := w.1.1
  have mφ : Measurable φ := measurable_fst.comp measurable_fst
  let K := θ.comap φ mφ
  have T := sampled_window_bounds P (P.map s) s (sampledHeight b lam) (measurable_parentObservation _ _)
    (measurable_sampledHeight hb hs h1) (parentHeightKernel hb hs h1) K (parentHeight_joint hb hs h1 μ hμ) rate
  let f (r : ℝ) := (fun z : PhaseSpace × ℝ => θ z.1 (closedBall z.2 r)) ∘ (fun v : ℝ × PhaseSpace => (v.2,heightAtPair b lam v))
  have mf (q : ℚ) : Measurable (f q) :=
    (measurable_ball_kernel θ q).comp (measurable_snd.prodMk (measurable_heightAtPair hb hs h1))
  have pres := Measure.measurePreserving_swap.comp (trajectory_phase_input μ hμ 0)
  have G := transport_window_bounds _ _ _ pres f mf (fun v _ _ h => measure_mono (closedBall_subset_closedBall h)) T
  rw [restrict_Ico_eq_restrict_Ioc] at G
  filter_upwards [G] with v h
  intro a ha ht
  exact (h a ha ht).mono fun r hr => (window_ball_volume hb hs h1 v.2 (heightAtPair b lam v) r) ▸ hr

theorem ergodic_phase_height_lower {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam μ t ∧
      ∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace), Tendsto (fun u : ℝ =>
        Real.log (parentHeightKernel hb hs h1 (parentObservation b 0 z) (ball (sampledHeight b lam z) u)).toReal/Real.log u)
        (𝓝[>] 0) (𝓝 t) := by
  obtain ⟨_,t,_,tp,t1,_,_,_,D⟩ := ergodic_phase_height_entropy hb hs h1 μ hμ erg
  exact ⟨t,tp,t1,conditional_height_to_window hb hs h1 μ hμ D,D⟩

end Takagi.Prof