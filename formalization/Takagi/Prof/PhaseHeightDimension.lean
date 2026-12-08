import Takagi.Prof.PLBasic
import Takagi.PhaseHeightDimension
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
import Takagi.ScalarLocalDimension

/-! Exact dimension of the height of uniform input on the unit interval,
for almost every phase of any ergodic physical law. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ProbabilityTheory Topology

local instance : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp⟩

noncomputable def unitHeightKernel {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) : Kernel PhaseSpace ℝ :=
  observableKernel (Kernel.const _ (volume.restrict (Icc (0:ℝ) 1))) (fun z => torusHeight b lam z.1 z.2)
    (measurable_torusHeight hb hs h1)

instance {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) : IsMarkovKernel (unitHeightKernel hb hs h1) := by
  unfold unitHeightKernel; infer_instance

theorem unitHeight_joint {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    P.map (fun x => (timePhase b 0 x,sampledHeight b lam x)) =
      (μ : Measure PhaseSpace) ⊗ₘ unitHeightKernel hb hs h1 := by
  intro P
  have H := (trajectory_phase_input μ hμ 0).map_eq
  rw [restrict_Ico_eq_restrict_Icc,←Measure.compProd_const] at H
  exact observableKernel_joint P (μ : Measure PhaseSpace) (Kernel.const _ (volume.restrict (Icc (0:ℝ) 1)))
    (timePhase b 0) (timeInput 0) (timePhase_measurable b 0) (timeInput_measurable 0) H _ (measurable_torusHeight hb hs h1)

theorem measurable_fixed_height {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (V : PhaseSpace) :
    Measurable (torusHeight b lam V) := by
  have mg : Measurable (Prod.mk V : ℝ → PhaseSpace × ℝ) := measurable_prodMk_left
  have h := (measurable_torusHeight hb hs h1).comp mg
  change Measurable (torusHeight b lam V) at h
  exact h

private theorem unitHeight_component {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (p : ParentObservation) (A : Set ℝ) (mA : MeasurableSet A) :
    (p.2.val.2-p.2.val.1)*(parentHeightKernel hb hs h1 p A).toReal ≤
      (unitHeightKernel hb hs h1 p.1.1 A).toReal := by
  let L := p.2.val.2-p.2.val.1
  have hl : 0<L := sub_pos.2 p.2.property.2.1
  have mf := measurable_fixed_height hb hs h1 p.1.1
  let B := torusHeight b lam p.1.1 ⁻¹' A
  change L*((Measure.map (torusHeight b lam p.1.1) ((ENNReal.ofReal L)⁻¹ • volume.restrict (Icc p.2.val.1 p.2.val.2))) A).toReal ≤
    ((Measure.map (torusHeight b lam p.1.1) (volume.restrict (Icc (0:ℝ) 1))) A).toReal
  rw [Measure.map_apply mf mA,Measure.map_apply mf mA,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hl.le,←mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_mono_set _ (Icc_subset_Icc p.2.property.1 p.2.property.2.2) B)

/-- A single positive height dimension works for almost every phase.
The measure at each such phase is the image of ordinary length on
[0,1] under the actual two-sided height. The same t controls all
sublevel tests on [-1,2] used in the transfer to the graph. -/
theorem ergodic_phase_paired_exact_height {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam μ t ∧
      (∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace), Tendsto (fun u : ℝ =>
        Real.log (parentHeightKernel hb hs h1 (parentObservation b 0 z) (ball (sampledHeight b lam z) u)).toReal/Real.log u)
        (𝓝[>] 0) (𝓝 t)) ∧
      ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᵐ y ∂unitHeightKernel hb hs h1 V,
        Tendsto (fun u : ℝ => Real.log (unitHeightKernel hb hs h1 V (ball y u)).toReal/Real.log u) (𝓝[>] 0) (𝓝 t) := by
  obtain ⟨t,tp,t1,lower,rate⟩ := ergodic_phase_height_lower hb hs h1 μ hμ erg
  refine ⟨t,tp,t1,lower,rate,?_⟩
  let P := intervalSourceLaw (μ : Measure PhaseSpace)
  let θ := unitHeightKernel hb hs h1
  let y := sampledHeight b lam
  have onPairs := lower
  unfold HeightLowerForLaw at onPairs
  rw [←restrict_Ico_eq_restrict_Ioc] at onPairs
  have pr := Measure.measurePreserving_swap.comp (trajectory_phase_input μ hμ 0)
  have cond := pr.quasiMeasurePreserving.ae onPairs
  let q : ℝ := 1/2
  have qp : 0<q := by norm_num [q]
  have q1 : q<1 := by norm_num [q]
  have base := unitHeight_joint hb hs h1 μ hμ
  have target := conditional_dimension_of_sample_rate P (μ : Measure PhaseSpace) θ (timePhase b 0) y
    (timePhase_measurable _ _) (measurable_sampledHeight hb hs h1) base zero_lt_one qp q1 (L := t*(-Real.log q))
  rw [mul_div_cancel_right₀ _ (neg_ne_zero.2 (Real.log_neg qp q1).ne)] at target
  apply target
  simp only [one_mul]
  filter_upwards [cond,rate,sampledHeight_support hb hs h1 μ hμ] with z low lim pos
  let s := parentObservation b 0 z
  let V := timePhase b 0 z
  let η := parentHeightKernel hb hs h1 s
  have cpos := sub_pos.2 s.2.property.2.1
  have dom (u : ℝ) (_ : 0<u) := unitHeight_component hb hs h1 s (ball (y z) u) measurableSet_ball
  have outpos (u : ℝ) (hu : 0<u) : 0<θ V (ball (y z) u) := by
    have H := (mul_pos cpos (ENNReal.toReal_pos (pos u hu).ne' (measure_ne_top _ _))).trans_le (dom u hu)
    exact (ENNReal.toReal_pos_iff.mp H).1
  apply closed_rate_of_local_dimension _ _ qp q1 outpos
  apply local_dimension_of_interval_component η _ _ tp cpos pos dom lim
  intro a ha at'
  have all := low a ha at'
  filter_upwards [all] with u hu
  have mf := measurable_fixed_height hb hs h1 V
  change (Measure.map (torusHeight b lam V) (volume.restrict (Icc (0:ℝ) 1))) (ball (y z) u) ≤ _
  rw [Measure.map_apply mf measurableSet_ball,Measure.restrict_apply (mf measurableSet_ball)]
  apply (measure_mono (t := {x : ℝ | x∈Icc (-1) 2 ∧ |torusHeight b lam V x-y z|≤u}) ?_).trans hu
  rintro x ⟨hx,hI⟩
  exact ⟨⟨by linarith [hI.1],by linarith [hI.2]⟩,(show |torusHeight b lam V x-y z|<u from hx).le⟩

end Takagi.Prof