import Takagi.Prof.PLBasic
import Takagi.PastWindowMass
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindow
import Takagi.StateIntervals

/-! No collapse in the actual stationary trajectory. At almost every
sample a common open input interval survives every finite past, including
the half-period labels of the tent. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

private theorem mark_sum_dominated {b : ℝ} (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b)
    (j : ℤ) : (intervalSourceLaw (μ : Measure PhaseSpace)).map
      (fun z => unitRep (timePhase b j z 0)+timeInput j z) ≤ volume := by
  let ρ := (volume.restrict (Ico (0:ℝ) 1) : Measure ℝ)
  let f (z : PhaseSpace × ℝ) := unitRep (z.1 0)+z.2
  have mf : Measurable f := (unitRep_preserving.measurable.comp ((measurable_pi_apply 0).comp measurable_fst)).add measurable_snd
  have P := trajectory_phase_input μ hμ j
  change Measure.map (f ∘ (fun z => (timePhase b j z,timeInput j z))) _ ≤ _
  rw [←Measure.map_map mf P.measurable,P.map_eq]
  apply Measure.le_iff.2
  intro A mA
  rw [Measure.map_apply mf mA,Measure.prod_apply (mf mA)]
  calc
    _ ≤ ∫⁻ _ : PhaseSpace, volume A ∂(μ : Measure PhaseSpace) := by
      apply lintegral_mono; intro V
      exact ((Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Ico 0 1)) _).trans_eq
        ((measurePreserving_add_left (volume : Measure ℝ) (unitRep (V 0))).measure_preimage mA.nullMeasurableSet)
    _ = _ := by simp

/-- At each fixed time almost every point is interior to the intersection
of all the actual labelled intervals. -/
theorem pastInterval_noncollapse {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) : ∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace),
      ∃ r : ℝ, 0<r ∧ ball (timeInput j z) r ⊆ ⋂ n, pastInterval b j z n := by
  let P := intervalSourceLaw (μ : Measure PhaseSpace)
  let q := b⁻¹
  have b0 := zero_lt_one.trans hb
  have q0 : 0≤q := (inv_pos.mpr b0).le
  have q1 : q<1 := inv_lt_one_of_one_lt₀ hb
  let x (h : ℕ) := timeInput (j-h)
  let a (h : ℕ) (z : IntervalSource) := unitRep (timePhase b (j-h) z 0)+x h z
  have xp (h : ℕ) : P.map (x h)≤volume := by
    have H := trajectory_phase_input μ hμ (j-h)
    have snd : MeasurePreserving Prod.snd ((μ : Measure PhaseSpace).prod (volume.restrict (Ico (0:ℝ) 1)))
        (volume.restrict (Ico (0:ℝ) 1)) := ⟨measurable_snd,by simp⟩
    exact (snd.comp H).map_eq.le.trans Measure.restrict_le_self
  have X := past_affine_cuts_stable P (fun h (_ : Fin 2) => x h) (fun _ i => (i.val:ℝ))
    (fun h _ => timeInput_measurable _) (fun h _ => xp h) q0 q1 zero_lt_one (fun h _ _ => q^h)
    (fun h _ _ => by rw [abs_of_nonneg (pow_nonneg q0 _),one_mul])
  have A := past_affine_cuts_stable P (fun h (_ : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) => a h) (fun _ c => cutPoint2 c)
    (fun h _ => (unitRep_preserving.measurable.comp ((measurable_pi_apply 0).comp (timePhase_measurable b _))).add
      (timeInput_measurable _)) (fun h _ => mark_sum_dominated μ hμ _) q0 q1 zero_lt_one
    (fun h _ _ => q^h) (fun h _ _ => by rw [abs_of_nonneg (pow_nonneg q0 _),one_mul])
  filter_upwards [X,A] with z hx ha
  obtain ⟨R,Rpos,range⟩ := hx
  obtain ⟨D,Dpos,piece⟩ := ha
  refine ⟨min R D,lt_min Rpos Dpos,?_⟩
  intro y close
  let t := y-timeInput j z
  have small : |t|<min R D := close
  rw [show y=timeInput j z+t by dsimp [t]; ring]
  apply mem_iInter.2; intro n
  apply (pastInterval_iff b0 j z n t).2
  constructor
  · intro h _
    have c0 := (range t (small.trans_le (min_le_left _ _)) h 0).1
    have c1 := (range t (small.trans_le (min_le_left _ _)) h 1).1
    have ok : x h z ∈ Ico (0:ℝ) 1 := (unitRep_spec _).1
    norm_num only [Fin.val_zero,Nat.cast_zero,Fin.val_one,Nat.cast_one] at c0 c1
    change x h z+q^h*t ∈ Ico (0:ℝ) 1
    have low : 0≤x h z+q^h*t := le_of_not_gt fun bad => (not_lt_of_ge ok.1) (c0.1 bad)
    exact ⟨low,c1.2 ok.2⟩
  · intro h _ _
    have ok : a h z ∈ Ico (0:ℝ) 2 := by
      have m := (unitRep_spec (timePhase b (j-h) z 0)).1
      have v : x h z ∈ Ico (0:ℝ) 1 := (unitRep_spec _).1
      exact ⟨add_nonneg m.1 v.1,by dsimp only [a]; linarith [m.2,v.2]⟩
    have H := pidx_eq_of_cuts2 ok (fun i => (piece t (small.trans_le (min_le_right _ _)) h i).1)
    simpa only [a,add_assoc] using H

theorem pastInterval_positive_length {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) :
    ∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace), 0<volume (⋂ n, pastInterval b j z n) := by
  filter_upwards [pastInterval_noncollapse hb μ hμ j] with z h
  obtain ⟨r,pos,inside⟩ := h
  exact (measure_ball_pos (volume : Measure ℝ) _ pos).trans_le (measure_mono inside)

end Takagi.Prof