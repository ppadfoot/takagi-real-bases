import Takagi.PastWindow
import Takagi.StateIntervals

/-! No collapse in the actual stationary trajectory. At almost every
sample a common open input interval survives every finite past, including
the half-period labels of the tent. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

theorem trajectory_phase_input {b : ℝ} (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b)
    (j : ℤ) : MeasurePreserving (fun z => (timePhase b j z,timeInput j z))
      (intervalSourceLaw (μ : Measure PhaseSpace)) ((μ : Measure PhaseSpace).prod (volume.restrict (Ico (0:ℝ) 1))) := by
  letI : IsProbabilityMeasure (volume : Measure PhaseCircle) := ⟨UnitAddCircle.measure_univ⟩
  have P := timePhase_path_law b hμ.1 (fun d => hμ.2
    ⟨translationOrbit b d,(translationOrbit b).range.le_topologicalClosure ⟨d,rfl⟩⟩) j
  exact ((MeasurePreserving.id (μ : Measure PhaseSpace)).prod (unitRep_preserving.comp (iid_coordinate volume j))).comp P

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

private theorem floor_half_agree {x y : ℝ} (h : x ∈ Ico (0:ℝ) 2)
    (cuts : ∀ i : Fin 5, y<(i.val:ℝ)/2 ↔ x<(i.val:ℝ)/2) : ⌊2*y⌋=⌊2*x⌋ := by
  let k := ⌊2*x⌋
  have lo : 0≤k := Int.floor_nonneg.2 (by linarith [h.1])
  have hi : k<4 := Int.floor_lt.2 (by push_cast; linarith [h.2])
  let i : Fin 5 := ⟨k.toNat,by omega⟩
  let j : Fin 5 := ⟨k.toNat+1,by omega⟩
  have I : (i.val:ℝ)=(k:ℝ) := by dsimp [i]; exact_mod_cast Int.toNat_of_nonneg lo
  have J : (j.val:ℝ)=(k:ℝ)+1 := by dsimp [j]; push_cast; rw [←I]
  have a := cuts i
  have d := cuts j
  rw [I] at a; rw [J] at d
  have hx := Int.floor_eq_iff.1 (show ⌊2*x⌋=k from rfl)
  have lower : (k:ℝ)/2≤y := le_of_not_gt fun bad => (not_lt_of_ge (by linarith [hx.1] : (k:ℝ)/2≤x)) (a.1 bad)
  have upper : y<((k:ℝ)+1)/2 := d.2 (by linarith [hx.2])
  exact Int.floor_eq_iff.2 ⟨by linarith,by linarith⟩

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
  have A := past_affine_cuts_stable P (fun h (_ : Fin 5) => a h) (fun _ i => (i.val:ℝ)/2)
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
    have H := floor_half_agree ok (fun i => (piece t (small.trans_le (min_le_right _ _)) h i).1)
    simpa only [a,add_assoc] using H

theorem pastInterval_positive_length {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) :
    ∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace), 0<volume (⋂ n, pastInterval b j z n) := by
  filter_upwards [pastInterval_noncollapse hb μ hμ j] with z h
  obtain ⟨r,pos,inside⟩ := h
  exact (measure_ball_pos (volume : Measure ℝ) _ pos).trans_le (measure_mono inside)

end Takagi
