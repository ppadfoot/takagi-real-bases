import Takagi.FiniteBranchWord

/-! Sampling finite label words under the stationary source. Revealing
the terminal phase and the complete future sequence of cuts leaves one
uniform real seed. The two observed labels at every step select exactly
the word cell used in the interval computation. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Function MeasurableSpace
open scoped ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure PhaseCircle) := ⟨UnitAddCircle.measure_univ⟩

abbrev CutPath := ℕ → PhaseCircle
abbrev WordParameter := PhaseSpace × CutPath

private theorem tail_independent_head {E : Type*} [mE : MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] :
    let η := Measure.infinitePi (fun _ : ℕ => ν)
    IndepFun (fun w : ℕ → E => fun i : ℕ => w (i+1)) (fun w => w 0) η := by
  intro η
  let m (i : ℕ) := mE.comap (fun w : ℕ → E => w i)
  have incl (i) : m i ≤ (inferInstance : MeasurableSpace (ℕ → E)) := (measurable_pi_apply i).comap_le
  have H := indep_iSup_of_disjoint incl (iid_coordinates_independent ν).iIndep
    (S := {i : ℕ | 0 < i}) (T := {0}) (by simp [Set.disjoint_singleton_right])
  apply indep_of_indep_of_le_right (indep_of_indep_of_le_left H ?_) ?_
  · change MeasurableSpace.pi.comap (fun w : ℕ → E => fun i : ℕ => w (i+1))≤_
    rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le (i+1) (le_iSup_of_le (show i+1 ∈ {i : ℕ | 0 < i} by simp) le_rfl)
  · exact le_iSup_of_le 0 (le_iSup_of_le (mem_singleton 0) le_rfl)

def cutPathLaw : Measure CutPath :=
  (Measure.infinitePi (fun _ : ℕ => (volume : Measure PhaseCircle))).map
    (fun w : CutPath => fun i => w (i+1))

instance : IsProbabilityMeasure cutPathLaw :=
  isProbabilityMeasure_map (measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)).aemeasurable

def wordParameter (b : ℝ) (j l : ℤ) (z : IntervalSource) : WordParameter :=
  (timePhase b j z,fun n => futureDrivers b l z.2 (n+1))

/-- The probability factors even when all shifts after the finite word
are retained in the conditioning data. -/
theorem parameter_seed_law {b : ℝ} (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b)
    (j l : ℤ) : MeasurePreserving (fun z => (wordParameter b j l z,timeInput l z))
      (intervalSourceLaw (μ : Measure PhaseSpace))
      (((μ : Measure PhaseSpace).prod cutPathLaw).prod (volume.restrict (Ico (0:ℝ) 1))) := by
  let η := Measure.infinitePi (fun _ : ℕ => (volume : Measure PhaseCircle))
  let tail (w : CutPath) := fun i : ℕ => w (i+1)
  have mt : Measurable tail := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have x := iid_coordinate (I := ℕ) (volume : Measure PhaseCircle) 0
  have joint := (indepFun_iff_map_prod_eq_prod_map_map mt.aemeasurable x.measurable.aemeasurable).1
    (tail_independent_head (volume : Measure PhaseCircle))
  rw [x.map_eq] at joint
  have p : MeasurePreserving (fun w : CutPath => (tail w,w 0)) η (cutPathLaw.prod volume) :=
    ⟨mt.prodMk (measurable_pi_apply _),joint⟩
  have p' := ((MeasurePreserving.id cutPathLaw).prod unitRep_preserving).comp p
  have src := ((MeasurePreserving.id (μ : Measure PhaseSpace)).prod p').comp (phase_input_future_cuts μ hμ j l)
  have back := (measurePreserving_prodAssoc (μ : Measure PhaseSpace) cutPathLaw (volume.restrict (Ico (0:ℝ) 1))).symm
    MeasurableEquiv.prodAssoc
  convert back.comp src using 1
  funext z
  change (wordParameter b j l z,unitRep (z.2 l))=(wordParameter b j l z,unitRep (z.2 (l+(0:ℕ))))
  simp

/-- Attach the cuts to specified digit/piece pairs in chronological order
and store the resulting word newest first. -/
def cutStack (a : ℕ → ℝ) (d : ℕ → ℤ × ℤ) : ℕ → List CutLabel
  | 0 => []
  | n+1 => ⟨a n,(d n).1,(d n).2⟩ :: cutStack a d n

def trajectoryLabel (b : ℝ) (j : ℤ) (z : IntervalSource) := (timeDigit b j z,timePiece b j z)

theorem wordInput_trajectory {b : ℝ} (hb : b≠0) (l : ℤ) (z : IntervalSource) (d : ℕ → ℤ × ℤ) (n : ℕ) :
    wordInput b (cutStack (fun i => timeCut b (l+i) z) d n) (timeInput l z)=timeInput (l+n) z := by
  induction n with
  | zero => simp [cutStack,wordInput]
  | succ n ih =>
    simp only [cutStack,wordInput,ih,Nat.cast_succ,←add_assoc]
    have hx := (time_branch hb (l+n) z).1
    rw [hx,Int.fract]
    change _ = _-((⌊_⌋ : ℝ)-_)
    ring

/-- The actual labels select precisely the corresponding seed event,
with no anonymous branch-law hypothesis. -/
theorem labels_iff_wordEvent {b : ℝ} (hb : b≠0) (l : ℤ) (z : IntervalSource)
    (d : ℕ → ℤ × ℤ) (n : ℕ) :
    timeInput l z ∈ wordEvent b (timePhase b (l+n) z)
      (cutStack (fun i => timeCut b (l+i) z) d n) ↔
      ∀ i<n, trajectoryLabel b (l+i) z=d i := by
  induction n with
  | zero => simp [cutStack,wordEvent,timeInput,(unitRep_spec _).1]
  | succ n ih =>
    let j := l+(n:ℤ)
    let c : CutLabel := ⟨timeCut b j z,(d n).1,(d n).2⟩
    let W := branchParentPhase b c (timePhase b (j+1) z)
    let w := cutStack (fun i => timeCut b (l+i) z) d n
    have X := wordInput_trajectory hb l z d n
    change wordInput b w (timeInput l z)=timeInput j z at X
    rw [Nat.forall_lt_succ_right,Nat.cast_succ,←add_assoc]
    change (timeInput l z ∈ wordEvent b W w ∧ ⌊b*wordInput b w (timeInput l z)+c.cut⌋=c.digit ∧
      ⌊2*(unitRep (W 0)+wordInput b w (timeInput l z))⌋=c.piece) ↔ _ ∧ _
    rw [X]
    have parent (h : timeDigit b j z=c.digit) : W=timePhase b j z := by
      have off : timeOffset b j z=c.offset := by dsimp only [timeOffset,CutLabel.offset]; rw [h]
      dsimp only [W]; rw [(time_branch hb j z).2,off,branchParentPhase_update]
    constructor
    · rintro ⟨past,h,m⟩
      rw [parent h] at past m
      exact ⟨ih.1 past,Prod.ext h m⟩
    · rintro ⟨past,cur⟩
      have hd : timeDigit b j z=c.digit := congrArg Prod.fst cur
      rw [parent hd]
      exact ⟨ih.2 past,hd,congrArg Prod.snd cur⟩

end Takagi
