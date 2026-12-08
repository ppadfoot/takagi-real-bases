import Takagi.Prof.PLBasic
import Takagi.WordSampling
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord

/-! Sampling finite label words under the stationary source. Revealing
the terminal phase and the complete future sequence of cuts leaves one
uniform real seed. The two observed labels at every step select exactly
the word cell used in the interval computation. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Function MeasurableSpace
open scoped ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure PhaseCircle) := ⟨UnitAddCircle.measure_univ⟩

def trajectoryLabel (b : ℝ) (j : ℤ) (z : IntervalSource) := (timeDigit b j z,timePiece b j z)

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
      pidx (unitRep (W 0)+wordInput b w (timeInput l z))=c.piece) ↔ _ ∧ _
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

end Takagi.Prof