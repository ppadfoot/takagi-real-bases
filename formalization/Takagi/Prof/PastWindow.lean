import Takagi.Prof.PLBasic
import Takagi.PastWindow
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration

/-! The finite input intervals at a realized time, including their
one-step recursion and nesting as earlier labels are added. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory

def realizedLabel (b : ℝ) (j : ℤ) (z : IntervalSource) : CutLabel :=
  ⟨timeCut b j z,timeDigit b j z,timePiece b j z⟩

def pastStack (b : ℝ) (z : IntervalSource) : ℤ → ℕ → List CutLabel
  | _,0 => []
  | j,n+1 => realizedLabel b (j-1) z :: pastStack b z (j-1) n

def pastInterval (b : ℝ) (j : ℤ) (z : IntervalSource) (n : ℕ) :=
  wordInterval b (timePhase b j z) (pastStack b z j n)

theorem pastStack_chronological (b : ℝ) (z : IntervalSource) (l : ℤ) (n : ℕ) :
    pastStack b z (l+n) n =
      cutStack (fun i => timeCut b (l+i) z) (fun i => trajectoryLabel b (l+i) z) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pastStack,cutStack,Nat.cast_succ,←add_assoc,add_sub_cancel_right,ih,realizedLabel,trajectoryLabel]

private theorem pull_interval_iff {b : ℝ} (hb : 0<b) (c : CutLabel) (V : PhaseSpace) (w : List CutLabel) (y : ℝ) :
    let W := branchParentPhase b c V
    let x := (y+c.offset)/b
    y ∈ wordInterval b V (c::w) ↔ y ∈ Ico 0 1 ∧ x ∈ wordInterval b W w ∧
      pidx (unitRep (W 0)+x)=c.piece := by
  intro W x
  have bx : b*x=y+c.offset := by dsimp [x]; field_simp
  have rel : ⌊b*x+c.cut⌋=c.digit ↔ y ∈ Ico 0 1 := by
    rw [bx,show y+c.offset+c.cut=y+(c.digit:ℝ) by dsimp [CutLabel.offset]; ring,
      Int.floor_add_intCast,add_eq_right,Int.floor_eq_zero_iff]
  have step := tent_branch_interval_test hb c (unitRep (W 0)) (wordBounds b W w).1 (wordBounds b W w).2 x
  rw [rel,bx,add_sub_cancel_right] at step
  exact step.symm.trans (and_left_comm)

theorem pastInterval_step {b : ℝ} (hb : 0<b) (j : ℤ) (z : IntervalSource) (n : ℕ) (u : ℝ) :
    timeInput j z+u ∈ pastInterval b j z (n+1) ↔
      timeInput j z+u ∈ Ico 0 1 ∧
      timeInput (j-1) z+u/b ∈ pastInterval b (j-1) z n ∧
      pidx (unitRep (timePhase b (j-1) z 0)+(timeInput (j-1) z+u/b))=timePiece b (j-1) z := by
  let c := realizedLabel b (j-1) z
  have H := time_branch hb.ne' (j-1) z
  rw [sub_add_cancel] at H
  have phase : branchParentPhase b c (timePhase b j z)=timePhase b (j-1) z := by
    rw [H.2]; exact branchParentPhase_update _ _ _
  have x : (timeInput j z+u+c.offset)/b=timeInput (j-1) z+u/b := by
    have d : c.offset=timeOffset b (j-1) z := rfl
    rw [H.1,d]; field_simp; ring
  change _ ∈ wordInterval b (timePhase b j z) (c :: pastStack b z (j-1) n) ↔ _
  have step := pull_interval_iff hb c (timePhase b j z) (pastStack b z (j-1) n) (timeInput j z+u)
  dsimp only at step
  rw [phase,x] at step; exact step

theorem pastInterval_nested {b : ℝ} (hb : 0<b) (j : ℤ) (z : IntervalSource) :
    Antitone (pastInterval b j z) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing j with
  | zero =>
    intro x h
    obtain ⟨u,rfl⟩ : ∃ u, x=timeInput j z+u := ⟨x-timeInput j z,by ring⟩
    exact ((pastInterval_step hb j z 0 u).1 h).1
  | succ n ih =>
    intro x h
    obtain ⟨u,rfl⟩ : ∃ u, x=timeInput j z+u := ⟨x-timeInput j z,by ring⟩
    obtain ⟨a,p,k⟩ := (pastInterval_step hb j z (n+1) u).1 h
    exact (pastInterval_step hb j z n u).2 ⟨a,ih _ p,k⟩

/-- Sufficient and necessary constraints in input coordinates. The
backward displacement at depth h is exactly b⁻ʰ times the terminal one. -/
theorem pastInterval_iff {b : ℝ} (hb : 0<b) (j : ℤ) (z : IntervalSource) (n : ℕ) (u : ℝ) :
    timeInput j z+u ∈ pastInterval b j z n ↔
      (∀ h≤n, timeInput (j-h) z+(b⁻¹)^h*u ∈ Ico 0 1) ∧
      ∀ h≤n, 0 < h → pidx (unitRep (timePhase b (j-h) z 0)+(timeInput (j-h) z+(b⁻¹)^h*u))=timePiece b (j-h) z := by
  induction n generalizing j u with
  | zero =>
    simp only [Nat.le_zero,Nat.cast_zero,sub_zero,pow_zero,one_mul,forall_eq,lt_self_iff_false,
      false_implies,implies_true,and_true]
    rfl
  | succ n ih =>
    rw [pastInterval_step hb,ih]
    have idx (h : ℕ) : j-(h+1:ℕ)=j-1-(h:ℤ) := by push_cast; ring
    have scale (h : ℕ) : (b⁻¹)^(h+1)*u=(b⁻¹)^h*(u/b) := by rw [pow_succ]; ring
    have tail (h : ℕ) : (j-((h+1:ℕ):ℤ))=j-1-(h:ℤ) := idx h
    constructor
    · rintro ⟨now,⟨input,label⟩,recent⟩
      constructor
      · intro h small
        cases h with
        | zero => simpa using now
        | succ h => simpa only [tail,scale] using input h (by omega)
      · intro h small pos
        obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
        rw [tail,scale]
        cases h with
        | zero => simpa using recent
        | succ h => exact label (h+1) (by omega) (by omega)
    · rintro ⟨input,label⟩
      refine ⟨by simpa using input 0 (by omega),⟨?_,?_⟩,?_⟩
      · intro h small; simpa only [tail,scale] using input (h+1) (by omega)
      · intro h small _; simpa only [tail,scale] using label (h+1) (by omega) (by omega)
      · simpa [div_eq_mul_inv,mul_comm] using label 1 (by omega) (by omega)

end Takagi.Prof