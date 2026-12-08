import Takagi.Prof.PLBasic
import Takagi.FiniteBranchWord
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory

/-! Exact disintegration in each finite word of the digit and tent-piece
labels. The input before revealing the labels has uniform length. Each
specified word sends its seed interval onto an explicit interval at the
terminal time, with constant Jacobian. Empty fibres are allowed. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set MeasureTheory Filter
open scoped ENNReal

def wordEvent (b : ℝ) : PhaseSpace → List CutLabel → Set ℝ
  | _,[] => Ico 0 1
  | V,c::w => let W := branchParentPhase b c V
    {t | t ∈ wordEvent b W w ∧ ⌊b*wordInput b w t+c.cut⌋=c.digit ∧
      pidx (unitRep (W 0)+wordInput b w t)=c.piece}

def wordBounds (b : ℝ) : PhaseSpace → List CutLabel → ℝ × ℝ
  | _,[] => (0,1)
  | V,c::w => let W := branchParentPhase b c V
    let P := wordBounds b W w
    let v := unitRep (W 0)
    (max 0 (b*max P.1 (pieceStart c.piece-v)-c.offset),
     min 1 (b*min P.2 (pieceStart (c.piece+1)-v)-c.offset))

def wordInterval (b : ℝ) (V : PhaseSpace) (w : List CutLabel) :=
  Ico (wordBounds b V w).1 (wordBounds b V w).2

theorem tent_branch_interval_test {b : ℝ} (hb : 0<b) (c : CutLabel) (v L R x : ℝ) :
    (x∈Ico L R ∧ ⌊b*x+c.cut⌋=c.digit ∧ pidx (v+x)=c.piece) ↔
      b*x-c.offset ∈ Ico (max 0 (b*max L (pieceStart c.piece-v)-c.offset))
        (min 1 (b*min R (pieceStart (c.piece+1)-v)-c.offset)) := by
  rw [pidx_eq_iff]
  simp only [mem_Ico,Int.floor_eq_iff,max_le_iff,lt_min_iff,
    sub_le_sub_iff_right,sub_lt_sub_iff_right,mul_le_mul_left hb,mul_lt_mul_left hb,
    max_le_iff,lt_min_iff,CutLabel.offset]
  constructor
  · rintro ⟨⟨a,d⟩,⟨h,i⟩,f,g⟩
    exact ⟨⟨by linarith,a,by linarith⟩,by linarith,d,by linarith⟩
  · rintro ⟨⟨h,a,f⟩,i,d,g⟩
    exact ⟨⟨a,d⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem affine_preimage_length {b : ℝ} (hb : 0<b) (d : ℝ) (A : Set ℝ) :
    volume ((fun x : ℝ => b*x-d) ⁻¹' A) = ENNReal.ofReal b⁻¹ * volume A := by
  have eq : (fun x : ℝ => b*x-d) = (fun z : ℝ => z+(-d)) ∘ (fun x : ℝ => b*x) := rfl
  rw [eq,preimage_comp,Real.volume_preimage_mul_left hb.ne',abs_of_pos (inv_pos.mpr hb),measure_preimage_add_right]

/-- Joint probability of the specified word and an arbitrary terminal
input event at fixed terminal phase and fixed cuts. -/
theorem finite_word_mass {b : ℝ} (hb : 0<b) (V : PhaseSpace) (w : List CutLabel) (A : Set ℝ) :
    volume (wordEvent b V w ∩ wordInput b w ⁻¹' A) =
      (ENNReal.ofReal b⁻¹)^w.length * volume (wordInterval b V w ∩ A) := by
  induction w generalizing V A with
  | nil => simp [wordEvent,wordInput,wordInterval,wordBounds]
  | cons c w ih =>
    let W := branchParentPhase b c V
    let v := unitRep (W 0)
    let D := {x : ℝ | ⌊b*x+c.cut⌋=c.digit ∧ pidx (v+x)=c.piece ∧ b*x-c.offset ∈ A}
    have eq : wordEvent b V (c::w) ∩ wordInput b (c::w) ⁻¹' A =
        wordEvent b W w ∩ wordInput b w ⁻¹' D := by
      ext t
      let x := wordInput b w t
      change ((_ ∧ ⌊b*x+c.cut⌋=c.digit ∧ _) ∧ Int.fract (b*x+c.cut) ∈ A) ↔
        (_ ∧ ⌊b*x+c.cut⌋=c.digit ∧ _ ∧ b*x-c.offset ∈ A)
      have val (h : ⌊b*x+c.cut⌋=c.digit) : Int.fract (b*x+c.cut)=b*x-c.offset := by
        rw [Int.fract,h,CutLabel.offset]; ring
      constructor
      · rintro ⟨⟨p,h,m⟩,q⟩
        exact ⟨p,h,m,val h ▸ q⟩
      · rintro ⟨p,h,m,q⟩
        exact ⟨⟨p,h,m⟩,(val h).symm ▸ q⟩
    have fibre : wordInterval b W w ∩ D =
        (fun x : ℝ => b*x-c.offset) ⁻¹' (wordInterval b V (c::w) ∩ A) := by
      ext x
      have test := tent_branch_interval_test hb c v (wordBounds b W w).1 (wordBounds b W w).2 x
      change (_ ∧ _ ∧ _ ∧ _) ↔ _ ∧ _
      constructor
      · rintro ⟨p,h,m,q⟩; exact ⟨test.1 ⟨p,h,m⟩,q⟩
      · rintro ⟨h,q⟩; obtain ⟨p,d,m⟩ := test.2 h; exact ⟨p,d,m,q⟩
    rw [eq,ih,fibre,affine_preimage_length hb]
    simp only [List.length_cons,pow_succ,mul_assoc]

end Takagi.Prof