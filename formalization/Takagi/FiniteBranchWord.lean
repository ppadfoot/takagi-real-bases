import Takagi.IntervalTrajectory

/-! Exact disintegration in each finite word of the digit and tent-piece
labels. The input before revealing the labels has uniform length. Each
specified word sends its seed interval onto an explicit interval at the
terminal time, with constant Jacobian. Empty fibres are allowed. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Filter
open scoped ENNReal

/-- Cut, integer branch digit, and half-period label at one transition. -/
structure CutLabel where
  cut : ℝ
  digit : ℤ
  piece : ℤ

def CutLabel.offset (c : CutLabel) := (c.digit:ℝ)-c.cut

def branchParentPhase (b : ℝ) (c : CutLabel) (V : PhaseSpace) : PhaseSpace :=
  fun i => (V-translationOrbit b c.offset) (i-1)

theorem branchParentPhase_update (b : ℝ) (c : CutLabel) (V : PhaseSpace) :
    branchParentPhase b c (phaseShift V+translationOrbit b c.offset)=V := by
  funext i
  simp only [branchParentPhase,add_sub_cancel_right]
  change V (i-1+1)=V i
  rw [sub_add_cancel]

/-- Words list the newest label first. -/
def wordInput (b : ℝ) : List CutLabel → ℝ → ℝ
  | [], t => t
  | c::w,t => Int.fract (b*wordInput b w t+c.cut)

def wordEvent (b : ℝ) : PhaseSpace → List CutLabel → Set ℝ
  | _,[] => Ico 0 1
  | V,c::w => let W := branchParentPhase b c V
    {t | t ∈ wordEvent b W w ∧ ⌊b*wordInput b w t+c.cut⌋=c.digit ∧
      ⌊2*(unitRep (W 0)+wordInput b w t)⌋=c.piece}

def wordBounds (b : ℝ) : PhaseSpace → List CutLabel → ℝ × ℝ
  | _,[] => (0,1)
  | V,c::w => let W := branchParentPhase b c V
    let P := wordBounds b W w
    let v := unitRep (W 0)
    (max 0 (b*max P.1 ((c.piece:ℝ)/2-v)-c.offset),
     min 1 (b*min P.2 (((c.piece:ℝ)+1)/2-v)-c.offset))

def wordInterval (b : ℝ) (V : PhaseSpace) (w : List CutLabel) :=
  Ico (wordBounds b V w).1 (wordBounds b V w).2

theorem wordInput_measurable (b : ℝ) (w : List CutLabel) : Measurable (wordInput b w) := by
  induction w with
  | nil => exact measurable_id
  | cons c w ih => exact ((measurable_const.mul ih).add_const c.cut).fract

theorem wordEvent_measurable (b : ℝ) (V : PhaseSpace) (w : List CutLabel) :
    MeasurableSet (wordEvent b V w) := by
  induction w generalizing V with
  | nil => exact measurableSet_Ico
  | cons c w ih =>
    have H := wordInput_measurable b w
    apply (ih _).inter
    exact (measurableSet_eq_fun ((measurable_const.mul H).add_const c.cut).floor measurable_const).inter
      (measurableSet_eq_fun (measurable_const.mul (measurable_const.add H)).floor measurable_const)

theorem tent_branch_interval_test {b : ℝ} (hb : 0<b) (c : CutLabel) (v L R x : ℝ) :
    (x∈Ico L R ∧ ⌊b*x+c.cut⌋=c.digit ∧ ⌊2*(v+x)⌋=c.piece) ↔
      b*x-c.offset ∈ Ico (max 0 (b*max L ((c.piece:ℝ)/2-v)-c.offset))
        (min 1 (b*min R (((c.piece:ℝ)+1)/2-v)-c.offset)) := by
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
    let D := {x : ℝ | ⌊b*x+c.cut⌋=c.digit ∧ ⌊2*(v+x)⌋=c.piece ∧ b*x-c.offset ∈ A}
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

/-- For every positive-probability word, division by its probability
gives normalized length on its terminal interval. -/
theorem finite_word_conditional_law {b : ℝ} (hb : 0<b) (V : PhaseSpace) (w : List CutLabel)
    (nonempty : 0<volume (wordEvent b V w)) (A : Set ℝ) :
    0<volume (wordInterval b V w) ∧
      volume (wordEvent b V w ∩ wordInput b w ⁻¹' A) / volume (wordEvent b V w) =
      volume (wordInterval b V w ∩ A) / volume (wordInterval b V w) := by
  have mass := finite_word_mass hb V w univ
  simp only [preimage_univ,inter_univ] at mass
  constructor
  · apply pos_iff_ne_zero.2; intro z; rw [mass,z,mul_zero] at nonempty; exact (lt_irrefl _ nonempty)
  rw [finite_word_mass hb,mass]
  have C : (ENNReal.ofReal b⁻¹)^w.length≠0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 (inv_pos.2 hb)).ne'
  have F : (ENNReal.ofReal b⁻¹)^w.length≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  exact ENNReal.mul_div_mul_left _ _ C F

end Takagi
