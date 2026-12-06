import Takagi.WindowInformation

/-! Block information of a normalized actual cell is the original fine
cell information less the coarse cell information, including endpoints. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem scale_block_address {d : ℕ} (a v : Fin d → ℝ) (k l : ℕ) (i : Fin d) :
    translatedCell a v (k+l) i = cubeAddress l (translatedCellPoint a v k) i +
      (2:ℤ)^l * translatedCell a v k i := by
  let z := (2:ℝ)^k*(v i-a i)
  have he : (2:ℝ)^(k+l)*(v i-a i)=(2:ℝ)^l*Int.fract z+(((2:ℤ)^l*⌊z⌋ : ℤ):ℝ) := by
    push_cast; rw [←mul_add,Int.fract_add_floor,pow_add]; dsimp [z]; ring
  change ⌊(2:ℝ)^(k+l)*(v i-a i)⌋ = _
  rw [he,Int.floor_add_intCast]; rfl

theorem block_cell_preimage {d : ℕ} (a u : Fin d → ℝ) (k l : ℕ) (hl : 0<l) :
    (fun v => translatedCellPoint a v k) ⁻¹' (dyadicWord l ⁻¹' {dyadicWord l (translatedCellPoint a u k)}) ∩
      ((fun v => translatedCell a v k) ⁻¹' {translatedCell a u k}) =
      (fun v => translatedCell a v (k+l)) ⁻¹' {translatedCell a u (k+l)} := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [dyadicWord_cell_eq_grid]
  ext v
  change (cubeAddress _ (translatedCellPoint a v k)=cubeAddress _ (translatedCellPoint a u k) ∧ translatedCell a v k=translatedCell a u k) ↔ _
  constructor
  · rintro ⟨h,c⟩; funext i
    change translatedCell a v (k+(l+1)) i = translatedCell a u (k+(l+1)) i
    rw [scale_block_address,scale_block_address,c,h]
  · intro h
    change translatedCell a v (k+(l+1))=translatedCell a u (k+(l+1)) at h
    have c : translatedCell a v k=translatedCell a u k := by
      funext i; rw [←translatedCell_parent (Nat.le_add_right k (l+1)) a v i,
        ←translatedCell_parent (Nat.le_add_right k (l+1)) a u i,h]
    refine ⟨funext (fun i => ?_),c⟩
    have e := congrFun h i
    rw [scale_block_address,scale_block_address,c] at e; exact add_right_cancel e

theorem block_cell_information {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s) {v : Ω → Fin d → ℝ}
    (mv : Measurable v) (a : Fin d → ℝ) (k l : ℕ) (hl : 0<l) :
    let Y := cellWindowPair μ s (fun _ => a) v k
    ∀ᵐ x ∂μ, (Y x).1.val (dyadicWord l ⁻¹' {dyadicWord l (Y x).2})≠0 ∧
      cellInformation (dyadicWord l) (Y x) = prefixCellInformation μ s a v (k+l) x-prefixCellInformation μ s a v k x := by
  intro Y
  filter_upwards [normalized_prefix_cell_law μ ms mv a k, normalized_prefix_cell_law μ ms mv a (k+l)] with x coarse fine
  let η := condDistrib v s μ (s x)
  let cell (j : ℕ) := (fun z => translatedCell a z j) ⁻¹' {translatedCell a (v x) j}
  let U := dyadicWord l ⁻¹' {dyadicWord l (Y x).2}
  have mU : MeasurableSet U := measurable_dyadicWord d l (measurableSet_singleton _)
  have mp : Measurable (fun z => translatedCellPoint a z k) :=
    (translated_cell_measurable (a := fun _ : Fin d → ℝ => a) (u := id) measurable_const measurable_id k).2
  have mass : (Y x).1.val U = (η (cell k))⁻¹*η (cell (k+l)) := by
    change condDistrib (fun z => translatedCellPoint a (v z) k) (fun z => (s z, translatedCell a (v z) k)) μ _ U=_
    have law := coarse.2
    change condDistrib (fun z => translatedCellPoint a (v z) k) (fun z => (s z, translatedCell a (v z) k)) μ _ = (η (cell k))⁻¹ • (η.restrict (cell k)).map (fun z => translatedCellPoint a z k) at law
    rw [law,Measure.smul_apply,smul_eq_mul,Measure.map_apply mp mU,Measure.restrict_apply (mp mU)]
    rw [show (fun z => translatedCellPoint a z k) ⁻¹' U ∩ cell k = cell (k+l) from block_cell_preimage a (v x) k l hl]
  have pc := (ENNReal.toReal_pos coarse.1 (measure_ne_top _ _)).ne'
  have pf := (ENNReal.toReal_pos fine.1 (measure_ne_top _ _)).ne'
  refine ⟨?_,?_⟩
  · change (Y x).1.val U≠0; rw [mass]; exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) fine.1
  · change -Real.log ((Y x).1.val U).toReal = -Real.log (η (cell (k+l))).toReal-(-Real.log (η (cell k)).toReal)
    rw [mass,ENNReal.toReal_mul,ENNReal.toReal_inv,Real.log_mul (inv_ne_zero pc) pf,Real.log_inv]; ring

end Takagi
