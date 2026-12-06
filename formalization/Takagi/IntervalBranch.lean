import Takagi.IntervalEntropy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lebesgue measure on an affine interval branch. -/
noncomputable section
namespace Takagi
open Set MeasureTheory
open scoped ENNReal

/-- Subprobability on the part of an interval that goes to the given
child interval under x ↦ b*x-d. Its total mass and its entire conditional
law follow from the same interval Jacobian. -/
theorem affine_interval_branch {b L a c : ℝ} (hb : 0<b) (hL : 0<L) (hac : a<c) (d : ℝ) :
    let h := fun t : ℝ => (t+d)/b
    let J := Icc (h a) (h c)
    let ρ := (ENNReal.ofReal L)⁻¹ • (volume.restrict J : Measure ℝ)
    let ν := (ENNReal.ofReal (c-a))⁻¹ • (volume.restrict (Icc a c) : Measure ℝ)
    (ρ univ).toReal = (c-a)/(b*L) ∧ ρ=ρ univ • ν.map h := by
  intro h J ρ ν
  have hp := sub_pos.2 hac
  have mh : Measurable h := (measurable_id.add_const d).div_const b
  have pre : h ⁻¹' J = Icc a c := by
    ext z
    change ((a+d)/b ≤ (z+d)/b ∧ (z+d)/b≤(c+d)/b) ↔ _
    simp only [div_le_div_iff_of_pos_right hb,add_le_add_iff_right,mem_Icc]
  have mv : (volume : Measure ℝ).map h = ENNReal.ofReal b • volume := by
    change Measure.map ((fun z : ℝ => z*b⁻¹) ∘ (fun z : ℝ => z+d)) volume = _
    have m1 : Measurable (fun z : ℝ => z*b⁻¹) := measurable_id.mul_const _
    have m2 : Measurable (fun z : ℝ => z+d) := measurable_id.add_const _
    rw [←Measure.map_map m1 m2,
      map_add_right_eq_self,Real.map_volume_mul_right (inv_ne_zero hb.ne'),inv_inv,abs_of_pos hb]
  have mj : (volume.restrict (Icc a c) : Measure ℝ).map h = ENNReal.ofReal b • volume.restrict J := by
    rw [←pre,←Measure.restrict_map mh measurableSet_Icc,mv,Measure.restrict_smul]
  have mass : ρ univ = (ENNReal.ofReal L)⁻¹*(ENNReal.ofReal (c-a)/ENNReal.ofReal b) := by
    dsimp only [ρ,J,h]
    rw [Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Icc,smul_eq_mul,
      show (c+d)/b-(a+d)/b=(c-a)/b by ring,ENNReal.ofReal_div_of_pos hb]
  refine ⟨?_,?_⟩
  · rw [mass,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hL.le,ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal hb.le]
    ring
  · change (ENNReal.ofReal L)⁻¹ • volume.restrict J =
      ρ univ • ((ENNReal.ofReal (c-a))⁻¹ • (volume.restrict (Icc a c) : Measure ℝ)).map h
    rw [Measure.map_smul,mj,mass,smul_smul,smul_smul]
    congr 1
    have pb := ENNReal.ofReal_pos.2 hb
    have pc := ENNReal.ofReal_pos.2 hp
    rw [div_eq_mul_inv]
    calc
      _ = (ENNReal.ofReal L)⁻¹*(((ENNReal.ofReal (c-a))*(ENNReal.ofReal (c-a))⁻¹)*
            ((ENNReal.ofReal b)⁻¹*ENNReal.ofReal b)) := by
              rw [ENNReal.mul_inv_cancel pc.ne' ENNReal.ofReal_ne_top,
                ENNReal.inv_mul_cancel pb.ne' ENNReal.ofReal_ne_top]; simp
      _ = _ := by ring

end Takagi
