import Takagi.PastEndpoints
import Takagi.PastWindow
import Takagi.ConjugateDirectionLaw

/-! # Past half-cells are constant on the parent interval

On the surviving interval at time `j` every past level of the phase at time
`j` stays in one half-period of the tent. The observed pieces of the past
trajectory are exactly these half-periods. -/

noncomputable section
namespace Takagi
open Set MeasureTheory

theorem circle_lifts_int {x y : ℝ} (eq : (x:PhaseCircle) = (y:PhaseCircle)) : ∃ k : ℤ, x = y + k := by
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 eq)
  have ex : (k:ℝ)=x-y := by simpa [zsmul_eq_mul] using hk
  exact ⟨k, by linarith⟩

theorem floor_two_add_int (x : ℝ) (k : ℤ) : ⌊2*(x+k)⌋ = ⌊2*x⌋ + 2*k := by
  have e : 2*(x+(k:ℝ)) = 2*x + ((2*k:ℤ):ℝ) := by push_cast; ring
  rw [e, Int.floor_add_intCast]

/-- **Past half-cells on the surviving interval.** -/
theorem surviving_past_halfcells {b : ℝ} (hb : 0 < b) (j : ℤ) (z : IntervalSource) {x : ℝ}
    (hx : x ∈ survivingInterval b j z) (h : ℕ) (hh : 0 < h) :
    ⌊2*(phaseLift (timePhase b j z (-(h:ℤ))) + (b⁻¹)^h * x)⌋ =
      ⌊2*(phaseLift (timePhase b j z (-(h:ℤ))) + (b⁻¹)^h * timeInput j z)⌋ := by
  set u := x - timeInput j z
  have mem : timeInput j z + u ∈ pastInterval b j z h := by
    have := mem_iInter.1 hx h; simpa [u] using this
  have piece := ((pastInterval_iff hb j z h u).1 mem).2 h le_rfl hh
  set A := unitRep (timePhase b (j-h) z 0) + timeInput (j-h) z
  set B := phaseLift (timePhase b j z (-(h:ℤ))) + (b⁻¹)^h * timeInput j z
  have circ : (A : PhaseCircle) = (B : PhaseCircle) := by
    simp only [A, B, AddCircle.coe_add, (unitRep_spec _).2, (phaseLift_spec _).2, timePhase,
      Pi.sub_apply, translationOrbit, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_add, zpow_zero, one_mul]
    rw [zpow_neg, zpow_natCast, inv_pow]
    have : -(h:ℤ) + j = j - h := by ring
    rw [this]; abel
  obtain ⟨k, hk⟩ := circle_lifts_int circ
  have e1 : phaseLift (timePhase b j z (-(h:ℤ))) + (b⁻¹)^h * x = (A + (b⁻¹)^h * u) + ((-k : ℤ) : ℝ) := by
    simp only [u]; rw [hk]; push_cast; ring
  have e2 : B = A + ((-k : ℤ) : ℝ) := by rw [hk]; push_cast; ring
  have tp : timePiece b (j-h) z = ⌊2*A⌋ := rfl
  rw [e1, e2, floor_two_add_int, floor_two_add_int]
  have : timeInput (j-h) z + (b⁻¹)^h * u = timeInput (j - h) z + (b⁻¹)^h * u := rfl
  rw [show A + (b⁻¹)^h * u = unitRep (timePhase b (j-h) z 0) + (timeInput (j-h) z + (b⁻¹)^h * u) by
    simp only [A]; ring, piece, tp]

end Takagi
