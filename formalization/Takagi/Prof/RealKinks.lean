import Takagi.Prof.PLBasic
import Takagi.RealKinks

/-! # Knot lattices of a piecewise affine profile

The knots of level `j` in a contracting coordinate, for the real and complex
conjugate parameters, and one distinguished knot carrying a slope jump. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
open Set Filter
open scoped Topology

variable [PLProfile]

/-- The slope of the profile (named as for the tent). -/
def tentSlope (x : ℝ) : ℝ := slope x

theorem abs_tentSlope_le (x : ℝ) : |tentSlope x| ≤ 1 := abs_slope_le x

theorem tentSlope_add_int (x : ℝ) (k : ℤ) : tentSlope (x+k) = tentSlope x := slope_add_int x k

theorem measurable_tentSlope : Measurable tentSlope := measurable_slope

theorem norm_mul_tentSlope_le {q : ℝ} (hq : 0 ≤ q) (i : ℕ) (x : ℝ) : ‖q^i * tentSlope x‖ ≤ q^i := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
  exact mul_le_of_le_one_right (pow_nonneg hq _) (abs_tentSlope_le _)

/-- The increment on one affine piece. -/
theorem tent_increment_on_piece (x y : ℝ) (same : pidx y = pidx x) :
    tent y - tent x = tentSlope x * (y - x) := increment_of_pidx same

theorem tentSlope_eq_of_half_index {x y : ℝ} (h : pidx x = pidx y) : tentSlope x = tentSlope y :=
  slope_eq_of_pidx h

/-- The past slope (named as for the tent). -/
def pastSlopeValue (q : ℝ) (V : ℤ → ℝ) := ∑' k : ℕ, q^(k+1)*tentSlope (V (Int.negSucc k))

theorem pastSlopeValue_eq (q : ℝ) (V : ℤ → ℝ) : pastSlopeValue q V = pastSlope q V := rfl

/-- A point between two points of one piece is in that piece. -/
theorem pidx_between {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (h : pidx x = pidx z) :
    pidx y = pidx x := le_antisymm (h ▸ pidx_mono hyz) (pidx_mono hxy)

/-- Precisely the points where `U + x/c^j` is a knot of the profile. -/
def kinkLattice (c U : ℝ) (j : ℕ) : Set ℝ :=
  {x | ∃ (i : Fin PLProfile.N) (k : ℤ), U + x/c^j = PLProfile.knot i + k}

theorem mem_kinkLattice_iff {c U x : ℝ} (j : ℕ) :
    x ∈ kinkLattice c U j ↔ ∃ (i : Fin PLProfile.N) (k : ℤ), U + x/c^j = PLProfile.knot i + k := Iff.rfl

/-- A point which is not a knot has a neighbourhood with constant slope. -/
theorem tentSlope_eventually_eq {x : ℝ} (hx : ∀ i (k : ℤ), x ≠ PLProfile.knot i + k) :
    ∀ᶠ y in 𝓝 x, tentSlope y = tentSlope x := slope_eventually_eq hx

/-- Two points in different pieces are separated by a knot. -/
theorem exists_knot_between {x y : ℝ} (hxy : x ≤ y) (h : pidx x ≠ pidx y) :
    ∃ (i : Fin PLProfile.N) (k : ℤ), PLProfile.knot i + k ∈ Ioc x y := by
  by_contra no
  push_neg at no
  apply h
  apply samePiece_iff_pidx.1
  intro i k hk
  rw [min_eq_left hxy, max_eq_right hxy] at hk
  exact no i k hk

/-- The slope is constant when a continuous argument on a connected set avoids
the knots. -/
theorem tentSlope_eq_on_preconnected {X : Type*} [TopologicalSpace X] {J : Set X}
    (hJ : IsPreconnected J) {f : X → ℝ} (hf : ContinuousOn f J)
    (clear : ∀ w ∈ J, ∀ i (k : ℤ), f w ≠ PLProfile.knot i + k)
    {w z : X} (hw : w ∈ J) (hz : z ∈ J) : tentSlope (f w) = tentSlope (f z) := by
  have key {v t : X} (hv : v ∈ J) (ht : t ∈ J) (le : f v ≤ f t) : pidx (f v) = pidx (f t) := by
    by_contra ne
    obtain ⟨i, k, hk⟩ := exists_knot_between le ne
    obtain ⟨s, hs, eq⟩ := hJ.intermediate_value hv ht hf ⟨hk.1.le, hk.2⟩
    exact clear s hs i k eq
  rcases le_total (f w) (f z) with h | h
  · exact slope_eq_of_pidx (key hw hz h)
  · exact (slope_eq_of_pidx (key hz hw h)).symm

/-! ### A distinguished knot with a jump -/

theorem jump_spec : ∃ κ ε sl sr : ℝ, 0 < ε ∧ sl ≠ sr ∧
    (∀ y, κ - ε < y → y < κ → slope y = sl) ∧ (∀ y, κ ≤ y → y < κ + ε → slope y = sr) := exists_jump

/-- The jump point. -/
def jumpPt : ℝ := Classical.choose jump_spec
/-- A clearance around the jump point. -/
def jumpGap : ℝ := Classical.choose (Classical.choose_spec jump_spec)
/-- The slope just left of the jump point. -/
def slopeL : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec jump_spec))
/-- The slope at and just right of the jump point. -/
def slopeR : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec jump_spec)))

theorem jumpGap_pos : 0 < jumpGap :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec jump_spec)))).1

theorem slopeL_ne_slopeR : slopeL ≠ slopeR :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec jump_spec)))).2.1

theorem slope_left_of_jump {y : ℝ} (h0 : jumpPt - jumpGap < y) (h1 : y < jumpPt) : slope y = slopeL :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec jump_spec)))).2.2.1 y h0 h1

theorem slope_right_of_jump {y : ℝ} (h0 : jumpPt ≤ y) (h1 : y < jumpPt + jumpGap) : slope y = slopeR :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec jump_spec)))).2.2.2 y h0 h1

/-- The size of the jump. -/
def jumpSize : ℝ := |slopeR - slopeL|

theorem jumpSize_pos : 0 < jumpSize := abs_pos.2 (sub_ne_zero.2 slopeL_ne_slopeR.symm)

theorem jumpSize_le : jumpSize ≤ 2 := by
  unfold jumpSize
  obtain ⟨y, hy⟩ : ∃ y, jumpPt ≤ y ∧ y < jumpPt + jumpGap := ⟨jumpPt, le_rfl, by linarith [jumpGap_pos]⟩
  have a := slope_right_of_jump hy.1 hy.2
  have b := slope_left_of_jump (show jumpPt - jumpGap < jumpPt - jumpGap/2 by linarith [jumpGap_pos])
    (show jumpPt - jumpGap/2 < jumpPt by linarith [jumpGap_pos])
  have := abs_slope_le y
  have := abs_slope_le (jumpPt - jumpGap/2)
  rw [← a, ← b]
  calc |slope y - slope (jumpPt - jumpGap/2)| ≤ |slope y| + |slope (jumpPt - jumpGap/2)| := abs_sub _ _
    _ ≤ 2 := by linarith

/-- Translates of the jump point: the slope jumps across each of them. -/
theorem slope_jump_at {k : ℤ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s < jumpGap) (ht0 : 0 < t) (ht1 : t < jumpGap) :
    |slope (jumpPt + k + s) - slope (jumpPt + k - t)| = jumpSize := by
  rw [show jumpPt + k + s = (jumpPt + s) + k by ring, show jumpPt + k - t = (jumpPt - t) + k by ring,
    slope_add_int, slope_add_int, slope_right_of_jump (by linarith) (by linarith),
    slope_left_of_jump (by linarith) (by linarith)]
  rfl

end Takagi.Prof
