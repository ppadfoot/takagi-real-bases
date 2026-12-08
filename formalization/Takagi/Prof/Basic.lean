import Takagi.OrbitHarmonic
import Takagi.Returns

/-! # Normalized profiles

The Theorem A development is written for the tent `x ↦ dist(x, ℤ)`. The files in
`Takagi/Prof` generalize it to an arbitrary *normalized profile*: a `1`-periodic,
`1`-Lipschitz function with values in `[0, 1/2]`. Every nonconstant periodic
Lipschitz function becomes normalized after an affine change `ψ ↦ aψ + c`, which
does not change any dimension.

Inside the namespace `Takagi.Prof` the name `tent` denotes the profile, so that
the generalized copies of the tent files read verbatim. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology

/-- A normalized periodic profile. -/
class Profile where
  /-- The profile. -/
  fn : ℝ → ℝ
  periodic : ∀ x : ℝ, fn (x + 1) = fn x
  lip : LipschitzWith 1 fn
  nonneg : ∀ x, 0 ≤ fn x
  le_half : ∀ x, fn x ≤ 1/2

namespace Prof
variable [Profile]

/-- The profile (named `tent` so that generalized copies read verbatim). -/
def tent (x : ℝ) : ℝ := Profile.fn x

theorem tent_add_one (x : ℝ) : tent (x + 1) = tent x := Profile.periodic x

theorem tent_add_int (x : ℝ) (k : ℤ) : tent (x + k) = tent x := by
  induction k using Int.induction_on with
  | hz => simp
  | hp n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, tent_add_one, ih]
  | hn n ih =>
    have := tent_add_one (x + ((-(n:ℤ) - 1 : ℤ) : ℝ))
    rw [add_assoc, show ((-(n:ℤ) - 1 : ℤ) : ℝ) + 1 = ((-(n:ℤ) : ℤ) : ℝ) by push_cast; ring, ih] at this
    exact this.symm

theorem tent_lipschitz : LipschitzWith 1 tent := Profile.lip

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := Profile.nonneg x

theorem tent_le_half (x : ℝ) : tent x ≤ 1/2 := Profile.le_half x

theorem tent_norm_le (x : ℝ) : ‖tent x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (tent_nonneg x)]; linarith [tent_le_half x]

theorem abs_tent_sub_le_half (x y : ℝ) : |tent x - tent y| ≤ 1/2 := by
  rw [abs_le]; constructor <;> linarith [tent_nonneg x, tent_nonneg y, tent_le_half x, tent_le_half y]

theorem abs_tent_sub_le (x y : ℝ) : |tent x - tent y| ≤ |x - y| := by
  have := tent_lipschitz.dist_le_mul x y
  simpa [Real.dist_eq] using this

theorem tent_periodic : Function.Periodic tent 1 := tent_add_one

/-- The profile on the circle. -/
noncomputable def ctent : PhaseCircle → ℝ := tent_periodic.lift

@[simp] theorem ctent_coe (x : ℝ) : ctent (x : PhaseCircle) = tent x := rfl

theorem exists_small_lift (d : PhaseCircle) : ∃ y : ℝ, ((y:ℝ) : PhaseCircle) = d ∧ |y| = ‖d‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective d
  refine ⟨r - round r, ?_, ?_⟩
  · have : (((round r : ℤ) : ℝ) : PhaseCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨round r, by simp⟩
    rw [AddCircle.coe_sub, this, sub_zero]
  · change _ = ‖((r:ℝ) : PhaseCircle)‖
    rw [AddCircle.norm_eq]; simp

theorem abs_ctent_sub_le (a d : PhaseCircle) : |ctent (a + d) - ctent a| ≤ ‖d‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl, hy⟩ := exists_small_lift d
  rw [← hy, ← AddCircle.coe_add]
  change |tent (x + y) - tent x| ≤ |y|
  simpa using abs_tent_sub_le (x + y) x

theorem ctent_nonneg (a : PhaseCircle) : 0 ≤ ctent a := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a; exact tent_nonneg x

theorem ctent_le_half (a : PhaseCircle) : ctent a ≤ 1/2 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a; exact tent_le_half x

theorem lipschitz_ctent : LipschitzWith 1 ctent := by
  apply LipschitzWith.of_dist_le_mul
  intro a a'
  have := abs_ctent_sub_le a' (a - a')
  rw [add_sub_cancel] at this
  simpa [Real.dist_eq, dist_eq_norm] using this

theorem continuous_ctent : Continuous ctent := lipschitz_ctent.continuous

/-- No two-sided phase cancels: every two-sided increment function is somewhere nonzero. -/
class NoCancel (b lam : ℝ) : Prop where
  out : ∀ V : ℤ → ℝ, ∃ t : ℝ, height tent b lam V t ≠ 0

end Prof
end Takagi
