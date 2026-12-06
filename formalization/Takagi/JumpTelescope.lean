import Takagi.Cancellation

/-! The telescoping implication of the jump equation, for an arbitrary
time-dependent family of bounded Lipschitz primitives and any positive lag. -/
noncomputable section
namespace Takagi
open scoped NNReal

/-- In the notation of the jump equation, take Gⱼ(t) = fⱼ(vt). This covers
nonconstant phases and every lag, including irrational roots of rational bases. -/
theorem jump_primitive_telescope {b lam m M : ℝ} {K : ℝ≥0} (h : ℕ)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (f : ℝ → ℝ) (V : ℤ → ℝ) (G : ℤ → ℝ → ℝ)
    (hG : ∀ j t, ‖G j t‖ ≤ M) (hLip : ∀ j, LipschitzWith K (G j))
    (primitive : ∀ j t, f (V j+t) = m + G j t - lam^h * G (j+h) (b^h*t)) :
    (∀ x, profileSeries f b lam V x = m/(1-lam) +
        ∑ j ∈ Finset.range h, lam^j * G (j:ℤ) (b^j*x)) ∧
    (∀ x, height f b lam V x = 0) := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have hp := (inv_lt_iff_one_lt_mul₀' hb0).mp hs
  constructor
  · intro x
    let a (j : ℕ) := lam^j*G j (b^j*x)
    have sum : Summable a := by
      apply ((summable_geometric_of_lt_one hl.le h1).mul_right M).of_norm_bounded _
      intro j
      dsimp only [a]; rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hl.le _)]
      exact mul_le_mul_of_nonneg_left (hG _ _) (pow_nonneg hl.le _)
    have shiftSum := (summable_nat_add_iff h).mpr sum
    have geom := (hasSum_geometric_of_lt_one hl.le h1).mul_left m
    calc
      _ = ∑' j : ℕ, (m*lam^j + a j - a (j+h)) := by
        apply tsum_congr; intro j
        simp only [primitive,a,Nat.cast_add,pow_add]
        rw [show b^j*b^h*x = b^h*(b^j*x) by ring]; ring
      _ = _ := by
        rw [(geom.summable.add sum).tsum_sub shiftSum, geom.summable.tsum_add sum,geom.tsum_eq,
          ← sum.sum_add_tsum_nat_add h]
        change _ = m/(1-lam) + ∑ j ∈ Finset.range h, a j
        rw [div_eq_mul_inv]; ring
  · intro x
    let a (j : ℤ) := lam^j*(G j (b^j*x) - G j 0)
    have sum : Summable a := by
      apply Summable.of_nat_of_neg
      · apply ((summable_geometric_of_lt_one hl.le h1).mul_right (M+M)).of_norm_bounded _
        intro n
        simp only [a,zpow_natCast,norm_mul,Real.norm_of_nonneg (pow_nonneg hl.le _)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hG _ _) (hG _ _)))
          (pow_nonneg hl.le _)
      · have hq := (inv_lt_one₀ (mul_pos hb0 hl)).mpr hp
        apply ((summable_geometric_of_lt_one (inv_nonneg.mpr (mul_pos hb0 hl).le) hq).mul_right
          ((K:ℝ)*|x|)).of_norm_bounded _
        intro n
        let j : ℤ := -(n:ℤ)
        have bh := (hLip j).dist_le_mul (b^j*x) 0
        simp only [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (zpow_pos hb0 _)] at bh
        change ‖lam^j*(G j (b^j*x)-G j 0)‖ ≤ _
        rw [norm_mul,Real.norm_of_nonneg (zpow_pos hl _).le,Real.norm_eq_abs]
        apply (mul_le_mul_of_nonneg_left bh (zpow_pos hl _).le).trans_eq
        dsimp only [j]
        simp only [zpow_neg,zpow_natCast,mul_inv_rev,inv_pow,mul_pow]; ring
    let e := Equiv.addRight (h:ℤ)
    have sum' : Summable (fun j : ℤ => a (j+h)) := sum.comp_injective e.injective
    have sh : (∑' j : ℤ, a (j+h)) = ∑' j, a j := e.tsum_eq a
    calc
      _ = ∑' j : ℤ, (a j-a (j+h)) := by
        apply tsum_congr; intro j
        have h0 := primitive j 0
        rw [add_zero,mul_zero] at h0
        simp only [incrementTerm,primitive,h0,a,zpow_add₀ hb0.ne',zpow_add₀ hl.ne',zpow_natCast]
        rw [show b^j*b^h*x = b^h*(b^j*x) by ring]; ring
      _ = _ := by rw [sum.tsum_sub sum',sh,sub_self]

end Takagi
