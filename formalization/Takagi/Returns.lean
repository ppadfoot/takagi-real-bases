import Takagi.Series

/-! Scale and translation identities for the actual two-sided series (equation F),
and the exact square mass formula (M) for bounded Lipschitz profiles. -/
noncomputable section
namespace Takagi
open MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

def incrementTerm (f : ℝ → ℝ) (b lam : ℝ) (V : ℤ → ℝ) (j : ℤ) (x : ℝ) :=
  lam^j * (f (V j + b^j*x) - f (V j))

def height (f : ℝ → ℝ) (b lam : ℝ) (V : ℤ → ℝ) (x : ℝ) :=
  ∑' j, incrementTerm f b lam V j x

def physical (V : ℤ → ℝ) (b x : ℝ) (j : ℤ) := V j + b^j*x

def shift (V : ℤ → ℝ) (n : ℕ) (j : ℤ) := V (j+n)

variable {f : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ}

theorem summable_increment (hf : LipschitzWith K f) (hm : ∀ t, ‖f t‖ ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (V : ℤ → ℝ) (x : ℝ) :
    Summable (fun j => incrementTerm f b lam V j x) := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have hp : 1 < b*lam := (inv_lt_iff_one_lt_mul₀' hb0).mp hs
  apply Summable.of_nat_of_neg
  · apply ((summable_geometric_of_lt_one hl.le h1).mul_left (M+M)).of_norm_bounded _
    intro n
    simp only [incrementTerm, zpow_natCast, norm_mul, Real.norm_of_nonneg (pow_nonneg hl.le n)]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hm _) (hm _)))
      (pow_nonneg hl.le n)).trans_eq (mul_comm _ _)
  · apply ((summable_geometric_of_lt_one (inv_nonneg.mpr (mul_pos hb0 hl).le)
      ((inv_lt_one₀ (mul_pos hb0 hl)).mpr hp)).mul_left ((K:ℝ)*|x|)).of_norm_bounded _
    intro n
    have H := hf.dist_le_mul (V (-(n:ℤ)) + b^(-(n:ℤ))*x) (V (-(n:ℤ)))
    simp only [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (zpow_pos hb0 _)] at H
    rw [incrementTerm, norm_mul, Real.norm_of_nonneg (zpow_pos hl _).le, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left H (zpow_pos hl _).le).trans_eq ?_
    simp only [zpow_neg, zpow_natCast, mul_inv_rev, mul_pow, inv_pow]
    ring

theorem height_translate (hf : LipschitzWith K f) (hm : ∀ t, ‖f t‖ ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (V : ℤ → ℝ) (x u : ℝ) :
    height f b lam (physical V b x) u = height f b lam V (x+u) - height f b lam V x := by
  unfold height
  rw [← (summable_increment hf hm hb hs h1 V (x+u)).tsum_sub
    (summable_increment hf hm hb hs h1 V x)]
  apply tsum_congr
  intro j
  simp only [incrementTerm, physical, mul_add, add_assoc]
  ring

theorem height_scale (hb : b ≠ 0) (hl : lam ≠ 0) (V : ℤ → ℝ) (n : ℕ) (x : ℝ) :
    height f b lam V x = lam^n * height f b lam (shift V n) (b^n*x) := by
  unfold height
  rw [← (Equiv.addRight (n:ℤ)).tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [Equiv.coe_addRight, incrementTerm, shift, zpow_add₀ hb, zpow_add₀ hl, zpow_natCast]
  rw [mul_assoc]
  ring

def returnSet (f : ℝ → ℝ) (b lam : ℝ) (V : ℤ → ℝ) (r : ℝ) :=
  {u : ℝ | |u| ≤ 1 ∧ |height f b lam V u| ≤ r}

/-- An unnormalised mass in parameter coordinates. The horizontal input window
is the whole interval of radius b⁻ⁿ; hence this also gives the mass for any
input interval containing that window, divided by its length under normalisation. -/
theorem square_return_mass (hf : LipschitzWith K f) (hm : ∀ t, ‖f t‖ ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (V : ℤ → ℝ) (x : ℝ) (n : ℕ) :
    volume {y : ℝ | |y-x| ≤ (b^n)⁻¹ ∧ |height f b lam V y-height f b lam V x| ≤ (b^n)⁻¹} =
      ENNReal.ofReal ((b^n)⁻¹) * volume (returnSet f b lam (shift (physical V b x) n) (((b*lam)^n)⁻¹)) := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have hbn := pow_pos hb0 n
  have hln := pow_pos hl n
  let A := returnSet f b lam (shift (physical V b x) n) (((b*lam)^n)⁻¹)
  have he : {y : ℝ | |y-x| ≤ (b^n)⁻¹ ∧ |height f b lam V y-height f b lam V x| ≤ (b^n)⁻¹} =
      (fun y : ℝ => y + (-x)) ⁻¹' ((fun u : ℝ => b^n*u) ⁻¹' A) := by
    ext y
    change (_ ∧ _) ↔ (|b^n*(y + -x)| ≤ 1 ∧ _)
    rw [← sub_eq_add_neg, abs_mul, abs_of_pos hbn]
    have hh := height_translate hf hm hb hs h1 V x (y-x)
    rw [show x+(y-x)=y by ring, height_scale hb0.ne' hl.ne' _ n (y-x)] at hh
    rw [← hh, abs_mul, abs_of_pos hln]
    change (_ ∧ _) ↔ (_ ∧ _ ≤ ((b*lam)^n)⁻¹)
    rw [mul_pow, mul_inv_rev]
    constructor <;> rintro ⟨h, k⟩ <;> constructor
    · calc
        _ ≤ b^n*(b^n)⁻¹ := mul_le_mul_of_nonneg_left h hbn.le
        _ = 1 := mul_inv_cancel₀ hbn.ne'
    · simpa only [← mul_assoc, inv_mul_cancel₀ hln.ne', one_mul] using
        (mul_le_mul_of_nonneg_left k (inv_pos.mpr hln).le)
    · simpa only [← mul_assoc, inv_mul_cancel₀ hbn.ne', one_mul, mul_one] using
        (mul_le_mul_of_nonneg_left h (inv_pos.mpr hbn).le)
    · simpa only [← mul_assoc, mul_inv_cancel₀ hln.ne', one_mul] using
        (mul_le_mul_of_nonneg_left k hln.le)
  rw [he, measure_preimage_add_right, Real.volume_preimage_mul_left hbn.ne', abs_of_pos (inv_pos.mpr hbn)]
end Takagi
