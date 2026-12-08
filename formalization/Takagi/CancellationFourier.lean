import Takagi.BohrMeans

/-! # The Fourier test for cancellation

Fix a polygonal profile `ψ = m + ∑ cᵢ B(· - aᵢ)`. Its Fourier coefficients are
`Aₖ = -(∑ cᵢ e(-k aᵢ))/(4π²k²)`. For a two-sided phase `θ` and an increment
`u`, the function `t ↦ F_θ(t+u) - F_θ(t)` is an absolutely convergent
trigonometric series with frequencies `k bʲ` and coefficients
`λʲ Aₖ e(kθⱼ)(e(k bʲ u) - 1)`. If `θ` cancels, its Bohr means vanish, so for
every real `D ≠ 0` the coefficients at frequency `D` sum to zero:
`∑_{k bʲ = D} λʲ Aₖ e(kθⱼ) = 0`. Without rational powers of `b` only `j = 0`
contributes at integer frequencies, so a cancelling phase forces a constant
profile. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real

/-- Fourier coefficients of the slope jumps. -/
def jumpHat {n : ℕ} (a c : Fin n → ℝ) (k : ℤ) : ℂ := ∑ i, (c i : ℂ) * cexp2 (-(k * a i))

/-- Fourier coefficients of the profile. -/
def coefA {n : ℕ} (a c : Fin n → ℝ) (k : ℤ) : ℂ := -(jumpHat a c k) / (4 * π^2 * (k:ℂ)^2)

theorem coefA_zero {n : ℕ} (a c : Fin n → ℝ) : coefA a c 0 = 0 := by simp [coefA]

theorem norm_jumpHat_le {n : ℕ} (a c : Fin n → ℝ) (k : ℤ) : ‖jumpHat a c k‖ ≤ ∑ i, |c i| := by
  unfold jumpHat
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_cexp2, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_coefA_le {n : ℕ} (a c : Fin n → ℝ) (k : ℤ) :
    ‖coefA a c k‖ ≤ (∑ i, |c i|) * |(k:ℝ)| ^ (-2:ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp [coefA_zero]
  have kp : 0 < |(k:ℝ)| := abs_pos.2 (by exact_mod_cast hk)
  unfold coefA
  rw [norm_div, norm_neg]
  have den : ‖(4 * π^2 * (k:ℂ)^2 : ℂ)‖ = 4 * π^2 * |(k:ℝ)|^2 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  rw [den, Real.rpow_neg kp.le, Real.rpow_two]
  have h4 : 1 ≤ 4 * π^2 := by nlinarith [Real.two_le_pi]
  calc ‖jumpHat a c k‖ / (4 * π ^ 2 * |(k:ℝ)| ^ 2) ≤ (∑ i, |c i|) / (|(k:ℝ)| ^ 2) := by
        apply div_le_div₀ (by positivity) (norm_jumpHat_le a c k) (by positivity)
        nlinarith [pow_pos kp 2]
    _ = _ := by rw [div_eq_mul_inv]

/-- **Fourier expansion of a polygonal profile.** -/
theorem profile_hasSum {ψ : ℝ → ℝ} {n : ℕ} {a c : Fin n → ℝ} {m : ℝ}
    (repr : ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i)) (x : ℝ) :
    HasSum (fun k : ℤ => coefA a c k * cexp2 (k * x)) ((ψ x - m : ℝ) : ℂ) := by
  have each (i : Fin n) : HasSum (fun k : ℤ => (c i : ℂ) * ((-(1 / (4 * π^2 * (k:ℂ)^2))) *
      fourier k ((x - a i : ℝ) : UnitAddCircle))) ((c i * bernB (x - a i) : ℝ) : ℂ) := by
    push_cast; exact (hasSum_bernB (x - a i)).mul_left _
  have H := hasSum_sum (s := Finset.univ) fun i _ => each i
  rw [repr x, add_sub_cancel_left]
  push_cast at H ⊢
  convert H using 1
  funext k
  rw [coefA, jumpHat, neg_div, Finset.sum_div, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [fourier_eq_cexp2, show (k:ℝ) * (x - a i) = -(k * a i) + k * x by ring, cexp2_add]
  ring

theorem coefA_summable {n : ℕ} (a c : Fin n → ℝ) : Summable (fun k : ℤ => ‖coefA a c k‖) :=
  ((Real.summable_abs_int_rpow (b := 2) (by norm_num)).mul_left (∑ i, |c i|)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => norm_coefA_le a c k)

/-- `min(2, 2π|y|) ≤ 2(π|y|)^s` for `0 ≤ s ≤ 1`. -/
theorem norm_cexp2_sub_one_le_rpow (y : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖cexp2 y - 1‖ ≤ 2 * (π * |y|) ^ s := by
  set z := π * |y|
  have z0 : 0 ≤ z := by positivity
  rcases eq_or_lt_of_le z0 with z00 | zpos
  · have y0 : y = 0 := by
      have : |y| = 0 := by
        have := z00.symm; simp only [z, mul_eq_zero, Real.pi_ne_zero, false_or] at this; exact this
      exact abs_eq_zero.1 this
    subst y0; simp only [cexp2_zero, sub_self, norm_zero]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg z0 s)
  rcases le_total z 1 with h | h
  · calc ‖cexp2 y - 1‖ ≤ 2 * π * |y| := norm_cexp2_sub_one_le y
      _ = 2 * z := by ring
      _ ≤ 2 * z ^ s := by
          have := Real.rpow_le_rpow_of_exponent_ge zpos h hs1
          rw [Real.rpow_one] at this; linarith
  · calc ‖cexp2 y - 1‖ ≤ 2 := norm_cexp2_sub_one_le_two y
      _ ≤ 2 * z ^ s := by
          have := Real.one_le_rpow h hs0; linarith

end Takagi
