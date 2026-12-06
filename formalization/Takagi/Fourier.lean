import Takagi.Series
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Fourier coefficients of the single tent wave with the period-one convention. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Complex Real AddCircle
open scoped Interval Topology

private theorem tent_left {x : ℝ} (hx : x ∈ Icc 0 (1/2)) : tent x = x := by
  rw [tent_eq_round, abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨hx.1, by linarith [hx.2]⟩]
  exact min_eq_left (by linarith [hx.2])

private theorem tent_right {x : ℝ} (hx : x ∈ Icc (1/2) 1) : tent x = 1-x := by
  rcases eq_or_lt_of_le hx.2 with rfl | h
  · norm_num [tent_eq_round]
  rw [tent_eq_round, abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨by linarith [hx.1], h⟩]
  exact min_eq_right (by linarith [hx.1])

private def primitive (w m c : ℂ) (t : ℝ) :=
  exp (w*t) * ((m*t+c)/w - m/w^2)

private theorem affine_integral {w : ℂ} (hw : w ≠ 0) (m c : ℂ) (a b : ℝ) :
    (∫ t in a..b, exp (w*(t:ℂ))*(m*t+c)) = primitive w m c b - primitive w m c a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have dt : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := by simpa using Complex.ofRealCLM.hasDerivAt (x := t)
    have h := ((dt.const_mul w).cexp).mul ((((dt.const_mul m).add_const c).div_const w).sub_const (m/w^2))
    convert h using 1
    field_simp [hw]; ring
  · exact (by fun_prop : Continuous (fun t : ℝ => exp (w*(t:ℂ))*(m*t+c))).intervalIntegrable _ _

private theorem tent_integral {w : ℂ} (hw : w ≠ 0) (hper : exp w = 1) :
    (∫ t in (0:ℝ)..1, exp (w*(t:ℂ))*(tent t:ℂ)) = 2*(1-exp (w/2))/w^2 := by
  have hc : Continuous (fun t : ℝ => exp (w*(t:ℂ))*(tent t:ℂ)) :=
    (by fun_prop : Continuous (fun t : ℝ => exp (w*(t:ℂ)))).mul
      (Complex.continuous_ofReal.comp tent_lipschitz.continuous)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1/2:ℝ))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have l : (∫ t in (0:ℝ)..1/2, exp (w*(t:ℂ))*(tent t:ℂ)) =
      ∫ t in (0:ℝ)..1/2, exp (w*(t:ℂ))*((1:ℂ)*t+0) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simp [tent_left hx]
  have r : (∫ t in (1/2:ℝ)..1, exp (w*(t:ℂ))*(tent t:ℂ)) =
      ∫ t in (1/2:ℝ)..1, exp (w*(t:ℂ))*((-1:ℂ)*t+1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simp [tent_right hx]; ring
  rw [l,r,affine_integral hw,affine_integral hw]
  simp only [primitive, ofReal_one, ofReal_zero, mul_zero, Complex.exp_zero, ofReal_div, ofReal_ofNat,
    mul_one, hper, one_mul, add_zero, zero_add, ← div_eq_mul_one_div]
  generalize exp (w/2) = z
  field_simp [hw]
  ring_nf
  simp only [inv_pow]
  field_simp [hw]; ring

/-- All positive integer Fourier coefficients, without a phase or slope assumption. -/
theorem tent_fourier (k : ℕ) (hk : k ≠ 0) :
    fourierCoeffOn (a := 0) (b := 1) (by norm_num) (fun x => (tent x : ℂ)) (k:ℤ) =
      ((-1:ℂ)^k-1)/(2*(Real.pi:ℂ)^2*(k:ℂ)^2) := by
  let w : ℂ := -(k:ℂ)*(2*Real.pi*Complex.I)
  have hw : w ≠ 0 := by
    dsimp [w]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero (neg_ne_zero.mpr hn) (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
  have he : exp w = 1 := by simpa [w] using Complex.exp_int_mul_two_pi_mul_I (-(k:ℤ))
  have hh : exp (w/2) = (-1:ℂ)^k := by
    rw [show w/2=(k:ℂ)*(-(Real.pi*Complex.I)) by dsimp [w]; ring,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; simp
  rw [fourierCoeffOn_eq_integral]
  norm_num only [sub_zero, div_one, one_smul]
  simp only [fourier_coe_apply, Int.cast_neg, Int.cast_natCast, div_one, smul_eq_mul]
  have eqw : 2*(Real.pi:ℂ)*Complex.I*(-(k:ℂ)) = w := by dsimp [w]; ring
  rw [eqw]
  simp only [sub_zero, ofReal_one, div_one]
  rw [tent_integral hw he,hh]
  dsimp [w]
  field_simp [Real.pi_ne_zero, hk]; ring_nf; simp [Complex.I_sq]; ring

end Takagi
