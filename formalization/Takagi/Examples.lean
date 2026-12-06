import Takagi.Bounds
import Takagi.StripMass
import Takagi.Cancellation
import Takagi.Resonance
import Mathlib.Data.Real.GoldenRatio

/-! Explicit parameter choices from the paper. -/
noncomputable section
namespace Takagi
open MeasureTheory Set
open scoped NNReal

/-- Writing λ as b^{-a} makes the dimension upper bound equal to 2-a. -/
theorem graph_dim_power_upper {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (p : ℕ → ℝ) (I : Set ℝ) : dimH (graph b (b^(-a)) p I) ≤ ENNReal.ofReal (2-a) := by
  have hb0 := zero_lt_one.trans hb
  have hs : b⁻¹ < b^(-a) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hb (by linarith)
  have hl : b^(-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  have H := graph_dim_supercritical_upper hb hs hl p I
  rw [Real.log_rpow hb0, mul_div_cancel_right₀ _ (Real.log_pos hb).ne',← sub_eq_add_neg] at H
  exact H

theorem golden_ratio_upper (p : ℕ → ℝ) (I : Set ℝ) :
    dimH (graph goldenRatio (goldenRatio^(-(3/4:ℝ))) p I) ≤ ENNReal.ofReal (5/4) := by
  convert graph_dim_power_upper one_lt_gold
    (by norm_num : (0:ℝ)<3/4) (by norm_num) p I using 1
  norm_num

/-- The Fibonacci identity rules out every positive integral power at the
golden ratio, so only the leading harmonic can occur. -/
theorem golden_no_integral_power (n : ℕ) (hn : 0 < n) : ¬ IntegralPower goldenRatio n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rintro ⟨k,hk⟩
  have h := (fib_golden_exp' j).trans hk
  have hf : 0 < Nat.fib (j+1) := Nat.fib_pos.mpr (by omega)
  apply gold_irrational
  refine ⟨((k:ℚ) - Nat.fib j)/Nat.fib (j+1),?_⟩
  push_cast
  apply (div_eq_iff (by exact_mod_cast hf.ne' : (Nat.fib (j+1):ℝ) ≠ 0)).mpr
  linarith

theorem golden_first_harmonic_norm (lam : ℝ) (z : ℕ → ℂ) (hz : ‖z 0‖ = 1) :
    ‖∑' n : ℕ, firstTerm goldenRatio lam z n‖ = (Real.pi^2)⁻¹ := by
  rw [first_harmonic_nonresonant golden_no_integral_power,tentCoeff_one,norm_mul,hz]
  simp [Complex.norm_real,abs_of_pos Real.pi_pos]

theorem exp_four_upper (p : ℕ → ℝ) (I : Set ℝ) :
    dimH (graph (Real.exp 4) (Real.exp (-2)) p I) ≤ ENNReal.ofReal (3/2) := by
  have hb : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
  have h := graph_dim_power_upper hb (by norm_num : (0:ℝ)<1/2) (by norm_num) p I
  rw [← Real.exp_mul] at h
  norm_num at h ⊢
  exact h

/-- For a dilation coboundary the zero phase is a two-sided cancelling
witness. At a rational base q/p take g(t)=u(pt) to get u(pt)-λu(qt). -/
theorem coboundary_height_zero {g : ℝ → ℝ} {M b lam : ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hm : ∀ t, ‖g t‖ ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (x : ℝ) :
    height (fun t => g t - lam*g (b*t)) b lam (fun _ => 0) x = 0 := by
  let a (j : ℤ) := incrementTerm g b lam (fun _ => 0) j x
  have sum : Summable a := summable_increment hg hm hb hs h1 _ _
  let e := Equiv.addRight (1:ℤ)
  have next : Summable (fun j : ℤ => a (j+1)) := sum.comp_injective e.injective
  have reindex : (∑' j : ℤ, a (j+1)) = ∑' j, a j := e.tsum_eq a
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  calc
    _ = ∑' j, (a j - a (j+1)) := by
      unfold height
      apply tsum_congr; intro j
      simp only [a,incrementTerm,zero_add,mul_zero,zpow_add_one₀ hb0.ne',zpow_add_one₀ hl.ne']
      rw [show b^j*b*x = b*(b^j*x) by ring]
      ring
    _ = 0 := by rw [sum.tsum_sub next,reindex,sub_self]

/-- The two test cases have unconditional two-sided dimension bounds.
The lower endpoint is strict. The exact upper endpoints remain separate goals. -/
theorem golden_ratio_dimension_bounds (p : ℕ → ℝ) (I : Set ℝ) (hi : (interior I).Nonempty) :
    1 < dimH (graph goldenRatio (goldenRatio^(-(3/4:ℝ))) p I) ∧
    dimH (graph goldenRatio (goldenRatio^(-(3/4:ℝ))) p I) ≤ ENNReal.ofReal (5/4) := by
  have hs : goldenRatio⁻¹ < goldenRatio^(-(3/4:ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_gold (by norm_num)
  have hl := Real.rpow_lt_one_of_one_lt_of_neg one_lt_gold (by norm_num : -(3/4:ℝ)<0)
  obtain ⟨d,hd,h⟩ := tent_graph_dim_strict_lower one_lt_gold hs hl
  have hpos := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hd)).mpr hd
  rw [ENNReal.ofReal_one] at hpos
  exact ⟨hpos.trans_le (h p I hi),golden_ratio_upper p I⟩

theorem exp_four_dimension_bounds (p : ℕ → ℝ) (I : Set ℝ) (hi : (interior I).Nonempty) :
    1 < dimH (graph (Real.exp 4) (Real.exp (-2)) p I) ∧
    dimH (graph (Real.exp 4) (Real.exp (-2)) p I) ≤ ENNReal.ofReal (3/2) := by
  have hb : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hs : (Real.exp 4)⁻¹ < Real.exp (-2) := by rw [← Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hl : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨d,hd,h⟩ := tent_graph_dim_strict_lower hb hs hl
  have hpos := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hd)).mpr hd
  rw [ENNReal.ofReal_one] at hpos
  exact ⟨hpos.trans_le (h p I hi),exp_four_upper p I⟩

end Takagi
