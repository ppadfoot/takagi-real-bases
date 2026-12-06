import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-! The tent wave, its literal real-power series, and its horizontal projection. -/
noncomputable section
open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

namespace Takagi

def tent (x : ℝ) : ℝ := infDist x (range (Int.cast : ℤ → ℝ))

theorem tent_eq_round (x : ℝ) : tent x = |x - round x| := by
  apply le_antisymm
  · simpa only [Real.dist_eq] using
      (infDist_le_dist_of_mem (x := x) (mem_range_self (round x) : (round x : ℝ) ∈ range (Int.cast : ℤ → ℝ)))
  · apply (le_infDist (range_nonempty (Int.cast : ℤ → ℝ))).mpr
    rintro _ ⟨k, rfl⟩
    exact round_le x k

theorem tent_add_int (x : ℝ) (k : ℤ) : tent (x + k) = tent x := by
  simp only [tent_eq_round, round_add_intCast, Int.cast_add]
  congr 1
  ring

theorem tent_lipschitz : LipschitzWith 1 tent := lipschitz_infDist_pt _

theorem tent_norm_le (x : ℝ) : ‖tent x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, tent_eq_round, abs_abs]
  linarith [abs_sub_round x]

def term (b lam : ℝ) (phase : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  lam ^ j * tent (b ^ j * x + phase j)

def series (b lam : ℝ) (phase : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' j, term b lam phase j x

theorem norm_term_le {lam : ℝ} (hl : 0 ≤ lam) (b : ℝ) (phase : ℕ → ℝ) (j : ℕ) (x : ℝ) :
    ‖term b lam phase j x‖ ≤ lam ^ j := by
  rw [term, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl _)]
  exact mul_le_of_le_one_right (pow_nonneg hl _) (tent_norm_le _)

theorem summable_term {lam : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1) (b : ℝ)
    (phase : ℕ → ℝ) (x : ℝ) : Summable (fun j ↦ term b lam phase j x) :=
  (summable_geometric_of_lt_one hl h1).of_norm_bounded _ (fun j ↦ norm_term_le hl b phase j x)

theorem continuous_series {lam : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1)
    (b : ℝ) (phase : ℕ → ℝ) : Continuous (series b lam phase) := by
  apply continuous_tsum (u := fun j : ℕ ↦ lam ^ j)
  · intro j
    exact continuous_const.mul (tent_lipschitz.continuous.comp (by fun_prop : Continuous (fun x : ℝ => b^j*x+phase j)))
  · exact summable_geometric_of_lt_one hl h1
  · exact norm_term_le hl b phase

theorem series_add_int_phase (b lam : ℝ) (phase : ℕ → ℝ) (k : ℕ → ℤ) :
    series b lam (fun n => phase n + k n) = series b lam phase := by
  funext x
  apply tsum_congr
  intro n
  simp only [term, ← add_assoc, tent_add_int]

def graph (b lam : ℝ) (phase : ℕ → ℝ) (I : Set ℝ) : Set ℂ :=
  (fun x : ℝ => (⟨x, series b lam phase x⟩ : ℂ)) '' I

theorem one_le_graph_dim (b lam : ℝ) (phase : ℕ → ℝ) {I : Set ℝ}
    (hi : (interior I).Nonempty) : 1 ≤ dimH (graph b lam phase I) := by
  have hp : Complex.reCLM '' graph b lam phase I = I := by
    rw [graph, image_image]
    exact image_id I
  have h := Complex.reCLM.lipschitz.dimH_image_le (graph b lam phase I)
  rw [hp, Real.dimH_of_nonempty_interior hi, Module.finrank_self, Nat.cast_one] at h
  exact h

theorem term_increment {b lam : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ lam)
    (phase : ℕ → ℝ) (j : ℕ) (x y : ℝ) :
    |term b lam phase j x - term b lam phase j y| ≤ |x-y| * (b*lam)^j := by
  rw [term, term, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hl _)]
  have h := tent_lipschitz.dist_le_mul (b^j*x + phase j) (b^j*y + phase j)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_right_eq_sub,
    ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb j)] at h
  calc
    _ ≤ lam^j * (b^j * |x-y|) := mul_le_mul_of_nonneg_left h (pow_nonneg hl _)
    _ = _ := by rw [mul_pow]; ring

end Takagi
