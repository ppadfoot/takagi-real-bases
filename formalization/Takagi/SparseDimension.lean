import Takagi.SparseLower
import Takagi.MassDistribution

/-! # Hausdorff dimension of sparse graphs

If `n_{k+1} - n_k → ∞` and `limsup n_{k+1}/n_k ≤ R`, the graph of the sparse series
over every nondegenerate interval has Hausdorff dimension at least
`1 + (1-α)/(1-α+αR)`; with the upper bound this gives the exact value when
`n_{k+1}/n_k → R`. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

/-- Exponents grow faster than every linear function when the gaps tend to infinity. -/
theorem eventually_linear_le {n : ℕ → ℕ} (hn : StrictMono n)
    (gaps : Tendsto (fun k => n (k+1) - n k) atTop atTop) (C : ℝ) :
    ∀ᶠ k in atTop, C * (k + 1) ≤ n k := by
  obtain ⟨k2, hk2⟩ := (gaps.eventually_ge_atTop (⌈2 * C⌉₊ + 1)).exists_forall_of_atTop
  have grow : ∀ k, k2 ≤ k → (k - k2) * (⌈2 * C⌉₊ + 1) ≤ n k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have g := hk2 k hk
      have : n k < n (k+1) := hn (Nat.lt_succ_self k)
      have e : (k + 1 - k2) * (⌈2 * C⌉₊ + 1) = (k - k2) * (⌈2 * C⌉₊ + 1) + (⌈2 * C⌉₊ + 1) := by
        rw [show k + 1 - k2 = (k - k2) + 1 by omega, add_mul, one_mul]
      omega
  filter_upwards [eventually_ge_atTop (2 * k2 + 2)] with k hk
  have g := grow k (by omega)
  have g' : ((k - k2 : ℕ) : ℝ) * ((⌈2 * C⌉₊ : ℝ) + 1) ≤ n k := by exact_mod_cast g
  have c1 : 2 * C ≤ ⌈2 * C⌉₊ := Nat.le_ceil _
  have kk : (k + 1 : ℝ) ≤ 2 * ((k - k2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; have : (2 * k2 + 2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rcases le_or_lt C 0 with hC | hC
  · have : (0:ℝ) ≤ n k := Nat.cast_nonneg _
    nlinarith
  · have hkk : (0:ℝ) ≤ ((k - k2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem sparseDim_antitone {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {R R' : ℝ} (hR : 0 ≤ R) (h : R ≤ R') :
    sparseDim α R' ≤ sparseDim α R := by
  unfold sparseDim
  have d1 : 0 < 1 - α + α * R := by nlinarith
  have d2 : 0 < 1 - α + α * R' := by nlinarith
  have : (1 - α) / (1 - α + α * R') ≤ (1 - α) / (1 - α + α * R) :=
    div_le_div_of_nonneg_left (by linarith) d1 (by nlinarith)
  linarith

namespace SparseLowerHyp
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {p0 ℓ c : ℝ}
  (H : SparseLowerHyp q K M b lam n p0 ℓ c) (w : ℕ → ℝ)
include H

/-- Exponent bookkeeping: the constant of the ball bound is absorbed. -/
theorem const_absorb {α A Cb ε δ R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hA : 1 ≤ A) (hCb : 0 < Cb)
    (hε : 0 < ε) (hδ : 0 < δ) (hR : 1 ≤ R) (G : ℕ) (hG0 : 0 < G)
    (hG : 2 * (1 - α) * (R + δ) * Real.log A / (α * ε * Real.log b) ≤ G)
    (k0 : ℕ) : ∀ᶠ k in atTop, ∀ j t : ℕ, j ≤ k →
      (n (k+1) : ℝ) ≤ (R + δ) * n k →
      (t : ℝ) ≤ ((1 - α) * n (k+1) + (-Real.log ℓ / Real.log b)) / (α * G) + 1 →
      (4 / ℓ) ^ (j+1) * b ^ n k0 * Cb * A ^ (t+1) ≤ b ^ (2 * ε * n k) := by
  have Lb : 0 < Real.log b := Real.log_pos H.hb
  have b0 := H.b0
  have ℓ0 := H.ℓ_pos
  set L0 := -Real.log ℓ / Real.log b
  have L00 : 0 ≤ L0 := div_nonneg (by have := Real.log_nonpos ℓ0.le (by linarith [H.ℓ_le]); linarith) Lb.le
  have logA : 0 ≤ Real.log A := Real.log_nonneg hA
  have l4 : 0 < Real.log (4 / ℓ) := Real.log_pos (by rw [lt_div_iff₀ ℓ0]; linarith [H.ℓ_le])
  set C0 := n k0 * Real.log b + Real.log Cb + (L0 / (α * G) + 2) * Real.log A
  have e1 := eventually_linear_le H.mono H.gaps (4 * Real.log (4 / ℓ) / (3 * ε * Real.log b))
  have e2 := eventually_linear_le H.mono H.gaps (4 * |C0| / (3 * ε * Real.log b))
  filter_upwards [e1, e2] with k hk1 hk2 j t hj hratio ht
  have G0 : (0:ℝ) < G := by exact_mod_cast hG0
  have εLb : 0 < ε * Real.log b := mul_pos hε Lb
  -- bound on `(t+1) log A`
  have tA : ((t:ℝ) + 1) * Real.log A ≤ ε * Real.log b / 2 * n k + (L0 / (α * G) + 2) * Real.log A := by
    have h1 : (t:ℝ) + 1 ≤ (1 - α) * (R + δ) * n k / (α * G) + (L0 / (α * G) + 2) := by
      have : (1 - α) * n (k+1) ≤ (1 - α) * ((R + δ) * n k) :=
        mul_le_mul_of_nonneg_left hratio (by linarith)
      have : ((1 - α) * n (k+1) + L0) / (α * G) ≤ ((1 - α) * ((R + δ) * n k) + L0) / (α * G) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have e : ((1 - α) * ((R + δ) * n k) + L0) / (α * G) = (1 - α) * (R + δ) * n k / (α * G) + L0 / (α * G) := by
        field_simp; ring
      linarith
    have h2 : (1 - α) * (R + δ) * n k / (α * G) * Real.log A ≤ ε * Real.log b / 2 * n k := by
      have hG' : 2 * (1 - α) * (R + δ) * Real.log A ≤ G * (α * ε * Real.log b) := by
        rwa [div_le_iff₀ (by positivity)] at hG
      have nk : (0:ℝ) ≤ n k := Nat.cast_nonneg _
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc ((t:ℝ) + 1) * Real.log A ≤ ((1 - α) * (R + δ) * n k / (α * G) + (L0 / (α * G) + 2)) * Real.log A :=
          mul_le_mul_of_nonneg_right h1 logA
      _ ≤ _ := by rw [add_mul]; linarith
  -- the logarithm of the constant
  have logC : Real.log ((4 / ℓ) ^ (j+1) * b ^ n k0 * Cb * A ^ (t+1)) ≤ 2 * ε * n k * Real.log b := by
    have p1 : (4 / ℓ) ^ (j+1) ≠ 0 := by positivity
    have p2 : b ^ n k0 ≠ 0 := by positivity
    have p3 : A ^ (t+1) ≠ 0 := by have : 0 < A := by linarith
                                  positivity
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero p1 p2) hCb.ne') p3, Real.log_mul (mul_ne_zero p1 p2) hCb.ne',
      Real.log_mul p1 p2, Real.log_pow, Real.log_pow, Real.log_pow]
    have hj' : ((j+1 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : j + 1 ≤ k + 1)
    have a1 : ((j+1 : ℕ) : ℝ) * Real.log (4 / ℓ) ≤ (k + 1) * Real.log (4 / ℓ) :=
      mul_le_mul_of_nonneg_right hj' l4.le
    have a2 : (k + 1) * Real.log (4 / ℓ) ≤ 3 * ε * Real.log b / 4 * n k := by
      have := hk1
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
      linarith
    have a3 : C0 ≤ 3 * ε * Real.log b / 4 * n k := by
      have h := hk2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
      have h1 : C0 ≤ |C0| := le_abs_self _
      have kk : (1:ℝ) ≤ k + 1 := by have : (0:ℝ) ≤ k := Nat.cast_nonneg _; linarith
      have h2 : |C0| ≤ |C0| * (k + 1) := le_mul_of_one_le_right (abs_nonneg _) kk
      calc C0 ≤ |C0| * (k + 1) := h1.trans h2
        _ = (4 * |C0| * (k + 1)) / 4 := by ring
        _ ≤ (n k * (3 * ε * Real.log b)) / 4 := div_le_div_of_nonneg_right h (by norm_num)
        _ = 3 * ε * Real.log b / 4 * n k := by ring
    have e : ((t+1 : ℕ) : ℝ) = (t:ℝ) + 1 := by push_cast; ring
    rw [e]
    simp only [C0] at a3
    linarith
  calc (4 / ℓ) ^ (j+1) * b ^ n k0 * Cb * A ^ (t+1) = Real.exp (Real.log ((4 / ℓ) ^ (j+1) * b ^ n k0 * Cb * A ^ (t+1))) := by
        rw [Real.exp_log (by positivity)]
    _ ≤ Real.exp (2 * ε * n k * Real.log b) := Real.exp_le_exp.2 logC
    _ = b ^ (2 * ε * n k) := by rw [Real.rpow_def_of_pos b0]; ring_nf

end SparseLowerHyp

end Takagi
