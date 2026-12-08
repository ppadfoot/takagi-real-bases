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

theorem gap_sum {G : ℕ} {k1 : ℕ} (hg : ∀ k ≥ k1, G ≤ n (k+1) - n k) {k : ℕ} (hk : k1 ≤ k) (t : ℕ) :
    n k + t * G ≤ n (k + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := hg (k + t) (by omega)
    have h2 : n (k + t) < n (k + t + 1) := H.mono (Nat.lt_succ_self (k + t))
    rw [show k + (t+1) = k + t + 1 by ring, add_mul, one_mul]
    omega

/-- The lower bound for the mass of small squares, at all small scales. -/
theorem mass_bound {α ε δ R : ℝ} (hα : α = -(Real.log lam / Real.log b)) (hε : 0 < ε) (hδ : 0 < δ)
    (hR : 1 ≤ R) (hdel : sparseDim α R - ε ≤ sparseDim α (R + δ))
    {k0 : ℕ} (m0 : ℤ) (hk0 : 1 ≤ k0) (hbig : ∀ k, k0 ≤ k + 1 → BigGap K b lam n ℓ c k)
    {G : ℕ} (hG0 : 0 < G) (hgap : ∀ k ≥ k0, G ≤ n (k+1) - n k)
    (hrat : ∀ k ≥ k0, (n (k+1) : ℝ) / n k ≤ R + δ)
    {k3 : ℕ} (hk3 : k0 ≤ k3)
    (habs : ∀ k ≥ k3, ∀ j t : ℕ, j ≤ k → (n (k+1) : ℝ) ≤ (R + δ) * n k →
      (t : ℝ) ≤ ((1 - α) * n (k+1) + (-Real.log ℓ / Real.log b)) / (α * G) + 1 →
      (4 / ℓ) ^ (j+1) * b ^ n k0 * ballConst K M b lam ℓ c * lowerConst K M b lam ℓ c ^ (t+1) ≤
        b ^ (2 * ε * n k))
    (ω : Address b n ℓ k0) {ρ : ℝ} (hρ : 0 < ρ) (hρ0 : ρ ≤ ℓ / b ^ n k3 / 2) :
    addrLaw b n ℓ k0 {ω' | |addrPoint b n w p0 ℓ k0 m0 ω' - addrPoint b n w p0 ℓ k0 m0 ω| ≤ ρ ∧
        |sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω') -
          sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω)| ≤ ρ} ≤
      ENNReal.ofReal (ρ ^ (sparseDim α R - 3 * ε)) := by
  classical
  obtain ⟨α0, α1⟩ := alpha_mem H.hb H.hs H.h1
  rw [← hα] at α0 α1
  have b0 := H.b0
  have ℓ0 := H.ℓ_pos
  have Lb : 0 < Real.log b := Real.log_pos H.hb
  -- find the level
  have ex : ∃ k, k3 ≤ k ∧ ℓ / b ^ n (k+1) ≤ ρ := by
    have T : Tendsto (fun k => ℓ / b ^ n (k+1)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop_atTop_of_one_lt H.hb).comp
        (H.mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).const_div_atTop ℓ
    obtain ⟨k, hk⟩ := ((T.eventually (ge_mem_nhds hρ)).and (eventually_ge_atTop k3)).exists
    exact ⟨k, hk.2, hk.1⟩
  set k := Nat.find ex
  obtain ⟨hk3k, hkr⟩ := Nat.find_spec ex
  have hrk : ρ < ℓ / b ^ n k := by
    by_cases h : k = k3
    · rw [h]; have := div_pos ℓ0 (H.B0 k3); linarith
    · have hk1 : k3 ≤ k - 1 := by omega
      have := Nat.find_min ex (show k - 1 < k by omega)
      push_neg at this
      have := this hk1
      rw [show k - 1 + 1 = k by omega] at this
      exact this
  set j := k - k0
  have hkj : k0 + j = k := by omega
  -- the number of extra levels
  set L0 := -Real.log ℓ / Real.log b
  set t := ⌈((1 - α) * n (k+1) + L0) / (α * G)⌉₊
  have G0 : (0:ℝ) < G := by exact_mod_cast hG0
  have ht : lam ^ n (k0 + j + t + 2) ≤ ρ := by
    rw [hkj]
    have hlam : lam = b ^ (-α) := by rw [hα]; exact lam_eq_rpow H.hb H.l0
    have sum := H.gap_sum (k1 := k0) hgap (k := k+1) (by omega) (t+1)
    rw [show k + 1 + (t+1) = k + t + 2 by ring] at sum
    have sumR : (n (k+1) : ℝ) + (t+1) * G ≤ n (k + t + 2) := by exact_mod_cast sum
    have tceil : ((1 - α) * n (k+1) + L0) / (α * G) ≤ t := Nat.le_ceil _
    have key : (n (k+1) : ℝ) + L0 ≤ α * n (k + t + 2) := by
      rw [div_le_iff₀ (by positivity)] at tceil
      have : α * ((n (k+1) : ℝ) + (t+1) * G) ≤ α * n (k + t + 2) := mul_le_mul_of_nonneg_left sumR α0.le
      nlinarith
    have hℓ : ℓ = b ^ (-L0) := by
      simp only [L0]; rw [neg_div, neg_neg, Real.rpow_def_of_pos b0]
      rw [show Real.log b * (Real.log ℓ / Real.log b) = Real.log ℓ by field_simp, Real.exp_log ℓ0]
    calc lam ^ n (k + t + 2) = b ^ (-(α * n (k + t + 2))) := by
          rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul b0.le]; ring_nf
      _ ≤ b ^ (-(n (k+1) + L0)) := Real.rpow_le_rpow_of_exponent_le H.hb.le (by linarith)
      _ = ℓ / b ^ n (k+1) := by
          rw [hℓ, neg_add, Real.rpow_add b0, ← Real.rpow_natCast b (n (k+1)), Real.rpow_neg b0.le]
          field_simp
      _ ≤ ρ := hkr
  have hr1 : ℓ / b ^ n (k0 + j + 1) ≤ ρ := by rw [hkj]; exact hkr
  have hr2 : ρ < ℓ / b ^ n (k0 + j) := by rw [hkj]; exact hrk
  have bb := H.ball_bound w m0 hk0 hbig j ω ρ hr1 hr2 t ht
  rw [← hα, hkj] at bb
  refine bb.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the real inequality
  have hρ1 : ρ ≤ 1 := by
    have : ℓ / b ^ n k ≤ ℓ := div_le_self ℓ0.le (one_le_pow₀ H.hb.le)
    linarith [H.ℓ_le]
  have kk0 : k0 ≤ k := by omega
  have hratk : (n (k+1) : ℝ) / n k ≤ R + δ := hrat k kk0
  have nk : (0:ℝ) < n k := by
    have := strictMono_le_self H.mono k
    exact_mod_cast (show 0 < n k by omega)
  have hratk' : (n (k+1) : ℝ) ≤ (R + δ) * n k := by rwa [div_le_iff₀ nk] at hratk
  have tbound : (t : ℝ) ≤ ((1 - α) * n (k+1) + L0) / (α * G) + 1 :=
    (Nat.ceil_lt_add_one (by
      have : 0 ≤ (1 - α) * n (k+1) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      have : 0 ≤ L0 := div_nonneg (by have := Real.log_nonpos ℓ0.le (by linarith [H.ℓ_le]); linarith) Lb.le
      positivity)).le
  have hC := habs k hk3k j t (by omega) hratk' tbound
  have dk : sparseDim α R - ε ≤ sparseDim α ((n (k+1) : ℝ) / n k) :=
    hdel.trans (sparseDim_antitone α0 α1 (div_nonneg (Nat.cast_nonneg _) nk.le) hratk)
  have p1 : ρ ^ sparseDim α ((n (k+1) : ℝ) / n k) ≤ ρ ^ (sparseDim α R - ε) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 dk
  have p2 : ρ ^ (sparseDim α R - ε) = ρ ^ (sparseDim α R - 3 * ε) * ρ ^ (2 * ε) := by
    rw [← Real.rpow_add hρ]; ring_nf
  have p3 : ρ ^ (2 * ε) ≤ b ^ (-(2 * ε * n k)) := by
    have : ρ ≤ b ^ (-(n k : ℝ)) := by
      rw [Real.rpow_neg b0.le, Real.rpow_natCast, ← one_div]
      exact hrk.le.trans (div_le_div_of_nonneg_right (by linarith [H.ℓ_le]) (H.B0 k).le)
    calc ρ ^ (2 * ε) ≤ (b ^ (-(n k : ℝ))) ^ (2 * ε) := Real.rpow_le_rpow hρ.le this (by positivity)
      _ = b ^ (-(2 * ε * n k)) := by rw [← Real.rpow_mul b0.le]; ring_nf
  have Cpos : 0 ≤ (4 / ℓ) ^ (j+1) * b ^ n k0 * ballConst K M b lam ℓ c * lowerConst K M b lam ℓ c ^ (t+1) := by
    have : 0 ≤ ballConst K M b lam ℓ c := le_trans (by positivity) (le_max_left (2 + 2/ℓ) _)
    have : 0 ≤ lowerConst K M b lam ℓ c := le_trans zero_le_one H.lowerConst_ge_one
    have := H.B0 k0
    positivity
  calc (4 / ℓ) ^ (j+1) * b ^ n k0 * ballConst K M b lam ℓ c * lowerConst K M b lam ℓ c ^ (t+1) *
        ρ ^ sparseDim α ((n (k+1) : ℝ) / n k)
      ≤ b ^ (2 * ε * n k) * (ρ ^ (sparseDim α R - 3 * ε) * b ^ (-(2 * ε * n k))) := by
        rw [p2] at p1
        apply mul_le_mul hC (p1.trans (mul_le_mul_of_nonneg_left p3 (by positivity))) (by positivity)
          (by positivity)
    _ = ρ ^ (sparseDim α R - 3 * ε) := by
        rw [mul_comm (ρ ^ _) _, ← mul_assoc, ← Real.rpow_add b0]; simp

end SparseLowerHyp

end Takagi
