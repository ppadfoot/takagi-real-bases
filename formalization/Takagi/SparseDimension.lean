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

/-- **Lower bound for the sparse graph.** -/
theorem sparse_dimH_ge {R : ℝ} (hR : 1 ≤ R)
    (ratio : ∀ δ > 0, ∀ᶠ k in atTop, (n (k+1) : ℝ) / n k ≤ R + δ) {x0 L : ℝ} (hL : 0 < L) :
    ENNReal.ofReal (sparseDim (-(Real.log lam / Real.log b)) R) ≤
      dimH ((fun x : ℝ => (⟨x, sparseSeries q b lam n w x⟩ : ℂ)) '' Icc x0 (x0 + L)) := by
  classical
  set α := -(Real.log lam / Real.log b) with hα
  obtain ⟨α0, α1⟩ := alpha_mem H.hb H.hs H.h1
  rw [← hα] at α0 α1
  set d := sparseDim α R
  set Γ := (fun x : ℝ => (⟨x, sparseSeries q b lam n w x⟩ : ℂ)) '' Icc x0 (x0 + L)
  have b0 := H.b0
  have ℓ0 := H.ℓ_pos
  have Lb : 0 < Real.log b := Real.log_pos H.hb
  have main : ∀ ε : ℝ, 0 < ε → 0 < d - 3 * ε → ENNReal.ofReal (d - 3 * ε) ≤ dimH Γ := by
    intro ε hε hd
    -- the margin in the ratio
    obtain ⟨δ, hδ, hdel⟩ : ∃ δ > 0, d - ε ≤ sparseDim α (R + δ) := by
      have T := (sparseDim_continuous α0.le α1 (by linarith : (0:ℝ) ≤ R)).tendsto
      have ev := T.eventually (lt_mem_nhds (show d - ε < sparseDim α R by linarith))
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 ev
      refine ⟨η / 2, by positivity, (hball ?_).le⟩
      rw [Real.dist_eq, show R + η / 2 - R = η / 2 by ring, abs_of_pos (by positivity)]; linarith
    set A := lowerConst K M b lam ℓ c
    have A1 : 1 ≤ A := H.lowerConst_ge_one
    set Cb := ballConst K M b lam ℓ c
    have Cb0 : 0 < Cb := lt_of_lt_of_le (by positivity) (le_max_left (2 + 2/ℓ) _)
    set G : ℕ := ⌈2 * (1 - α) * (R + δ) * Real.log A / (α * ε * Real.log b)⌉₊ + 1
    have G0 : 0 < G := Nat.succ_pos _
    have hG : 2 * (1 - α) * (R + δ) * Real.log A / (α * ε * Real.log b) ≤ G := by
      have := Nat.le_ceil (2 * (1 - α) * (R + δ) * Real.log A / (α * ε * Real.log b))
      simp only [G]; push_cast; linarith
    -- the starting level
    have T4 : Tendsto (fun k => (1 + ℓ) / b ^ n k) atTop (𝓝 0) :=
      ((tendsto_pow_atTop_atTop_of_one_lt H.hb).comp H.mono.tendsto_atTop).const_div_atTop _
    have ev := (H.eventually_bigGap.and ((H.gaps.eventually_ge_atTop G).and
      ((ratio δ hδ).and (T4.eventually (ge_mem_nhds hL)))))
    obtain ⟨k1, hk1⟩ := eventually_atTop.1 ev
    set k0 := k1 + 1
    have hk0 : 1 ≤ k0 := by omega
    have hbig : ∀ k, k0 ≤ k + 1 → BigGap K b lam n ℓ c k := fun k hk => (hk1 k (by omega)).1
    have hgap : ∀ k ≥ k0, G ≤ n (k+1) - n k := fun k hk => (hk1 k (by omega)).2.1
    have hrat : ∀ k ≥ k0, (n (k+1) : ℝ) / n k ≤ R + δ := fun k hk => (hk1 k (by omega)).2.2.1
    have hfit : (1 + ℓ) / b ^ n k0 ≤ L := (hk1 k0 (by omega)).2.2.2
    set m0 : ℤ := ⌈b ^ n k0 * x0 - p0 + w k0⌉
    -- the final level
    obtain ⟨k2, hk2⟩ := eventually_atTop.1
      (H.const_absorb α0 α1 A1 Cb0 hε hδ hR G G0 hG k0)
    set k3 := max k2 k0
    have hk3 : k0 ≤ k3 := le_max_right _ _
    have habs : ∀ k ≥ k3, ∀ j t : ℕ, j ≤ k → (n (k+1) : ℝ) ≤ (R + δ) * n k →
        (t : ℝ) ≤ ((1 - α) * n (k+1) + (-Real.log ℓ / Real.log b)) / (α * G) + 1 →
        (4 / ℓ) ^ (j+1) * b ^ n k0 * Cb * A ^ (t+1) ≤ b ^ (2 * ε * n k) :=
      fun k hk => hk2 k (le_trans (le_max_left _ _) hk)
    set r0 := ℓ / b ^ n k3 / 2
    have r0pos : 0 < r0 := by have := H.B0 k3; positivity
    -- the measure on the graph
    have hbig' : ∀ j, BigGap K b lam n ℓ c (k0 + j) := fun j => hbig _ (by omega)
    set X := addrPoint b n w p0 ℓ k0 m0
    have Xc : Continuous X := H.continuous_addrPoint w m0 hbig'
    have Qc : Continuous (sparseSeries q b lam n w) :=
      continuous_sparseSeries H.lip H.bdd H.l0.le H.h1 H.mono w
    let Gm : Address b n ℓ k0 → ℂ := fun ω => ⟨X ω, sparseSeries q b lam n w (X ω)⟩
    have Gc : Continuous Gm := by
      have : Gm = fun ω => ((X ω : ℝ) : ℂ) + ((sparseSeries q b lam n w (X ω) : ℝ) : ℂ) * Complex.I := by
        funext ω; apply Complex.ext <;> simp [Gm]
      rw [this]
      exact (Complex.continuous_ofReal.comp Xc).add
        ((Complex.continuous_ofReal.comp (Qc.comp Xc)).mul continuous_const)
    set ν := (addrLaw b n ℓ k0).map Gm
    have inJ : range Gm ⊆ Γ := by
      rintro _ ⟨ω, rfl⟩
      refine ⟨X ω, ?_, rfl⟩
      have mem := H.addrPoint_mem w m0 hbig' ω 0
      simp only [addrLeft, addrIdx, add_zero] at mem
      have ce := Int.le_ceil (b ^ n k0 * x0 - p0 + w k0)
      have ce2 := Int.ceil_lt_add_one (b ^ n k0 * x0 - p0 + w k0)
      have B := H.B0 k0
      have lo : x0 ≤ goodLeft b n w p0 k0 m0 := by
        simp only [goodLeft, m0]; rw [le_div_iff₀ B]; linarith
      have hi : goodLeft b n w p0 k0 m0 + ℓ / b ^ n k0 ≤ x0 + L := by
        have : goodLeft b n w p0 k0 m0 < x0 + 1 / b ^ n k0 := by
          simp only [goodLeft, m0]; rw [div_lt_iff₀ B, add_mul, div_mul_cancel₀ _ B.ne']; linarith
        have : (1 + ℓ) / b ^ n k0 = 1 / b ^ n k0 + ℓ / b ^ n k0 := by rw [add_div]
        linarith
      exact ⟨lo.trans mem.1, mem.2.trans hi⟩
    have closedE : IsClosed (range Gm) := (isCompact_range Gc).isClosed
    have νE : ν (range Gm) ≠ 0 := by
      rw [Measure.map_apply Gc.measurable closedE.measurableSet, preimage_range]
      simp
    set s : ℝ≥0 := ⟨d - 3 * ε, hd.le⟩
    -- the mass bound for closed balls
    have ballb : ∀ ω (ρ : ℝ), 0 < ρ → ρ ≤ r0 → ν (Metric.closedBall (Gm ω) ρ) ≤ ENNReal.ofReal (ρ ^ (d - 3 * ε)) := by
      intro ω ρ hρ hρ0
      rw [Measure.map_apply Gc.measurable Metric.isClosed_closedBall.measurableSet]
      refine (measure_mono ?_).trans (H.mass_bound w hα hε hδ hR hdel m0 hk0 hbig G0 hgap hrat hk3 habs ω hρ hρ0)
      intro ω' hω'
      simp only [mem_preimage, Metric.mem_closedBall, Complex.dist_eq] at hω'
      constructor
      · have := Complex.abs_re_le_norm (Gm ω' - Gm ω); simp [Gm] at this; linarith
      · have := Complex.abs_im_le_norm (Gm ω' - Gm ω); simp [Gm] at this; linarith
    have hmass : ∀ z ∈ range Gm, ∀ r : ℝ≥0∞, r ≤ ENNReal.ofReal r0 →
        ν (EMetric.closedBall z r) ≤ r ^ (s : ℝ) := by
      rintro _ ⟨ω, rfl⟩ r hr
      have rfin : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr
      have sp : (0:ℝ) < s := hd
      rcases eq_or_ne r 0 with h0 | h0
      · -- a point has no mass
        subst h0
        rw [ENNReal.zero_rpow_of_pos sp]
        have T : Tendsto (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 3 * ε))) (𝓝[>] 0) (𝓝 0) := by
          have : Tendsto (fun ρ : ℝ => ρ ^ (d - 3 * ε)) (𝓝[>] 0) (𝓝 0) := by
            have := Real.continuousAt_rpow_const 0 (d - 3 * ε) (Or.inr hd.le)
            simpa [Real.zero_rpow hd.ne'] using this.tendsto.mono_left nhdsWithin_le_nhds
          simpa using ENNReal.tendsto_ofReal this
        have E : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ν (EMetric.closedBall (Gm ω) 0) ≤ ENNReal.ofReal (ρ ^ (d - 3 * ε)) := by
          filter_upwards [Ioc_mem_nhdsGT r0pos] with ρ hρ
          refine le_trans (measure_mono ?_) (ballb ω ρ hρ.1 hρ.2)
          intro z hz
          rw [EMetric.mem_closedBall, nonpos_iff_eq_zero, edist_eq_zero] at hz
          rw [hz]; exact Metric.mem_closedBall_self hρ.1.le
        exact ge_of_tendsto T E
      · have hρ : 0 < r.toReal := ENNReal.toReal_pos h0 rfin
        have hρ0 : r.toReal ≤ r0 := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
          rwa [ENNReal.toReal_ofReal r0pos.le] at this
        rw [← ENNReal.ofReal_toReal rfin, Metric.emetric_closedBall hρ.le]
        refine (ballb ω _ hρ hρ0).trans_eq ?_
        rw [show ((s : ℝ≥0) : ℝ) = d - 3 * ε from rfl, ENNReal.ofReal_rpow_of_nonneg hρ.le hd.le]
    have := le_dimH_from_uniform_mass ν νE s (ENNReal.ofReal_pos.2 r0pos) hmass
    calc ENNReal.ofReal (d - 3 * ε) = (s : ℝ≥0∞) := by rw [ENNReal.ofReal_eq_coe_nnreal hd.le]
      _ ≤ dimH (range Gm) := this
      _ ≤ dimH Γ := dimH_mono inJ
  -- conclusion
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  by_cases hdη : d - (η : ℝ) ≤ 0
  · calc ENNReal.ofReal d ≤ ENNReal.ofReal (η : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = η := ENNReal.ofReal_coe_nnreal
      _ ≤ dimH Γ + η := le_add_self
  push_neg at hdη
  have m := main ((η : ℝ) / 3) (by positivity) (by linarith)
  rw [show d - 3 * ((η : ℝ) / 3) = d - η by ring] at m
  calc ENNReal.ofReal d = ENNReal.ofReal ((d - η) + η) := by ring_nf
    _ ≤ ENNReal.ofReal (d - η) + ENNReal.ofReal (η : ℝ) := ENNReal.ofReal_add_le
    _ ≤ dimH Γ + η := by rw [ENNReal.ofReal_coe_nnreal]; gcongr

omit H in
/-- An order-connected set with nonempty interior contains a nondegenerate closed interval. -/
theorem _root_.Set.OrdConnected.exists_Icc_subset {J : Set ℝ} (hJ : J.OrdConnected) (hi : (interior J).Nonempty) :
    ∃ x0 L, 0 < L ∧ Icc x0 (x0 + L) ⊆ J := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  refine ⟨x - ε / 2, ε, hε, fun y hy => interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

omit H in
theorem one_le_dimH_graph (f : ℝ → ℝ) {J : Set ℝ} (hi : (interior J).Nonempty) :
    1 ≤ dimH ((fun x : ℝ => (⟨x, f x⟩ : ℂ)) '' J) := by
  have hp : Complex.reCLM '' ((fun x : ℝ => (⟨x, f x⟩ : ℂ)) '' J) = J := by
    rw [image_image]; exact image_id J
  have h := Complex.reCLM.lipschitz.dimH_image_le ((fun x : ℝ => (⟨x, f x⟩ : ℂ)) '' J)
  rwa [hp, Real.dimH_of_nonempty_interior hi, Module.finrank_self, Nat.cast_one] at h

/-- **Dimension of sparse graphs** when `n_{k+1}/n_k → R`. -/
theorem sparse_dimH_eq {R : ℝ} (hR : 1 ≤ R) (ratio : Tendsto (fun k => (n (k+1) : ℝ) / n k) atTop (𝓝 R))
    {J : Set ℝ} (hJ : J.OrdConnected) (hi : (interior J).Nonempty) :
    dimH ((fun x : ℝ => (⟨x, sparseSeries q b lam n w x⟩ : ℂ)) '' J) =
      ENNReal.ofReal (sparseDim (-(Real.log lam / Real.log b)) R) := by
  apply le_antisymm (sparse_dimH_le_of_ratio H.lip H.bdd H.hb H.hs H.h1 H.mono w hR ratio J)
  obtain ⟨x0, L, hL, hsub⟩ := hJ.exists_Icc_subset hi
  refine (H.sparse_dimH_ge w hR (fun δ hδ => ?_) hL).trans (dimH_mono (image_mono hsub))
  exact ratio.eventually (ge_mem_nhds (by linarith))

/-- **Dimension one** when `n_{k+1}/n_k → ∞`. -/
theorem sparse_dimH_eq_one (ratio : Tendsto (fun k => (n (k+1) : ℝ) / n k) atTop atTop)
    {J : Set ℝ} (hi : (interior J).Nonempty) :
    dimH ((fun x : ℝ => (⟨x, sparseSeries q b lam n w x⟩ : ℂ)) '' J) = 1 :=
  le_antisymm (sparse_dimH_le_one H.lip H.bdd H.hb H.hs H.h1 H.mono w ratio J)
    (one_le_dimH_graph _ hi)

end SparseLowerHyp

end Takagi
