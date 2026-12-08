import Takagi.SparseCantor

/-! # The lower bound for sparse graphs: vertical distribution

Inside a good interval of level `k` the partial sum through level `k` is
increasing with slope at least `(c/2)(bλ)^{n_k}`; inside each kept child the
next term is affine. Counting the children whose vertical range meets a window
gives, after descending until the window is larger than the next amplitude,
the estimate `μ{|Q - y| ≤ r} ≤ μ(C) A^{t+1} r / λ^{n_k}` on a cylinder `C` of
level `k` (Barański-type telescoping over consecutive levels). -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace SparseLowerHyp
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {p0 ℓ c : ℝ}
  (H : SparseLowerHyp q K M b lam n p0 ℓ c) (w : ℕ → ℝ)
include H

/-- Steepness of the partial sum through level `k` on a level-`k` good interval. -/
theorem head_steep {k : ℕ} (hk1 : 1 ≤ k) (hk : BigGap K b lam n ℓ c (k - 1)) {m : ℤ} {x x' : ℝ}
    (hx : x ∈ Icc (goodLeft b n w p0 k m) (goodLeft b n w p0 k m + ℓ / b ^ n k))
    (hx' : x' ∈ Icc (goodLeft b n w p0 k m) (goodLeft b n w p0 k m + ℓ / b ^ n k)) (hxx : x ≤ x') :
    c / 2 * (b * lam) ^ n k * (x' - x) ≤
      sparseHead q b lam n w (k+1) x' - sparseHead q b lam n w (k+1) x := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hk
  have t1 := H.term_on_good w hx
  have t2 := H.term_on_good w hx'
  have hd : sparseHead q b lam n w (k' + 1 + 1) x' - sparseHead q b lam n w (k' + 1 + 1) x =
      (sparseHead q b lam n w (k' + 1) x' - sparseHead q b lam n w (k' + 1) x) +
        c * (b * lam) ^ n (k' + 1) * (x' - x) := by
    simp only [sparseHead, Finset.sum_range_succ _ (k' + 1)]
    rw [t1, t2, mul_pow]; ring
  rw [hd]
  have big : K * (b * lam) ^ (n k' + 1) / (b * lam - 1) ≤ c / 2 * (b * lam) ^ n (k' + 1) := by
    have g := hk.2.1
    have ρ1 := H.ρ1
    have : K * (b * lam) ^ (n k' + 1) / (b * lam - 1) =
        2 * K * (b * lam) / (c * (b * lam - 1)) * (c / 2 * (b * lam) ^ n k') := by
      have : c ≠ 0 := H.c_pos.ne'
      have : b * lam - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [this, H.rpow_gap k']
    have : 0 ≤ c / 2 * (b * lam) ^ n k' := by have := H.c_pos; positivity
    nlinarith
  have d0 : 0 ≤ x' - x := by linarith
  have : (sparseHead q b lam n w (k' + 1) x' - sparseHead q b lam n w (k' + 1) x) ≥
      -(K * (b * lam) ^ (n k' + 1) / (b * lam - 1) * (x' - x)) := by
    have := neg_abs_le (sparseHead q b lam n w (k' + 1) x' - sparseHead q b lam n w (k' + 1) x)
    have h2 := sparse_head_lip H.lip H.b0 H.l0 H.ρ1 H.mono (w := w) k' x' x
    rw [abs_of_nonneg d0] at h2
    linarith
  nlinarith

/-- The series near a level-`k` good interval: head, affine term, tail. -/
theorem series_decomp (k : ℕ) (x : ℝ) :
    sparseSeries q b lam n w x = sparseHead q b lam n w k x + lam ^ n k * q (w k + b ^ n k * x) +
      sparseTail q b lam n w (k+1) x := by
  rw [sparse_split H.bdd H.l0.le H.h1 H.mono (k+1) x]
  simp only [sparseHead, Finset.sum_range_succ]

end SparseLowerHyp

/-- The constant of the vertical estimate. -/
def lowerConst (K : ℝ≥0) (M b lam ℓ c : ℝ) : ℝ :=
  8 * (2 + c * ℓ + 2 * M / (1 - lam) + 2 * K * (b * lam) * ℓ / (b * lam - 1)) / (c * ℓ) + 4 / ℓ

/-- The arithmetic of one step of the vertical estimate. -/
theorem step_ineq {K : ℝ≥0} {M lam ℓ c ρ : ℝ} (hM : 0 ≤ M) (hl : lam < 1) (hℓ : 0 < ℓ) (hc : 0 < c)
    (hρ : 1 < ρ) {Bk Bk1 lk lk1 lk2 ρk N r : ℝ} (hBk : 0 < Bk) (hBk1 : 0 < Bk1) (hlk : 0 < lk)
    (hlk1 : 0 < lk1) (hlk2 : 0 ≤ lk2) (hr : 0 < r) (hρk : ρk = Bk * lk) (hN : ℓ * Bk1 / (4 * Bk) ≤ N)
    (h21 : lk2 ≤ lk1) (hρB : ρk / Bk1 ≤ lk1) (hBB : Bk / Bk1 ≤ lk1 / lk) :
    ((2 * r + c * ℓ * lk1 + 2 * (M * lk2 / (1 - lam)) + 2 * (K * (ρ * ρk) / (ρ - 1) * (ℓ / Bk1))) /
        (c / 2 * ρk / Bk1) + 1) / N ≤
      (8 * (2 + c * ℓ + 2 * M / (1 - lam) + 2 * K * ρ * ℓ / (ρ - 1)) / (c * ℓ) + 4 / ℓ) * max r lk1 / lk := by
  set u := max r lk1
  have hu : 0 < u := lt_max_of_lt_left hr
  have ru : r ≤ u := le_max_left _ _
  have lu : lk1 ≤ u := le_max_right _ _
  have l1 : 0 < 1 - lam := by linarith
  have ρ0 : 0 < ρ - 1 := by linarith
  have ρk0 : 0 < ρk := by rw [hρk]; positivity
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  set CW := 2 + c * ℓ + 2 * M / (1 - lam) + 2 * K * ρ * ℓ / (ρ - 1) with hCW
  -- the window is at most `C_W u`
  have hW : 2 * r + c * ℓ * lk1 + 2 * (M * lk2 / (1 - lam)) + 2 * (K * (ρ * ρk) / (ρ - 1) * (ℓ / Bk1)) ≤ CW * u := by
    have e1 : M * lk2 / (1 - lam) ≤ M / (1 - lam) * u := by
      rw [show M / (1 - lam) * u = M * u / (1 - lam) by ring]
      apply div_le_div_of_nonneg_right _ l1.le
      exact mul_le_mul_of_nonneg_left (h21.trans lu) hM
    have e2 : K * (ρ * ρk) / (ρ - 1) * (ℓ / Bk1) ≤ K * ρ * ℓ / (ρ - 1) * u := by
      have : K * (ρ * ρk) / (ρ - 1) * (ℓ / Bk1) = K * ρ * ℓ / (ρ - 1) * (ρk / Bk1) := by
        field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hρB.trans lu) (by positivity)
    have e3 : c * ℓ * lk1 ≤ c * ℓ * u := mul_le_mul_of_nonneg_left lu (by positivity)
    rw [hCW]
    have : (2 + c * ℓ + 2 * M / (1 - lam) + 2 * K * ρ * ℓ / (ρ - 1)) * u =
        2 * u + c * ℓ * u + 2 * (M / (1 - lam) * u) + 2 * (K * ρ * ℓ / (ρ - 1) * u) := by ring
    rw [this]
    linarith
  have Wnn : 0 ≤ 2 * r + c * ℓ * lk1 + 2 * (M * lk2 / (1 - lam)) + 2 * (K * (ρ * ρk) / (ρ - 1) * (ℓ / Bk1)) := by
    positivity
  set W := 2 * r + c * ℓ * lk1 + 2 * (M * lk2 / (1 - lam)) + 2 * (K * (ρ * ρk) / (ρ - 1) * (ℓ / Bk1))
  have invN : 1 / N ≤ 4 * Bk / (ℓ * Bk1) := by
    rw [div_le_div_iff₀ N0 (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hN
    linarith
  have part1 : W / (c / 2 * ρk / Bk1) / N ≤ 8 * CW / (c * ℓ) * u / lk := by
    have : W / (c / 2 * ρk / Bk1) / N = W * (2 * Bk1 / (c * ρk)) * (1 / N) := by
      field_simp
    rw [this]
    calc W * (2 * Bk1 / (c * ρk)) * (1 / N) ≤ (CW * u) * (2 * Bk1 / (c * ρk)) * (4 * Bk / (ℓ * Bk1)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hW (by positivity)) invN (by positivity) (by positivity)
      _ = 8 * CW / (c * ℓ) * u / lk := by
          rw [hρk]; field_simp; ring
  have part2 : 1 / N ≤ 4 / ℓ * u / lk := by
    refine invN.trans ?_
    have : 4 * Bk / (ℓ * Bk1) = 4 / ℓ * (Bk / Bk1) := by field_simp
    rw [this]
    calc 4 / ℓ * (Bk / Bk1) ≤ 4 / ℓ * (lk1 / lk) := mul_le_mul_of_nonneg_left hBB (by positivity)
      _ ≤ 4 / ℓ * (u / lk) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lu hlk.le) (by positivity)
      _ = 4 / ℓ * u / lk := by ring
  have split : (W / (c / 2 * ρk / Bk1) + 1) / N = W / (c / 2 * ρk / Bk1) / N + 1 / N := by
    rw [add_div]
  rw [split]
  have : (8 * CW / (c * ℓ) + 4 / ℓ) * u / lk = 8 * CW / (c * ℓ) * u / lk + 4 / ℓ * u / lk := by ring
  rw [this]
  exact add_le_add part1 part2

namespace SparseLowerHyp
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {p0 ℓ c : ℝ}
  (H : SparseLowerHyp q K M b lam n p0 ℓ c) (w : ℕ → ℝ) {k0 : ℕ} (m0 : ℤ) (hk0 : 1 ≤ k0)
  (hbig : ∀ k, k0 ≤ k + 1 → BigGap K b lam n ℓ c k)
include H hk0 hbig

omit H hk0 hbig in
theorem point_in_child (ω' : Address b n ℓ k0) (j : ℕ) :
    addrLeft b n w p0 ℓ k0 m0 ω' (j+1) = goodLeft b n w p0 (k0 + j + 1)
      (firstChild b n w p0 (k0 + j) (addrLeft b n w p0 ℓ k0 m0 ω' j) + ((ω' j : ℕ) : ℤ)) := by
  simp only [addrLeft, addrIdx]; rfl

/-- **One step of the vertical estimate.** -/
theorem one_step (j : ℕ) (ω : Address b n ℓ k0) (y r : ℝ) (hr : 0 < r) (φ : ℝ) (hφ : 0 ≤ φ)
    (child : ∀ i : Fin (nChild b n ℓ (k0 + j)),
      addrLaw b n ℓ k0 {ω'' | ω'' ∈ PiNat.cylinder (Function.update ω j i) (j+1) ∧
        |sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω'') - y| ≤ r} ≤
          ENNReal.ofReal (cylMass b n ℓ k0 (j+1) * φ)) :
    addrLaw b n ℓ k0 {ω' | ω' ∈ PiNat.cylinder ω j ∧
        |sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω') - y| ≤ r} ≤
      ENNReal.ofReal (cylMass b n ℓ k0 j *
        (lowerConst K M b lam ℓ c * max r (lam ^ n (k0 + j + 1)) / lam ^ n (k0 + j)) * φ) := by
  classical
  have hbig' : ∀ j', BigGap K b lam n ℓ c (k0 + j') := fun j' => hbig _ (by omega)
  set k := k0 + j with hkdef
  set L := addrLeft b n w p0 ℓ k0 m0 ω j with hL
  set first := firstChild b n w p0 k L
  set l : ℕ → ℝ := fun i => goodLeft b n w p0 (k+1) (first + i)
  set v : ℕ → ℝ := fun i => sparseHead q b lam n w (k+1) (l i)
  set N := nChild b n ℓ k
  set E := M * lam ^ n (k+2) / (1 - lam)
  set Lip := K * (b * lam) ^ (n k + 1) / (b * lam - 1)
  set Δ := Lip * (ℓ / b ^ n (k+1))
  set a := y - lam ^ n (k+1) * (q p0 + c * ℓ) - r - E - Δ
  set W := 2 * r + c * ℓ * lam ^ n (k+1) + 2 * E + 2 * Δ
  set X := addrPoint b n w p0 ℓ k0 m0
  have B1 := H.B0 (k+1)
  have l0 := H.l0
  have Lip0 : 0 ≤ Lip := div_nonneg (mul_nonneg K.2 (pow_pos (zero_lt_one.trans H.ρ1) _).le) (by linarith [H.ρ1])
  have E0 : 0 ≤ E := div_nonneg (mul_nonneg H.M0 (pow_pos l0 _).le) (by linarith [H.h1])
  have Δ0 : 0 ≤ Δ := mul_nonneg Lip0 (H.len_pos (k+1)).le
  have W0 : 0 ≤ W := by have := H.c_pos; have := H.ℓ_pos; positivity
  -- children lie in the parent interval
  have inParent : ∀ i < N, l i ∈ Icc L (L + ℓ / b ^ n k) := by
    intro i hi
    have := H.child_fit w (hbig' j) L i hi
    exact ⟨this.1, by linarith [this.2, H.len_pos (k+1)]⟩
  -- the qualifying children
  let qual := (Finset.range N).filter (fun i => v i ∈ Icc a (a + W))
  let childSet : ℕ → Set (Address b n ℓ k0) := fun i =>
    if h : i < N then {ω'' | ω'' ∈ PiNat.cylinder (Function.update ω j (⟨i, h⟩ : Fin N)) (j+1) ∧
      |sparseSeries q b lam n w (X ω'') - y| ≤ r} else ∅
  have cover : {ω' | ω' ∈ PiNat.cylinder ω j ∧ |sparseSeries q b lam n w (X ω') - y| ≤ r} ⊆
      ⋃ i ∈ qual, childSet i := by
    rintro ω' ⟨hcyl, hq⟩
    have hi : ((ω' j : Fin N) : ℕ) < N := (ω' j).isLt
    refine mem_iUnion₂.2 ⟨(ω' j : ℕ), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩
      have agree : ∀ i < j, ω' i = ω i := fun i hi => hcyl i hi
      have hLeft : addrLeft b n w p0 ℓ k0 m0 ω' j = L := addrLeft_eq_of_agree w m0 agree
      have hl : addrLeft b n w p0 ℓ k0 m0 ω' (j+1) = l (ω' j) := by
        rw [point_in_child w m0 ω' j, hLeft]
      have mem := H.addrPoint_mem w m0 hbig' ω' (j+1)
      rw [hl, show k0 + (j+1) = k + 1 by omega] at mem
      -- the affine term
      have taff := H.term_on_good w (k := k+1) (m := first + (ω' j : ℕ)) (x := X ω') mem
      have tlo : q p0 ≤ q (w (k+1) + b ^ n (k+1) * X ω') := by
        rw [taff]
        have : goodLeft b n w p0 (k+1) (first + (ω' j : ℕ)) ≤ X ω' := mem.1
        simp only [goodLeft] at this
        rw [div_le_iff₀ B1] at this
        have := H.c_pos
        nlinarith
      have thi : q (w (k+1) + b ^ n (k+1) * X ω') ≤ q p0 + c * ℓ := by
        rw [taff]
        have : X ω' ≤ goodLeft b n w p0 (k+1) (first + (ω' j : ℕ)) + ℓ / b ^ n (k+1) := mem.2
        simp only [goodLeft] at this
        rw [div_add_div_same, le_div_iff₀ B1] at this
        have := H.c_pos
        nlinarith
      have decomp := H.series_decomp w (k+1) (X ω')
      have tail := sparse_tail_abs H.bdd l0.le H.h1 H.mono (b := b) (w := w) (k+1+1) (X ω')
      have lip := sparse_head_lip H.lip H.b0 l0 H.ρ1 H.mono (w := w) k (l (ω' j)) (X ω')
      have dist : |l (ω' j) - X ω'| ≤ ℓ / b ^ n (k+1) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [mem.1])]; linarith [mem.2]
      have lipb : |v (ω' j) - sparseHead q b lam n w (k+1) (X ω')| ≤ Δ :=
        lip.trans (mul_le_mul_of_nonneg_left dist Lip0)
      obtain ⟨tl1, tl2⟩ := abs_le.1 tail
      obtain ⟨lb1, lb2⟩ := abs_le.1 lipb
      obtain ⟨q1, q2⟩ := abs_le.1 hq
      have lp := pow_pos l0 (n (k+1))
      have m1 : lam ^ n (k+1) * q p0 ≤ lam ^ n (k+1) * q (w (k+1) + b ^ n (k+1) * X ω') :=
        mul_le_mul_of_nonneg_left tlo lp.le
      have m2 : lam ^ n (k+1) * q (w (k+1) + b ^ n (k+1) * X ω') ≤ lam ^ n (k+1) * (q p0 + c * ℓ) :=
        mul_le_mul_of_nonneg_left thi lp.le
      simp only [Nat.add_assoc] at tl1 tl2
      constructor
      · simp only [a]; nlinarith
      · simp only [a, W]; nlinarith
    · simp only [childSet, dif_pos hi]
      refine ⟨fun i hi' => ?_, hq⟩
      by_cases h : i = j
      · subst h; simp
      · rw [Function.update_of_ne h]; exact hcyl i (by omega)
  -- measure of the union
  have meas : addrLaw b n ℓ k0 {ω' | ω' ∈ PiNat.cylinder ω j ∧ |sparseSeries q b lam n w (X ω') - y| ≤ r} ≤
      qual.card * ENNReal.ofReal (cylMass b n ℓ k0 (j+1) * φ) := by
    refine (measure_mono cover).trans ((measure_biUnion_finset_le qual childSet).trans ?_)
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i hi
    have hiN : i < N := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    simp only [childSet, dif_pos hiN]
    exact child ⟨i, hiN⟩
  -- counting the qualifying children
  set σ := c / 2 * (b * lam) ^ n k / b ^ n (k+1)
  have σ0 : 0 < σ := by have := H.c_pos; have := pow_pos (zero_lt_one.trans H.ρ1) (n k); positivity
  have spread : ∀ i i', i ≤ i' → i' < N → σ * (i' - i) ≤ v i' - v i := by
    intro i i' hii hi'
    have k1 : 1 ≤ k := by omega
    have bg : BigGap K b lam n ℓ c (k - 1) := hbig _ (by omega)
    have hx := inParent i (lt_of_le_of_lt hii hi')
    have hx' := inParent i' hi'
    have hlL : L = goodLeft b n w p0 k (addrIdx b n w p0 ℓ k0 m0 ω j) := rfl
    rw [hlL] at hx hx'
    have hl' : l i ≤ l i' := by
      simp only [l]; rw [goodLeft_add, goodLeft_add]
      have : (i:ℝ) ≤ i' := by exact_mod_cast hii
      have := div_le_div_of_nonneg_right this B1.le
      linarith
    have st := H.head_steep w k1 bg hx hx' hl'
    have dl : l i' - l i = ((i':ℝ) - i) / b ^ n (k+1) := by
      simp only [l]; rw [goodLeft_add, goodLeft_add]; ring
    rw [dl] at st
    have : σ * ((i':ℝ) - i) = c / 2 * (b * lam) ^ n k * (((i':ℝ) - i) / b ^ n (k+1)) := by
      simp only [σ]; ring
    rw [this]; exact st
  have cnt := card_window_le v σ0 spread a W W0
  -- assemble
  refine meas.trans ?_
  have bounds := H.nChild_bounds (hbig' j)
  have ineq := step_ineq (K := K) (M := M) (lam := lam) (ℓ := ℓ) (c := c) (ρ := b * lam) H.M0 H.h1 H.ℓ_pos
    H.c_pos H.ρ1 (Bk := b ^ n k) (Bk1 := b ^ n (k+1)) (lk := lam ^ n k) (lk1 := lam ^ n (k+1))
    (lk2 := lam ^ n (k+2)) (ρk := (b * lam) ^ n k) (N := N) (r := r) (H.B0 k) B1 (pow_pos l0 _)
    (pow_pos l0 _) (pow_pos l0 _).le hr (mul_pow b lam (n k)) bounds.1
    (pow_le_pow_of_le_one l0.le H.h1.le (H.mono.monotone (show k+1 ≤ k+2 by omega)))
    (by
      rw [div_le_iff₀ B1, ← mul_pow, mul_comm lam b]
      exact pow_le_pow_right₀ H.ρ1.le (H.mono.monotone (show k ≤ k+1 by omega)))
    (by
      rw [div_le_div_iff₀ B1 (pow_pos l0 _), ← mul_pow, ← mul_pow, mul_comm lam b]
      exact pow_le_pow_right₀ H.ρ1.le (H.mono.monotone (show k ≤ k+1 by omega)))
  have Ntm : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [cylMass_succ]
  have cm := cylMass_pos b n ℓ k0 j
  have key : (qual.card : ℝ) / N ≤ lowerConst K M b lam ℓ c * max r (lam ^ n (k0 + j + 1)) / lam ^ n (k0 + j) := by
    refine (div_le_div_of_nonneg_right cnt (Nat.cast_nonneg _)).trans ?_
    have eW : W / σ = (2 * r + c * ℓ * lam ^ n (k+1) + 2 * (M * lam ^ n (k+2) / (1 - lam)) +
        2 * (K * ((b * lam) * (b * lam) ^ n k) / (b * lam - 1) * (ℓ / b ^ n (k+1)))) /
          (c / 2 * (b * lam) ^ n k / b ^ n (k+1)) := by
      simp only [W, E, Δ, Lip, σ]; rw [pow_succ]; ring_nf
    rw [eW]
    unfold lowerConst
    convert ineq using 2
  calc (qual.card : ℝ) * (cylMass b n ℓ k0 j / N * φ) = cylMass b n ℓ k0 j * ((qual.card : ℝ) / N) * φ := by
        field_simp; ring
    _ ≤ cylMass b n ℓ k0 j * (lowerConst K M b lam ℓ c * max r (lam ^ n (k0 + j + 1)) / lam ^ n (k0 + j)) * φ := by
        gcongr

omit hk0 hbig in
theorem lowerConst_ge_one : 1 ≤ lowerConst K M b lam ℓ c := by
  unfold lowerConst
  have h1 : 0 ≤ 8 * (2 + c * ℓ + 2 * M / (1 - lam) + 2 * K * (b * lam) * ℓ / (b * lam - 1)) / (c * ℓ) := by
    have := H.c_pos; have := H.ℓ_pos; have := H.M0; have := H.ρ1
    have : 0 ≤ 2 * M / (1 - lam) := div_nonneg (by linarith) (by linarith [H.h1])
    have : 0 ≤ 2 * K * (b * lam) * ℓ / (b * lam - 1) := div_nonneg (by positivity) (by linarith)
    positivity
  have h2 : 8 ≤ 4 / ℓ := by
    rw [le_div_iff₀ H.ℓ_pos]; linarith [H.ℓ_le]
  linarith

omit H hk0 hbig in
/-- The trivial bound on a child cylinder. -/
theorem child_trivial (j : ℕ) (ω : Address b n ℓ k0) (y r : ℝ) (i : Fin (nChild b n ℓ (k0 + j))) :
    addrLaw b n ℓ k0 {ω'' | ω'' ∈ PiNat.cylinder (Function.update ω j i) (j+1) ∧
      |sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω'') - y| ≤ r} ≤
        ENNReal.ofReal (cylMass b n ℓ k0 (j+1) * 1) := by
  rw [mul_one, ← addrLaw_cylinder]
  exact measure_mono fun _ h => h.1

/-- **The vertical estimate.** -/
theorem vertical (t : ℕ) : ∀ (j : ℕ) (ω : Address b n ℓ k0) (y r : ℝ), 0 < r →
    lam ^ n (k0 + j + t + 1) ≤ r →
    addrLaw b n ℓ k0 {ω' | ω' ∈ PiNat.cylinder ω j ∧
        |sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω') - y| ≤ r} ≤
      ENNReal.ofReal (cylMass b n ℓ k0 j *
        (lowerConst K M b lam ℓ c ^ (t+1) * (r / lam ^ n (k0 + j)))) := by
  have A1 := H.lowerConst_ge_one
  have l0 := H.l0
  induction t with
  | zero =>
    intro j ω y r hr hl
    have := H.one_step w m0 hk0 hbig j ω y r hr 1 zero_le_one (child_trivial w m0 j ω y r)
    rw [max_eq_left (by simpa using hl)] at this
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring
  | succ t ih =>
    intro j ω y r hr hl
    by_cases hcase : lam ^ n (k0 + j + 1) ≤ r
    · have := H.one_step w m0 hk0 hbig j ω y r hr 1 zero_le_one (child_trivial w m0 j ω y r)
      rw [max_eq_left hcase] at this
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      have cm := cylMass_pos b n ℓ k0 j
      have : lowerConst K M b lam ℓ c ≤ lowerConst K M b lam ℓ c ^ (t + 1 + 1) :=
        le_self_pow₀ A1 (by omega)
      have rl : 0 ≤ r / lam ^ n (k0 + j) := div_nonneg hr.le (pow_pos l0 _).le
      calc cylMass b n ℓ k0 j * (lowerConst K M b lam ℓ c * r / lam ^ n (k0 + j)) * 1 =
            cylMass b n ℓ k0 j * (lowerConst K M b lam ℓ c * (r / lam ^ n (k0 + j))) := by ring
        _ ≤ _ := by gcongr
    · push_neg at hcase
      have child : ∀ i : Fin (nChild b n ℓ (k0 + j)),
          addrLaw b n ℓ k0 {ω'' | ω'' ∈ PiNat.cylinder (Function.update ω j i) (j+1) ∧
            |sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω'') - y| ≤ r} ≤
          ENNReal.ofReal (cylMass b n ℓ k0 (j+1) *
            (lowerConst K M b lam ℓ c ^ (t+1) * (r / lam ^ n (k0 + (j+1))))) := by
        intro i
        refine ih (j+1) _ y r hr ?_
        rw [show k0 + (j+1) + t + 1 = k0 + j + (t+1) + 1 by ring]; exact hl
      have := H.one_step w m0 hk0 hbig j ω y r hr _ (by positivity) child
      rw [max_eq_right hcase.le] at this
      refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [show k0 + (j+1) = k0 + j + 1 by ring]
      have : lam ^ n (k0 + j + 1) ≠ 0 := (pow_pos l0 _).ne'
      field_simp
      ring

/-- **Mass of a small square.** The children of the cylinder at depth `j` that can carry
mass near the centre are counted horizontally and vertically. -/
theorem ball_mass (j : ℕ) (ω : Address b n ℓ k0) (r : ℝ) (hr : 0 < r) (hr2 : r < ℓ / b ^ n (k0 + j))
    (φ : ℝ) (hφ : 0 ≤ φ)
    (child : ∀ i : Fin (nChild b n ℓ (k0 + j)),
      addrLaw b n ℓ k0 {ω'' | ω'' ∈ PiNat.cylinder (Function.update ω j i) (j+1) ∧
        |sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω'') -
          sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω)| ≤ r} ≤
          ENNReal.ofReal (cylMass b n ℓ k0 (j+1) * φ)) :
    addrLaw b n ℓ k0 {ω' | |addrPoint b n w p0 ℓ k0 m0 ω' - addrPoint b n w p0 ℓ k0 m0 ω| ≤ r ∧
        |sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω') -
          sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω)| ≤ r} ≤
      ENNReal.ofReal (cylMass b n ℓ k0 (j+1) *
        min (2 * r * b ^ n (k0 + j + 1) + 2)
          ((2 * r + c * ℓ * lam ^ n (k0 + j + 1) + 2 * (M * lam ^ n (k0 + j + 2) / (1 - lam)) +
            2 * (K * (b * lam) ^ (n (k0 + j) + 1) / (b * lam - 1) * (ℓ / b ^ n (k0 + j + 1)))) /
            (c / 2 * (b * lam) ^ n (k0 + j) / b ^ n (k0 + j + 1)) + 1) * φ) := by
  classical
  have hbig' : ∀ j', BigGap K b lam n ℓ c (k0 + j') := fun j' => hbig _ (by omega)
  set X := addrPoint b n w p0 ℓ k0 m0
  set y := sparseSeries q b lam n w (X ω)
  set k := k0 + j with hkdef
  set L := addrLeft b n w p0 ℓ k0 m0 ω j with hL
  set first := firstChild b n w p0 k L
  set l : ℕ → ℝ := fun i => goodLeft b n w p0 (k+1) (first + i)
  set v : ℕ → ℝ := fun i => sparseHead q b lam n w (k+1) (l i)
  set N := nChild b n ℓ k
  set E := M * lam ^ n (k+2) / (1 - lam)
  set Lip := K * (b * lam) ^ (n k + 1) / (b * lam - 1)
  set Δ := Lip * (ℓ / b ^ n (k+1))
  set a := y - lam ^ n (k+1) * (q p0 + c * ℓ) - r - E - Δ
  set W := 2 * r + c * ℓ * lam ^ n (k+1) + 2 * E + 2 * Δ
  set σ := c / 2 * (b * lam) ^ n k / b ^ n (k+1)
  have B1 := H.B0 (k+1)
  have l0 := H.l0
  have Lip0 : 0 ≤ Lip := div_nonneg (mul_nonneg K.2 (pow_pos (zero_lt_one.trans H.ρ1) _).le) (by linarith [H.ρ1])
  have E0 : 0 ≤ E := div_nonneg (mul_nonneg H.M0 (pow_pos l0 _).le) (by linarith [H.h1])
  have Δ0 : 0 ≤ Δ := mul_nonneg Lip0 (H.len_pos (k+1)).le
  have W0 : 0 ≤ W := by have := H.c_pos; have := H.ℓ_pos; positivity
  have σ0 : 0 < σ := by have := H.c_pos; have := pow_pos (zero_lt_one.trans H.ρ1) (n k); positivity
  have inParent : ∀ i < N, l i ∈ Icc L (L + ℓ / b ^ n k) := by
    intro i hi
    have := H.child_fit w (hbig' j) L i hi
    exact ⟨this.1, by linarith [this.2, H.len_pos (k+1)]⟩
  let hw := X ω - r - ℓ / b ^ n (k+1)
  let qual := (Finset.range N).filter (fun i => v i ∈ Icc a (a + W) ∧ l i ∈ Icc hw (hw + (2 * r + ℓ / b ^ n (k+1))))
  let childSet : ℕ → Set (Address b n ℓ k0) := fun i =>
    if h : i < N then {ω'' | ω'' ∈ PiNat.cylinder (Function.update ω j (⟨i, h⟩ : Fin N)) (j+1) ∧
      |sparseSeries q b lam n w (X ω'') - y| ≤ r} else ∅
  have cover : {ω' | |X ω' - X ω| ≤ r ∧ |sparseSeries q b lam n w (X ω') - y| ≤ r} ⊆
      ⋃ i ∈ qual, childSet i := by
    rintro ω' ⟨hx, hq⟩
    have sep : (1 - ℓ) / b ^ n (k0 + j) ≥ ℓ / b ^ n (k0 + j) :=
      div_le_div_of_nonneg_right (by linarith [H.ℓ_le]) (H.B0 _).le
    have agree : ∀ i < j, ω' i = ω i :=
      H.agree_of_close w m0 hbig' (lt_of_le_of_lt hx (hr2.trans_le sep))
    have hi : ((ω' j : Fin N) : ℕ) < N := (ω' j).isLt
    have hLeft : addrLeft b n w p0 ℓ k0 m0 ω' j = L := addrLeft_eq_of_agree w m0 agree
    have hl : addrLeft b n w p0 ℓ k0 m0 ω' (j+1) = l (ω' j) := by
      rw [point_in_child w m0 ω' j, hLeft]
    have mem := H.addrPoint_mem w m0 hbig' ω' (j+1)
    rw [hl, show k0 + (j+1) = k + 1 by omega] at mem
    refine mem_iUnion₂.2 ⟨(ω' j : ℕ), Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_, ?_⟩, ?_⟩
    · have taff := H.term_on_good w (k := k+1) (m := first + (ω' j : ℕ)) (x := X ω') mem
      have tlo : q p0 ≤ q (w (k+1) + b ^ n (k+1) * X ω') := by
        rw [taff]
        have : goodLeft b n w p0 (k+1) (first + (ω' j : ℕ)) ≤ X ω' := mem.1
        simp only [goodLeft] at this
        rw [div_le_iff₀ B1] at this
        have := H.c_pos
        nlinarith
      have thi : q (w (k+1) + b ^ n (k+1) * X ω') ≤ q p0 + c * ℓ := by
        rw [taff]
        have : X ω' ≤ goodLeft b n w p0 (k+1) (first + (ω' j : ℕ)) + ℓ / b ^ n (k+1) := mem.2
        simp only [goodLeft] at this
        rw [div_add_div_same, le_div_iff₀ B1] at this
        have := H.c_pos
        nlinarith
      have decomp : sparseSeries q b lam n w (X ω') = sparseHead q b lam n w (k+1) (X ω') +
          lam ^ n (k+1) * q (w (k+1) + b ^ n (k+1) * X ω') + sparseTail q b lam n w (k+2) (X ω') :=
        H.series_decomp w (k+1) (X ω')
      have tail : |sparseTail q b lam n w (k+2) (X ω')| ≤ E :=
        sparse_tail_abs H.bdd l0.le H.h1 H.mono (b := b) (w := w) (k+2) (X ω')
      have lip := sparse_head_lip H.lip H.b0 l0 H.ρ1 H.mono (w := w) k (l (ω' j)) (X ω')
      have dist : |l (ω' j) - X ω'| ≤ ℓ / b ^ n (k+1) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [mem.1])]; linarith [mem.2]
      have lipb : |v (ω' j) - sparseHead q b lam n w (k+1) (X ω')| ≤ Δ :=
        lip.trans (mul_le_mul_of_nonneg_left dist Lip0)
      obtain ⟨tl1, tl2⟩ := abs_le.1 tail
      obtain ⟨lb1, lb2⟩ := abs_le.1 lipb
      obtain ⟨q1, q2⟩ := abs_le.1 hq
      have lp := pow_pos l0 (n (k+1))
      have m1 : lam ^ n (k+1) * q p0 ≤ lam ^ n (k+1) * q (w (k+1) + b ^ n (k+1) * X ω') :=
        mul_le_mul_of_nonneg_left tlo lp.le
      have m2 : lam ^ n (k+1) * q (w (k+1) + b ^ n (k+1) * X ω') ≤ lam ^ n (k+1) * (q p0 + c * ℓ) :=
        mul_le_mul_of_nonneg_left thi lp.le
      constructor
      · simp only [a]; linarith
      · simp only [a, W]; linarith
    · obtain ⟨x1, x2⟩ := abs_le.1 hx
      constructor
      · simp only [hw]; linarith [mem.2]
      · simp only [hw]; linarith [mem.1]
    · simp only [childSet, dif_pos hi]
      refine ⟨fun i hi' => ?_, hq⟩
      by_cases h : i = j
      · subst h; simp
      · rw [Function.update_of_ne h]; exact agree i (by omega)
  have meas := (measure_mono cover).trans ((measure_biUnion_finset_le qual childSet).trans
    (Finset.sum_le_card_nsmul qual _ (ENNReal.ofReal (cylMass b n ℓ k0 (j+1) * φ)) (fun i hi => by
      have hiN : i < N := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      simp only [childSet, dif_pos hiN]
      exact child ⟨i, hiN⟩)))
  -- counting
  have spread : ∀ i i', i ≤ i' → i' < N → σ * (i' - i) ≤ v i' - v i := by
    intro i i' hii hi'
    have k1 : 1 ≤ k := by omega
    have bg : BigGap K b lam n ℓ c (k - 1) := hbig _ (by omega)
    have hx := inParent i (lt_of_le_of_lt hii hi')
    have hx' := inParent i' hi'
    have hlL : L = goodLeft b n w p0 k (addrIdx b n w p0 ℓ k0 m0 ω j) := rfl
    rw [hlL] at hx hx'
    have hl' : l i ≤ l i' := by
      simp only [l]; rw [goodLeft_add, goodLeft_add]
      have : (i:ℝ) ≤ i' := by exact_mod_cast hii
      have := div_le_div_of_nonneg_right this B1.le
      linarith
    have st := H.head_steep w k1 bg hx hx' hl'
    have dl : l i' - l i = ((i':ℝ) - i) / b ^ n (k+1) := by
      simp only [l]; rw [goodLeft_add, goodLeft_add]; ring
    rw [dl] at st
    have : σ * ((i':ℝ) - i) = c / 2 * (b * lam) ^ n k * (((i':ℝ) - i) / b ^ n (k+1)) := by
      simp only [σ]; ring
    rw [this]; exact st
  have spreadH : ∀ i i', i ≤ i' → i' < N → (1 / b ^ n (k+1)) * (i' - i) ≤ l i' - l i := by
    intro i i' _ _
    simp only [l]; rw [goodLeft_add, goodLeft_add]; apply le_of_eq; ring
  have cntV := card_window_le v σ0 spread a W W0
  have cntH := card_window_le l (one_div_pos.2 B1) spreadH hw (2 * r + ℓ / b ^ n (k+1))
    (by have := H.len_pos (k+1); linarith)
  have subV : qual ⊆ (Finset.range N).filter (fun i => v i ∈ Icc a (a + W)) :=
    fun i hi => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2.1⟩
  have subH : qual ⊆ (Finset.range N).filter (fun i => l i ∈ Icc hw (hw + (2 * r + ℓ / b ^ n (k+1)))) :=
    fun i hi => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2.2⟩
  have cV : (qual.card : ℝ) ≤ W / σ + 1 := (Nat.cast_le.2 (Finset.card_le_card subV)).trans cntV
  have cH : (qual.card : ℝ) ≤ 2 * r * b ^ n (k+1) + 2 := by
    refine (Nat.cast_le.2 (Finset.card_le_card subH)).trans (cntH.trans ?_)
    rw [div_div_eq_mul_div, div_one, add_mul, div_mul_cancel₀ _ B1.ne']
    linarith [H.ℓ_le]
  refine meas.trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have cm := cylMass_pos b n ℓ k0 (j+1)
  have hmin : (qual.card : ℝ) ≤ min (2 * r * b ^ n (k0 + j + 1) + 2)
      ((2 * r + c * ℓ * lam ^ n (k0 + j + 1) + 2 * (M * lam ^ n (k0 + j + 2) / (1 - lam)) +
        2 * (K * (b * lam) ^ (n (k0 + j) + 1) / (b * lam - 1) * (ℓ / b ^ n (k0 + j + 1)))) /
        (c / 2 * (b * lam) ^ n (k0 + j) / b ^ n (k0 + j + 1)) + 1) := le_min cH cV
  calc (qual.card : ℝ) * (cylMass b n ℓ k0 (j+1) * φ) = cylMass b n ℓ k0 (j+1) * qual.card * φ := by ring
    _ ≤ _ := by gcongr

end SparseLowerHyp

/-! ### The exponent of the main term -/

theorem rpow_le_of_le_rpow {r t e : ℝ} (hr : 0 < r) (hrt : r ≤ t) (he : 0 ≤ e) : r ^ e ≤ t ^ e :=
  Real.rpow_le_rpow hr.le hrt he

/-- The main term is at most `r^d` with `d` the sparse dimension of `x' / x`. -/
theorem main_term_le {α b x x' r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 1 < b) (hx : 0 < x) (hxx : x ≤ x')
    (hr : 0 < r) (hr1 : r ≤ 1) :
    min r (max r (b ^ (-(α * x'))) / b ^ ((1 - α) * x)) * min 1 (r / b ^ (-(α * x'))) ≤
      r ^ sparseDim α (x' / x) := by
  have b0 : 0 < b := zero_lt_one.trans hb
  set lamA := b ^ (-(α * x'))
  set ρk := b ^ ((1 - α) * x)
  have l1 : 0 < lamA := Real.rpow_pos_of_pos b0 _
  have ρ0 : 0 < ρk := Real.rpow_pos_of_pos b0 _
  have ρ1 : 1 ≤ ρk := Real.one_le_rpow hb.le (by nlinarith)
  set D := (1 - α) * x + α * x' with hDdef
  have D0 : 0 < D := by
    have : 0 < (1 - α) * x := mul_pos (by linarith) hx
    have : 0 < α * x' := mul_pos hα0 (by linarith)
    linarith
  have hd : sparseDim α (x' / x) = 1 + (1 - α) * x / D := by
    unfold sparseDim; congr 1; simp only [D]; field_simp
  have d1 : sparseDim α (x' / x) - 1 = (1 - α) * x / D := by rw [hd]; ring
  have d2 : 2 - sparseDim α (x' / x) = α * x' / D := by rw [hd]; simp only [D]; field_simp; ring
  have e1 : 0 ≤ sparseDim α (x' / x) - 1 := by rw [d1]; exact div_nonneg (by nlinarith) D0.le
  have e2 : 0 ≤ 2 - sparseDim α (x' / x) := by rw [d2]; exact div_nonneg (by nlinarith) D0.le
  -- `r / ρk ≤ r^d` whenever `r ≥ b^{-D}`
  have keyA : b ^ (-D) ≤ r → r / ρk ≤ r ^ sparseDim α (x' / x) := by
    intro hrD
    have : (r⁻¹) ^ (sparseDim α (x' / x) - 1) ≤ ρk := by
      have h1 : r⁻¹ ≤ b ^ D := by
        rw [inv_le_comm₀ hr (Real.rpow_pos_of_pos b0 _), ← Real.rpow_neg b0.le]; exact hrD
      calc (r⁻¹) ^ (sparseDim α (x' / x) - 1) ≤ (b ^ D) ^ (sparseDim α (x' / x) - 1) :=
            Real.rpow_le_rpow (inv_pos.2 hr).le h1 e1
        _ = ρk := by
            rw [← Real.rpow_mul b0.le, d1]; simp only [ρk]; congr 1; field_simp
    have hpow : r ^ sparseDim α (x' / x) = r * r ^ (sparseDim α (x' / x) - 1) := by
      rw [← Real.rpow_one_add' hr.le (by linarith)]; congr 1; ring
    rw [hpow, div_le_iff₀ ρ0]
    have : r ^ (sparseDim α (x' / x) - 1) * (r⁻¹) ^ (sparseDim α (x' / x) - 1) = 1 := by
      rw [← Real.mul_rpow hr.le (inv_pos.2 hr).le, mul_inv_cancel₀ hr.ne', Real.one_rpow]
    have pr : 0 < r ^ (sparseDim α (x' / x) - 1) := Real.rpow_pos_of_pos hr _
    calc r = r * (r ^ (sparseDim α (x' / x) - 1) * (r⁻¹) ^ (sparseDim α (x' / x) - 1)) := by rw [this, mul_one]
      _ ≤ r * (r ^ (sparseDim α (x' / x) - 1) * ρk) := by gcongr
      _ = _ := by ring
  have bD : b ^ (-D) = lamA / ρk := by
    simp only [lamA, ρk, D]; rw [← Real.rpow_sub b0]; congr 1; ring
  have lamD : b ^ (-D) ≤ lamA := by rw [bD]; exact div_le_self l1.le ρ1
  by_cases hA : lamA ≤ r
  · rw [max_eq_left hA]
    have m1 : min r (r / ρk) ≤ r / ρk := min_le_right _ _
    have m2 : min 1 (r / lamA) ≤ 1 := min_le_left _ _
    calc min r (r / ρk) * min 1 (r / lamA) ≤ r / ρk * 1 :=
          mul_le_mul m1 m2 (le_min zero_le_one (div_pos hr l1).le) (div_pos hr ρ0).le
      _ ≤ _ := by rw [mul_one]; exact keyA (lamD.trans hA)
  · push_neg at hA
    rw [max_eq_right hA.le, min_eq_right (div_le_one_of_le₀ hA.le l1.le)]
    by_cases hB : lamA / ρk ≤ r
    · rw [min_eq_right hB]
      calc lamA / ρk * (r / lamA) = r / ρk := by field_simp; ring
        _ ≤ _ := keyA (bD ▸ hB)
    · push_neg at hB
      rw [min_eq_left hB.le]
      have : r ^ (2 - sparseDim α (x' / x)) ≤ lamA := by
        have h1 : r ≤ b ^ (-D) := by rw [bD]; exact hB.le
        calc r ^ (2 - sparseDim α (x' / x)) ≤ (b ^ (-D)) ^ (2 - sparseDim α (x' / x)) :=
              Real.rpow_le_rpow hr.le h1 e2
          _ = lamA := by
              rw [← Real.rpow_mul b0.le, d2]; simp only [lamA]; congr 1; field_simp; ring
      have hpow : r * r = r ^ sparseDim α (x' / x) * r ^ (2 - sparseDim α (x' / x)) := by
        rw [← Real.rpow_add hr, show sparseDim α (x' / x) + (2 - sparseDim α (x' / x)) = 1 + 1 by ring,
          Real.rpow_add hr, Real.rpow_one]
      rw [mul_div_assoc', div_le_iff₀ l1, hpow]
      exact mul_le_mul_of_nonneg_left this (Real.rpow_pos_of_pos hr _).le

/-! ### The ball bound in final form -/

namespace SparseLowerHyp
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {p0 ℓ c : ℝ}
  (H : SparseLowerHyp q K M b lam n p0 ℓ c) (w : ℕ → ℝ) {k0 : ℕ} (m0 : ℤ) (hk0 : 1 ≤ k0)
  (hbig : ∀ k, k0 ≤ k + 1 → BigGap K b lam n ℓ c k)
include H

omit H in
theorem cylMass_le' (hbig' : ∀ j, BigGap K b lam n ℓ c (k0 + j)) (H : SparseLowerHyp q K M b lam n p0 ℓ c)
    (j : ℕ) : cylMass b n ℓ k0 j ≤ (4 / ℓ) ^ j * (b ^ n k0 / b ^ n (k0 + j)) := by
  induction j with
  | zero => simp [cylMass, div_self (H.B0 k0).ne']
  | succ j ih =>
    rw [cylMass_succ]
    have bounds := (H.nChild_bounds (hbig' j)).1
    have N0 : (0:ℝ) < nChild b n ℓ (k0 + j) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have B := H.B0 (k0 + j)
    have B1 := H.B0 (k0 + j + 1)
    have ℓ0 := H.ℓ_pos
    have inv : 1 / (nChild b n ℓ (k0 + j) : ℝ) ≤ 4 * b ^ n (k0 + j) / (ℓ * b ^ n (k0 + j + 1)) := by
      rw [div_le_div_iff₀ N0 (by positivity)]
      rw [div_le_iff₀ (by positivity)] at bounds
      linarith
    calc cylMass b n ℓ k0 j / nChild b n ℓ (k0 + j) = cylMass b n ℓ k0 j * (1 / (nChild b n ℓ (k0 + j) : ℝ)) := by ring
      _ ≤ (4 / ℓ) ^ j * (b ^ n k0 / b ^ n (k0 + j)) * (4 * b ^ n (k0 + j) / (ℓ * b ^ n (k0 + j + 1))) :=
          mul_le_mul ih inv (by positivity) (by have := H.B0 k0; positivity)
      _ = (4 / ℓ) ^ (j+1) * (b ^ n k0 / b ^ n (k0 + (j+1))) := by
          rw [show k0 + (j+1) = k0 + j + 1 by ring]; field_simp; ring

end SparseLowerHyp

/-- The window constant. -/
def windowConst (K : ℝ≥0) (M b lam ℓ c : ℝ) : ℝ :=
  2 + c * ℓ + 2 * M / (1 - lam) + 2 * K * (b * lam) * ℓ / (b * lam - 1)

/-- The counting constant of the ball bound. -/
def ballConst (K : ℝ≥0) (M b lam ℓ c : ℝ) : ℝ := max (2 + 2 / ℓ) (4 * windowConst K M b lam ℓ c / c)

theorem window_le {K : ℝ≥0} {M lam ℓ c ρ : ℝ} (hM : 0 ≤ M) (hl : lam < 1) (hℓ : 0 < ℓ) (hc : 0 < c)
    (hρ : 1 < ρ) {Bk1 lk1 lk2 ρk r : ℝ} (hBk1 : 0 < Bk1) (hlk1 : 0 < lk1) (hr : 0 < r)
    (h21 : lk2 ≤ lk1) (hρB : ρk / Bk1 ≤ lk1) :
    2 * r + c * ℓ * lk1 + 2 * (M * lk2 / (1 - lam)) + 2 * (K * (ρ * ρk) / (ρ - 1) * (ℓ / Bk1)) ≤
      (2 + c * ℓ + 2 * M / (1 - lam) + 2 * K * ρ * ℓ / (ρ - 1)) * max r lk1 := by
  set u := max r lk1
  have ru : r ≤ u := le_max_left _ _
  have lu : lk1 ≤ u := le_max_right _ _
  have l1 : 0 < 1 - lam := by linarith
  have ρ0 : 0 < ρ - 1 := by linarith
  have e1 : M * lk2 / (1 - lam) ≤ M / (1 - lam) * u := by
    rw [show M / (1 - lam) * u = M * u / (1 - lam) by ring]
    apply div_le_div_of_nonneg_right _ l1.le
    exact mul_le_mul_of_nonneg_left (h21.trans lu) hM
  have e2 : K * (ρ * ρk) / (ρ - 1) * (ℓ / Bk1) ≤ K * ρ * ℓ / (ρ - 1) * u := by
    have : K * (ρ * ρk) / (ρ - 1) * (ℓ / Bk1) = K * ρ * ℓ / (ρ - 1) * (ρk / Bk1) := by
      field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hρB.trans lu) (by positivity)
  have e3 : c * ℓ * lk1 ≤ c * ℓ * u := mul_le_mul_of_nonneg_left lu (by positivity)
  have : (2 + c * ℓ + 2 * M / (1 - lam) + 2 * K * ρ * ℓ / (ρ - 1)) * u =
      2 * u + c * ℓ * u + 2 * (M / (1 - lam) * u) + 2 * (K * ρ * ℓ / (ρ - 1) * u) := by ring
  rw [this]
  linarith

theorem min_one_mul_le {A x : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) : min 1 (A * x) ≤ A * min 1 x := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]; exact min_le_right _ _
  · rw [min_eq_left h, mul_one]; exact (min_le_left _ _).trans hA

namespace SparseLowerHyp
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {p0 ℓ c : ℝ}
  (H : SparseLowerHyp q K M b lam n p0 ℓ c) (w : ℕ → ℝ) {k0 : ℕ} (m0 : ℤ) (hk0 : 1 ≤ k0)
  (hbig : ∀ k, k0 ≤ k + 1 → BigGap K b lam n ℓ c k)
include H hk0 hbig

/-- **The ball bound.** -/
theorem ball_bound (j : ℕ) (ω : Address b n ℓ k0) (r : ℝ) (hr1 : ℓ / b ^ n (k0 + j + 1) ≤ r)
    (hr2 : r < ℓ / b ^ n (k0 + j)) (t : ℕ) (ht : lam ^ n (k0 + j + t + 2) ≤ r) :
    addrLaw b n ℓ k0 {ω' | |addrPoint b n w p0 ℓ k0 m0 ω' - addrPoint b n w p0 ℓ k0 m0 ω| ≤ r ∧
        |sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω') -
          sparseSeries q b lam n w (addrPoint b n w p0 ℓ k0 m0 ω)| ≤ r} ≤
      ENNReal.ofReal ((4 / ℓ) ^ (j+1) * b ^ n k0 * ballConst K M b lam ℓ c *
        lowerConst K M b lam ℓ c ^ (t+1) *
          r ^ sparseDim (-(Real.log lam / Real.log b)) ((n (k0 + j + 1) : ℝ) / n (k0 + j))) := by
  have hbig' : ∀ j', BigGap K b lam n ℓ c (k0 + j') := fun j' => hbig _ (by omega)
  set k := k0 + j with hk
  set A := lowerConst K M b lam ℓ c
  have A1 : 1 ≤ A := H.lowerConst_ge_one
  have l0 := H.l0
  have b0 := H.b0
  have B1 := H.B0 (k+1)
  have Bk := H.B0 k
  have ℓ0 := H.ℓ_pos
  have hr : 0 < r := lt_of_lt_of_le (div_pos ℓ0 B1) hr1
  have hr1' : r ≤ 1 := by
    have : ℓ / b ^ n k ≤ ℓ := div_le_self ℓ0.le (one_le_pow₀ H.hb.le)
    linarith [H.ℓ_le]
  set X := addrPoint b n w p0 ℓ k0 m0
  set y := sparseSeries q b lam n w (X ω)
  set φ := min 1 (A ^ (t+1) * (r / lam ^ n (k+1)))
  have φ0 : 0 ≤ φ := le_min zero_le_one (by positivity)
  have child : ∀ i : Fin (nChild b n ℓ (k0 + j)),
      addrLaw b n ℓ k0 {ω'' | ω'' ∈ PiNat.cylinder (Function.update ω j i) (j+1) ∧
        |sparseSeries q b lam n w (X ω'') - y| ≤ r} ≤ ENNReal.ofReal (cylMass b n ℓ k0 (j+1) * φ) := by
    intro i
    have h1 := child_trivial (q := q) (lam := lam) (p0 := p0) w m0 j ω y r i
    have h2 := H.vertical w m0 hk0 hbig t (j+1) (Function.update ω j i) y r hr (by
      rw [show k0 + (j+1) + t + 1 = k0 + j + t + 2 by ring]; exact ht)
    rw [show k0 + (j+1) = k + 1 by omega] at h2
    have cm := cylMass_pos b n ℓ k0 (j+1)
    have e : ENNReal.ofReal (cylMass b n ℓ k0 (j+1) * φ) =
        min (ENNReal.ofReal (cylMass b n ℓ k0 (j+1) * 1))
          (ENNReal.ofReal (cylMass b n ℓ k0 (j+1) * (A ^ (t+1) * (r / lam ^ n (k+1))))) := by
      rw [← Monotone.map_min (fun _ _ h => ENNReal.ofReal_le_ofReal h), ← mul_min_of_nonneg _ _ cm.le]
    rw [e]; exact le_min h1 h2
  have bm := H.ball_mass w m0 hk0 hbig j ω r hr hr2 φ φ0 child
  refine bm.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the real inequality
  rw [← hk] at *
  set α := -(Real.log lam / Real.log b)
  obtain ⟨α0, α1⟩ := alpha_mem H.hb H.hs H.h1
  have hlamr : lam = b ^ (-α) := lam_eq_rpow H.hb l0
  have lamk1 : lam ^ n (k+1) = b ^ (-(α * n (k+1))) := by
    rw [hlamr, ← Real.rpow_natCast, ← Real.rpow_mul b0.le]; ring_nf
  have ρk : (b * lam) ^ n k = b ^ ((1 - α) * n k) := by
    rw [hlamr, mul_pow, ← Real.rpow_natCast (b ^ (-α)), ← Real.rpow_mul b0.le, ← Real.rpow_natCast b,
      ← Real.rpow_add b0]; ring_nf
  have nk : (0:ℝ) < n k := by
    have := strictMono_le_self H.mono k; have : 1 ≤ k := by omega
    exact_mod_cast (show 0 < n k by omega)
  have nkk : (n k : ℝ) ≤ n (k+1) := by exact_mod_cast H.mono.monotone (Nat.le_succ k)
  have main := main_term_le α0 α1 H.hb nk nkk hr hr1'
  rw [← lamk1, ← ρk] at main
  -- counting bound
  set Cw := windowConst K M b lam ℓ c
  set W := 2 * r + c * ℓ * lam ^ n (k + 1) + 2 * (M * lam ^ n (k + 2) / (1 - lam)) +
    2 * (K * (b * lam) ^ (n k + 1) / (b * lam - 1) * (ℓ / b ^ n (k + 1)))
  set σ := c / 2 * (b * lam) ^ n k / b ^ n (k + 1)
  have σ0 : 0 < σ := by have := H.c_pos; have := pow_pos (zero_lt_one.trans H.ρ1) (n k); positivity
  have hWle : W ≤ Cw * max r (lam ^ n (k+1)) := by
    have := window_le (K := K) H.M0 H.h1 ℓ0 H.c_pos H.ρ1 (Bk1 := b ^ n (k+1)) (lk1 := lam ^ n (k+1))
      (lk2 := lam ^ n (k+2)) (ρk := (b * lam) ^ n k) (r := r) B1 (pow_pos l0 _) hr
      (pow_le_pow_of_le_one l0.le H.h1.le (H.mono.monotone (show k+1 ≤ k+2 by omega)))
      (by rw [div_le_iff₀ B1, ← mul_pow, mul_comm lam b]
          exact pow_le_pow_right₀ H.ρ1.le (H.mono.monotone (show k ≤ k+1 by omega)))
    simp only [W, Cw, windowConst]
    rw [pow_succ']; exact this
  have Wσ1 : 1 ≤ W / σ := by
    rw [le_div_iff₀ σ0]
    have g := (hbig' j).2.2
    have : σ ≤ c * ℓ * lam ^ n (k+1) := by
      simp only [σ]
      rw [div_le_iff₀ B1]
      have c0 := H.c_pos
      have ρ0 := pow_pos (zero_lt_one.trans H.ρ1) (n k)
      calc c / 2 * (b * lam) ^ n k = c * ℓ * (b * lam) ^ n k * (1 / (2 * ℓ)) := by field_simp; ring
        _ ≤ c * ℓ * (b * lam) ^ n k * (b * lam) ^ (n (k+1) - n k) :=
            mul_le_mul_of_nonneg_left g (by positivity)
        _ = c * ℓ * ((b * lam) ^ n k * (b * lam) ^ (n (k+1) - n k)) := by ring
        _ = c * ℓ * (b * lam) ^ n (k+1) := by rw [H.rpow_gap k]
        _ = c * ℓ * lam ^ n (k+1) * b ^ n (k+1) := by rw [mul_pow]; ring
    have : 0 ≤ 2 * r + 2 * (M * lam ^ n (k + 2) / (1 - lam)) +
        2 * (K * (b * lam) ^ (n k + 1) / (b * lam - 1) * (ℓ / b ^ n (k + 1))) := by
      have := H.M0; have := H.ρ1; have := H.h1
      have : 0 ≤ M * lam ^ n (k + 2) / (1 - lam) := div_nonneg (by positivity) (by linarith)
      have : 0 ≤ K * (b * lam) ^ (n k + 1) / (b * lam - 1) := div_nonneg (by positivity) (by linarith)
      positivity
    rw [one_mul]; simp only [W]; linarith
  have hmin : min (2 * r * b ^ n (k + 1) + 2) (W / σ + 1) ≤
      ballConst K M b lam ℓ c * b ^ n (k+1) * min r (max r (lam ^ n (k+1)) / (b * lam) ^ n k) := by
    have hH : 2 * r * b ^ n (k + 1) + 2 ≤ (2 + 2 / ℓ) * r * b ^ n (k+1) := by
      have : ℓ ≤ r * b ^ n (k+1) := by rwa [div_le_iff₀ B1] at hr1
      have : 2 ≤ 2 / ℓ * (r * b ^ n (k+1)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ℓ0]; linarith
      nlinarith
    have hV : W / σ + 1 ≤ 4 * Cw / c * b ^ n (k+1) * (max r (lam ^ n (k+1)) / (b * lam) ^ n k) := by
      have : W / σ + 1 ≤ 2 * (W / σ) := by linarith
      refine this.trans ?_
      have ρ0 := pow_pos (zero_lt_one.trans H.ρ1) (n k)
      have c0 := H.c_pos
      calc 2 * (W / σ) ≤ 2 * (Cw * max r (lam ^ n (k+1)) / σ) := by gcongr
        _ = 4 * Cw / c * b ^ n (k+1) * (max r (lam ^ n (k+1)) / (b * lam) ^ n k) := by
            simp only [σ]; field_simp; ring
    have Cb1 : 2 + 2 / ℓ ≤ ballConst K M b lam ℓ c := le_max_left _ _
    have Cb2 : 4 * Cw / c ≤ ballConst K M b lam ℓ c := le_max_right _ _
    have mpos : 0 ≤ max r (lam ^ n (k+1)) / (b * lam) ^ n k :=
      div_nonneg (le_max_of_le_left hr.le) (pow_pos (zero_lt_one.trans H.ρ1) _).le
    rcases le_total r (max r (lam ^ n (k+1)) / (b * lam) ^ n k) with h | h
    · rw [min_eq_left h]
      refine (min_le_left _ _).trans (hH.trans ?_)
      have := mul_le_mul_of_nonneg_right Cb1 (mul_nonneg hr.le B1.le)
      linarith
    · rw [min_eq_right h]
      refine (min_le_right _ _).trans (hV.trans ?_)
      have := mul_le_mul_of_nonneg_right Cb2 (mul_nonneg B1.le mpos)
      linarith
  have hφ : φ ≤ A ^ (t+1) * min 1 (r / lam ^ n (k+1)) :=
    min_one_mul_le (one_le_pow₀ A1) (div_pos hr (pow_pos l0 _)).le
  have hcyl := cylMass_le' hbig' H (j+1)
  rw [show k0 + (j+1) = k + 1 by omega] at hcyl
  have cm := cylMass_pos b n ℓ k0 (j+1)
  have minpos : 0 ≤ min (2 * r * b ^ n (k + 1) + 2) (W / σ + 1) :=
    le_min (by positivity) (by linarith)
  have mt0 : 0 ≤ min r (max r (lam ^ n (k + 1)) / (b * lam) ^ n k) :=
    le_min hr.le (div_nonneg (le_max_of_le_left hr.le) (pow_pos (zero_lt_one.trans H.ρ1) _).le)
  have Cb0 : 0 ≤ ballConst K M b lam ℓ c := le_trans (by positivity) (le_max_left (2 + 2/ℓ) _)
  have alg : ∀ (a B0 B1' C m A' m' : ℝ), B1' ≠ 0 →
      a * (B0 / B1') * (C * B1' * m) * (A' * m') = a * B0 * C * A' * (m * m') := by
    intro a B0 B1' C m A' m' h; field_simp; ring
  have s1 : cylMass b n ℓ k0 (j+1) * min (2 * r * b ^ n (k + 1) + 2) (W / σ + 1) ≤
      ((4 / ℓ) ^ (j+1) * (b ^ n k0 / b ^ n (k+1))) *
        (ballConst K M b lam ℓ c * b ^ n (k+1) * min r (max r (lam ^ n (k+1)) / (b * lam) ^ n k)) :=
    mul_le_mul hcyl hmin minpos (by positivity)
  have s2 := mul_le_mul s1 hφ φ0 (by positivity)
  rw [alg _ _ _ _ _ _ _ B1.ne'] at s2
  refine s2.trans ?_
  have pre : 0 ≤ (4 / ℓ) ^ (j+1) * b ^ n k0 * ballConst K M b lam ℓ c * A ^ (t+1) := by
    have := H.B0 k0; positivity
  exact mul_le_mul_of_nonneg_left main pre

end SparseLowerHyp

end Takagi
