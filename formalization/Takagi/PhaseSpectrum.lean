import Takagi.SparseDimension
import Takagi.ExceptionalPairs

/-! # The phase spectrum (part (B3) of Theorem B)

If a cancelling two-sided phase exists, its one-sided sum is Lipschitz. Changing
the phases at a sparse set of indices `n_k` by a fixed amount `a` adds the sparse
series `∑ λ^{n_k} q(V*_{n_k} + b^{n_k} x)` with `q = ψ(· + a) - ψ`, which has an
affine piece of positive slope. A Lipschitz shear does not change dimensions,
and choosing `n_k` with `n_{k+1}/n_k → R ∈ [1, ∞]` realizes every value in `[1, D]`,
for every prescribed finite set of coordinates. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

/-! ### An increasing knot -/

theorem Polygonal.pieces_nat {ψ : ℝ → ℝ} (hψ : Polygonal ψ) :
    ∃ (n : ℕ) (P S C : ℕ → ℝ), 0 < n ∧ (∀ i < n, P i < P (i+1)) ∧ P n = P 0 + 1 ∧
      ∀ i < n, ∀ z ∈ Icc (P i) (P (i+1)), ψ z = S i * z + C i := by
  classical
  obtain ⟨n, p, mono, top, aff⟩ := hψ.pieces
  choose s c hsc using aff
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [this] at top; linarith
    · exact h
  let P : ℕ → ℝ := fun i => if h : i ≤ n then p ⟨i, by omega⟩ else p (Fin.last n)
  let S : ℕ → ℝ := fun i => if h : i < n then s ⟨i, h⟩ else 0
  let C : ℕ → ℝ := fun i => if h : i < n then c ⟨i, h⟩ else 0
  refine ⟨n, P, S, C, n0, fun i hi => ?_, ?_, fun i hi z hz => ?_⟩
  · simp only [P, dif_pos hi.le, dif_pos (show i + 1 ≤ n by omega)]
    exact mono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  · simp only [P, dif_pos le_rfl, dif_pos (Nat.zero_le n)]
    exact top
  · simp only [P, S, C, dif_pos hi.le, dif_pos (show i + 1 ≤ n by omega), dif_pos hi] at hz ⊢
    exact hsc ⟨i, hi⟩ z hz

theorem Polygonal.exists_increasing_knot {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y) :
    ∃ Pk δ sL cL sR cR : ℝ, 0 < δ ∧ sL < sR ∧ (∀ z ∈ Icc (Pk - δ) Pk, ψ z = sL * z + cL) ∧
      ∀ z ∈ Icc Pk (Pk + δ), ψ z = sR * z + cR := by
  obtain ⟨n, P, S, C, n0, mono, top, aff⟩ := hψ.pieces_nat
  by_contra hno
  push_neg at hno
  -- slopes do not increase at interior knots
  have inner : ∀ i, i + 1 < n → S (i+1) ≤ S i := by
    intro i hi
    by_contra hlt
    push_neg at hlt
    have l1 := mono i (by omega)
    have l2 := mono (i+1) hi
    obtain ⟨z1, hz1⟩ := hno (P (i+1)) (min (P (i+1) - P i) (P (i+2) - P (i+1)))
      (S i) (C i) (S (i+1)) (C (i+1)) (lt_min (by linarith) (by linarith)) hlt
      (fun z hz => aff i (by omega) z ⟨by linarith [hz.1, min_le_left (P (i+1) - P i) (P (i+2) - P (i+1))], hz.2⟩)
    exact hz1.2 (aff (i+1) hi z1 ⟨hz1.1.1, by linarith [hz1.1.2, min_le_right (P (i+1) - P i) (P (i+2) - P (i+1))]⟩)
  -- nor at the wrap-around knot
  have wrap : S 0 ≤ S (n-1) := by
    by_contra hlt
    push_neg at hlt
    have l1 := mono (n-1) (by omega)
    have l0 := mono 0 n0
    rw [show n - 1 + 1 = n by omega] at l1
    obtain ⟨z1, hz1⟩ := hno (P n) (min (P n - P (n-1)) (P 1 - P 0))
      (S (n-1)) (C (n-1)) (S 0) (C 0 - S 0) (lt_min (by linarith) (by linarith)) hlt
      (fun z hz => aff (n-1) (by omega) z ⟨by linarith [hz.1, min_le_left (P n - P (n-1)) (P 1 - P 0)],
        by rw [show n - 1 + 1 = n by omega]; exact hz.2⟩)
    apply hz1.2
    have hz : z1 - 1 ∈ Icc (P 0) (P 1) := by
      constructor
      · linarith [hz1.1.1, top]
      · linarith [hz1.1.2, min_le_right (P n - P (n-1)) (P 1 - P 0), top]
    have := aff 0 n0 (z1 - 1) hz
    rw [← hψ.periodic.sub_eq z1, this]; ring
  -- hence all slopes agree
  have allS : ∀ i < n, S i = S 0 := by
    have dec : ∀ i < n, S i ≤ S 0 := by
      intro i hi
      induction i with
      | zero => exact le_rfl
      | succ i ih => exact (inner i hi).trans (ih (by omega))
    have inc : ∀ i < n, S (n-1) ≤ S i := by
      intro i hi
      obtain ⟨m, rfl⟩ : ∃ m, i = n - 1 - m := ⟨n - 1 - i, by omega⟩
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        by_cases hm : m < n - 1
        · have := inner (n - 1 - (m+1)) (by omega)
          rw [show n - 1 - (m+1) + 1 = n - 1 - m by omega] at this
          exact (ih (by omega)).trans this
        · have : n - 1 - (m+1) = n - 1 - m := by omega
          rw [this]; exact ih (by omega)
    intro i hi
    exact le_antisymm (dec i hi) (wrap.trans (inc i hi))
  have mono_le : ∀ i ≤ n, P 0 ≤ P i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (mono i (by omega)).le
  -- and intercepts agree, so `ψ` is affine on a period
  have affine : ∀ i ≤ n, ∀ z ∈ Icc (P 0) (P i), ψ z = S 0 * z + C 0 := by
    intro i hi
    induction i with
    | zero =>
      intro z hz
      have : z = P 0 := le_antisymm hz.2 hz.1
      subst this
      have := aff 0 n0 (P 0) ⟨le_rfl, (mono 0 n0).le⟩
      rw [this, allS 0 n0]
    | succ i ih =>
      intro z hz
      rcases le_or_lt z (P i) with h | h
      · exact ih (by omega) z ⟨hz.1, h⟩
      · have hi' : i < n := by omega
        have e1 := aff i hi' z ⟨h.le, hz.2⟩
        have e2 := aff i hi' (P i) ⟨le_rfl, (mono i hi').le⟩
        have mono0 : P 0 ≤ P i := mono_le i (by omega)
        have e3 := ih (by omega) (P i) ⟨mono0, le_rfl⟩
        rw [allS i hi'] at e1 e2
        rw [e1]; linarith
  have per : S 0 = 0 := by
    have h1 := affine n le_rfl (P 0) ⟨le_rfl, by linarith⟩
    have h2 := affine n le_rfl (P n) ⟨by linarith, le_rfl⟩
    rw [top] at h2
    have : ψ (P 0 + 1) = ψ (P 0) := hψ.periodic (P 0)
    linarith
  -- so `ψ` is constant
  obtain ⟨x, y, hxy⟩ := nonconst
  have const : ∀ t, ψ t = C 0 := by
    intro t
    set m := ⌊t - P 0⌋
    have h1 : P 0 ≤ t - m := by have := Int.floor_le (t - P 0); linarith
    have h2 : t - m ≤ P 0 + 1 := by have := Int.lt_floor_add_one (t - P 0); linarith
    have := affine n le_rfl (t - m) ⟨h1, by rw [top]; exact h2⟩
    rw [per, zero_mul, zero_add] at this
    have pe : ψ (t - m) = ψ t := by
      have := hψ.periodic.sub_int_mul_eq (x := t) m; rwa [mul_one] at this
    rw [← pe, this]
  exact hxy (by rw [const x, const y])

/-- **An increment with an affine piece of positive slope.** -/
theorem Polygonal.exists_affine_increment {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y) :
    ∃ a p0 ℓ c : ℝ, 0 < ℓ ∧ ℓ ≤ 1/2 ∧ 0 < c ∧
      ∀ t ∈ Icc p0 (p0 + ℓ), ψ (t + a) - ψ t = (ψ (p0 + a) - ψ p0) + c * (t - p0) := by
  obtain ⟨Pk, δ, sL, cL, sR, cR, hδ, hs, hL, hR⟩ := hψ.exists_increasing_knot nonconst
  set a := min δ (1/2)
  have a0 : 0 < a := lt_min hδ (by norm_num)
  have aδ : a ≤ δ := min_le_left _ _
  refine ⟨a, Pk - a, a, sR - sL, a0, min_le_right _ _, by linarith, fun t ht => ?_⟩
  have t1 : t ∈ Icc (Pk - δ) Pk := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have t2 : t + a ∈ Icc Pk (Pk + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have p1 : Pk - a ∈ Icc (Pk - δ) Pk := ⟨by linarith, by linarith⟩
  have p2 : Pk - a + a ∈ Icc Pk (Pk + δ) := ⟨by linarith, by linarith⟩
  rw [hL t t1, hR (t + a) t2, hL (Pk - a) p1, hR (Pk - a + a) p2]
  ring

/-! ### A cancelling phase has a Lipschitz one-sided sum -/

theorem cancelling_onesided_lipschitz {ψ : ℝ → ℝ} (hψ : Polygonal ψ) {b lam : ℝ} (hb : 1 < b)
    (hs : b⁻¹ < lam) (h1 : lam < 1) {V : ℤ → ℝ} (cancel : Cancelling ψ b lam V) :
    ∃ C : ℝ≥0, LipschitzWith C (polySeries ψ b lam (fun m : ℕ => V m)) := by
  obtain ⟨K, lip⟩ := hψ.lipschitz
  obtain ⟨M, bdd⟩ := hψ.bounded
  obtain ⟨C, hC⟩ := cancelling_lipschitz lip bdd hb hs h1 V cancel
  exact ⟨C, by simpa [polySeries, profileSeries] using hC⟩

/-! ### Lipschitz shears -/

theorem shear_lipschitz (h : ℝ → ℝ) {C : ℝ≥0} (hh : LipschitzWith C h) :
    LipschitzWith (2 + C) (fun z : ℂ => (⟨z.re, z.im + h z.re⟩ : ℂ)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Complex.dist_eq, Complex.dist_eq]
  have hre := Complex.abs_re_le_norm (z - w)
  have him := Complex.abs_im_le_norm (z - w)
  have hl := hh.dist_le_mul z.re w.re
  rw [Real.dist_eq, Real.dist_eq] at hl
  simp only [Complex.sub_re, Complex.sub_im] at hre him
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  have : |z.im + h z.re - (w.im + h w.re)| ≤ |z.im - w.im| + |h z.re - h w.re| := by
    rw [show z.im + h z.re - (w.im + h w.re) = (z.im - w.im) + (h z.re - h w.re) by ring]
    exact abs_add _ _
  have hC : (C : ℝ) * |z.re - w.re| ≤ C * ‖z - w‖ := mul_le_mul_of_nonneg_left hre C.2
  push_cast
  nlinarith

theorem dimH_graph_shear (f g : ℝ → ℝ) {C : ℝ≥0} (hg : LipschitzWith C g) (J : Set ℝ) :
    dimH ((fun x : ℝ => (⟨x, f x + g x⟩ : ℂ)) '' J) = dimH ((fun x : ℝ => (⟨x, f x⟩ : ℂ)) '' J) := by
  have e1 : (fun z : ℂ => (⟨z.re, z.im + g z.re⟩ : ℂ)) '' ((fun x : ℝ => (⟨x, f x⟩ : ℂ)) '' J) =
      (fun x : ℝ => (⟨x, f x + g x⟩ : ℂ)) '' J := by
    rw [image_image]
  have e2 : (fun z : ℂ => (⟨z.re, z.im + (-g) z.re⟩ : ℂ)) '' ((fun x : ℝ => (⟨x, f x + g x⟩ : ℂ)) '' J) =
      (fun x : ℝ => (⟨x, f x⟩ : ℂ)) '' J := by
    rw [image_image]; simp
  apply le_antisymm
  · rw [← e1]; exact (shear_lipschitz g hg).dimH_image_le _
  · rw [← e2]; exact (shear_lipschitz (-g) hg.neg).dimH_image_le _

/-! ### Changing the phase on a sparse set -/

open Classical in
/-- The phase `V`, shifted by `a` at the indices `n_k`, with prescribed values on `P`. -/
def modPhase (V : ℕ → ℝ) (a : ℝ) (n : ℕ → ℕ) (P : Finset ℕ) (θ0 : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ∈ P then θ0 m else if m ∈ Set.range n then V m + a else V m

theorem modPhase_series {ψ : ℝ → ℝ} (hψ : Polygonal ψ) {b lam : ℝ} (hl : 0 < lam) (h1 : lam < 1)
    (V : ℕ → ℝ) (a : ℝ) {n : ℕ → ℕ} (hn : StrictMono n) (P : Finset ℕ) (θ0 : ℕ → ℝ)
    (hdisj : ∀ k, n k ∉ P) (x : ℝ) :
    polySeries ψ b lam (modPhase V a n P θ0) x =
      polySeries ψ b lam V x + sparseSeries (fun t => ψ (t + a) - ψ t) b lam n (fun k => V (n k)) x +
        ∑ m ∈ P, lam ^ m * (ψ (θ0 m + b ^ m * x) - ψ (V m + b ^ m * x)) := by
  classical
  obtain ⟨M, bdd⟩ := hψ.bounded
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bdd 0)
  set G : ℕ → ℝ := fun m => lam ^ m * (ψ (V m + b ^ m * x + a) - ψ (V m + b ^ m * x))
  set f : ℕ → ℝ := fun m => lam ^ m * ψ (V m + b ^ m * x)
  set g : ℕ → ℝ := (Set.range n).indicator G
  set h : ℕ → ℝ := fun m => if m ∈ P then lam ^ m * (ψ (θ0 m + b ^ m * x) - ψ (V m + b ^ m * x)) else 0
  have term : ∀ m, lam ^ m * ψ (modPhase V a n P θ0 m + b ^ m * x) = f m + g m + h m := by
    intro m
    simp only [modPhase, f, g, h, G]
    by_cases hP : m ∈ P
    · have hr : m ∉ Set.range n := by rintro ⟨k, rfl⟩; exact hdisj k hP
      rw [if_pos hP, Set.indicator_of_not_mem hr, if_pos hP]; ring
    · rw [if_neg hP, if_neg hP]
      by_cases hr : m ∈ Set.range n
      · rw [if_pos hr, Set.indicator_of_mem hr]; ring_nf
      · rw [if_neg hr, Set.indicator_of_not_mem hr]; ring
  have geo := summable_geometric_of_lt_one hl.le h1
  have sf : Summable f := (geo.mul_left M).of_norm_bounded _ (fun m => by
    simp only [f, norm_mul, Real.norm_of_nonneg (pow_pos hl _).le]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (bdd _) (pow_pos hl _).le)
  have sG : Summable G := (geo.mul_left (2 * M)).of_norm_bounded _ (fun m => by
    simp only [G, norm_mul, Real.norm_of_nonneg (pow_pos hl _).le]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (pow_pos hl _).le
    linarith [bdd (V m + b ^ m * x + a), bdd (V m + b ^ m * x)])
  have sg : Summable g := sG.indicator _
  have sh : Summable h := summable_of_ne_finset_zero (s := P) (fun m hm => by simp [h, hm])
  unfold polySeries
  rw [tsum_congr term, (sf.add sg).tsum_add sh, sf.tsum_add sg]
  congr 1
  · congr 1
    unfold sparseSeries
    rw [← hn.injective.tsum_eq (f := g) (fun m hm =>
      by_contra fun hr => hm (Set.indicator_of_not_mem hr _))]
    apply tsum_congr; intro k
    simp only [g, Set.indicator_of_mem (Set.mem_range_self k), G]
  · rw [tsum_eq_sum (s := P) (fun m hm => by simp [h, hm])]
    apply Finset.sum_congr rfl; intro m hm; simp [h, hm]

/-! ### Exponent sequences -/

/-- Exponents with ratio tending to `R ≥ 1`. -/
def seqR (N0 : ℕ) (R : ℝ) (k : ℕ) : ℕ := N0 + k * k + ⌊R ^ k⌋₊

/-- Exponents with ratio tending to infinity. -/
def seqInf (N0 : ℕ) (k : ℕ) : ℕ := N0 + 2 ^ (k * k)

theorem seqR_strictMono (N0 : ℕ) {R : ℝ} (hR : 1 ≤ R) : StrictMono (seqR N0 R) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have : ⌊R ^ k⌋₊ ≤ ⌊R ^ (k+1)⌋₊ := Nat.floor_mono (pow_le_pow_right₀ hR (Nat.le_succ k))
  simp only [seqR]; nlinarith

theorem seqR_gaps (N0 : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    Tendsto (fun k => seqR N0 R (k+1) - seqR N0 R k) atTop atTop := by
  apply tendsto_atTop_mono (f := fun k => k) _ tendsto_id
  intro k
  have : ⌊R ^ k⌋₊ ≤ ⌊R ^ (k+1)⌋₊ := Nat.floor_mono (pow_le_pow_right₀ hR (Nat.le_succ k))
  simp only [seqR]
  have : k * k + k ≤ (k+1) * (k+1) := by nlinarith
  omega

theorem seqR_ge (N0 : ℕ) (R : ℝ) (k : ℕ) : N0 ≤ seqR N0 R k := by simp [seqR]; omega

theorem seqR_ratio_one (N0 : ℕ) :
    Tendsto (fun k => (seqR N0 1 (k+1) : ℝ) / seqR N0 1 k) atTop (𝓝 1) := by
  have e : ∀ k, (seqR N0 1 k : ℝ) = N0 + k * k + 1 := by
    intro k; simp [seqR]
  have key : Tendsto (fun k : ℕ => (2 * (k:ℝ) + 1) / (N0 + k * k + 1)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => by positivity) (g := fun k : ℕ => 4 / ((k:ℝ) + 1))
    · intro k
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0:ℝ) ≤ k := Nat.cast_nonneg _
      have : (0:ℝ) ≤ N0 := Nat.cast_nonneg _
      nlinarith [sq_nonneg ((k:ℝ) - 1)]
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 4
  have : (fun k => (seqR N0 1 (k+1) : ℝ) / seqR N0 1 k) =
      fun k : ℕ => 1 + (2 * (k:ℝ) + 1) / (N0 + k * k + 1) := by
    funext k; rw [e, e]; push_cast; field_simp; ring
  rw [this]; simpa using (tendsto_const_nhds (x := (1:ℝ))).add key

theorem seqR_ratio (N0 : ℕ) {R : ℝ} (hR : 1 < R) :
    Tendsto (fun k => (seqR N0 R (k+1) : ℝ) / seqR N0 R k) atTop (𝓝 R) := by
  have R0 : 0 < R := zero_lt_one.trans hR
  -- `seqR N0 R k / R^k → 1`
  have norm : Tendsto (fun k : ℕ => (seqR N0 R k : ℝ) / R ^ k) atTop (𝓝 1) := by
    have e : ∀ k : ℕ, (seqR N0 R k : ℝ) / R ^ k =
        (N0:ℝ) / R ^ k + (k:ℝ) ^ 2 / R ^ k + (⌊R ^ k⌋₊ : ℝ) / R ^ k := by
      intro k; simp only [seqR]; push_cast; rw [add_div, add_div]; ring
    simp_rw [e]
    have t1 : Tendsto (fun k : ℕ => (N0:ℝ) / R ^ k) atTop (𝓝 0) :=
      (tendsto_pow_atTop_atTop_of_one_lt hR).const_div_atTop _
    have t2 : Tendsto (fun k : ℕ => (k:ℝ) ^ 2 / R ^ k) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 2 hR
    have t3 : Tendsto (fun k : ℕ => (⌊R ^ k⌋₊ : ℝ) / R ^ k) atTop (𝓝 1) :=
      tendsto_nat_floor_div_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hR)
    simpa using (t1.add t2).add t3
  have pos : ∀ᶠ k : ℕ in atTop, (seqR N0 R k : ℝ) ≠ 0 := .of_forall fun k => by
    have : 0 < seqR N0 R k := by
      have : 1 ≤ ⌊R ^ k⌋₊ := Nat.le_floor (by push_cast; exact one_le_pow₀ hR.le)
      simp only [seqR]; omega
    exact_mod_cast this.ne'
  have eq : ∀ k, (seqR N0 R (k+1) : ℝ) / seqR N0 R k =
      ((seqR N0 R (k+1) : ℝ) / R ^ (k+1)) * R / ((seqR N0 R k : ℝ) / R ^ k) := by
    intro k
    have : (R:ℝ) ^ k ≠ 0 := (pow_pos R0 k).ne'
    have hs : (seqR N0 R k : ℝ) ≠ 0 := by
      have : 0 < seqR N0 R k := by
        have : 1 ≤ ⌊R ^ k⌋₊ := Nat.le_floor (by push_cast; exact one_le_pow₀ hR.le)
        simp only [seqR]; omega
      exact_mod_cast this.ne'
    rw [pow_succ]; field_simp; ring
  simp_rw [eq]
  have := ((norm.comp (tendsto_add_atTop_nat 1)).mul_const R).div norm one_ne_zero
  simpa using this

theorem seqInf_strictMono (N0 : ℕ) : StrictMono (seqInf N0) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [seqInf]
  have : 2 ^ (k * k) < 2 ^ ((k+1) * (k+1)) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  omega

theorem seqInf_gaps (N0 : ℕ) : Tendsto (fun k => seqInf N0 (k+1) - seqInf N0 k) atTop atTop := by
  apply tendsto_atTop_mono (f := fun k => k) _ tendsto_id
  intro k
  simp only [seqInf]
  have h1 : 2 ^ (k * k) * 2 ≤ 2 ^ ((k+1) * (k+1)) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : k < 2 ^ (k * k) := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  generalize 2 ^ (k * k) = A at h1 h2 ⊢
  generalize 2 ^ ((k+1) * (k+1)) = B at h1 h2 ⊢
  omega

theorem seqInf_ge (N0 k : ℕ) : N0 ≤ seqInf N0 k := by simp [seqInf]

theorem seqInf_ratio (N0 : ℕ) :
    Tendsto (fun k => (seqInf N0 (k+1) : ℝ) / seqInf N0 k) atTop atTop := by
  have low : ∀ k : ℕ, (2:ℝ) ^ (2 * k + 1) / (N0 + 1) ≤ (seqInf N0 (k+1) : ℝ) / seqInf N0 k := by
    intro k
    simp only [seqInf]; push_cast
    have p0 : (0:ℝ) < 2 ^ (k * k) := by positivity
    have pk : (1:ℝ) ≤ 2 ^ (k * k) := one_le_pow₀ (by norm_num)
    have e : (2:ℝ) ^ ((k+1) * (k+1)) = 2 ^ (k * k) * 2 ^ (2 * k + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [div_le_div_iff₀ (by positivity) (by positivity), e]
    have : (N0:ℝ) + 2 ^ (k * k) ≤ (N0 + 1) * 2 ^ (k * k) := by
      have : (0:ℝ) ≤ N0 := Nat.cast_nonneg _
      nlinarith
    have q0 : (0:ℝ) ≤ 2 ^ (2 * k + 1) := by positivity
    have : (2:ℝ) ^ (2 * k + 1) * (N0 + 2 ^ (k * k)) ≤ 2 ^ (2 * k + 1) * ((N0 + 1) * 2 ^ (k * k)) :=
      mul_le_mul_of_nonneg_left this q0
    have h0 : (0:ℝ) ≤ N0 := Nat.cast_nonneg _
    nlinarith
  refine tendsto_atTop_mono low ?_
  have : Tendsto (fun k : ℕ => (2:ℝ) ^ (2 * k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_atTop_mono (fun k => show id k ≤ 2 * k + 1 by simp only [id]; omega) tendsto_id)
  exact this.atTop_div_const (by positivity)

end Takagi
