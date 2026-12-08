import Takagi.PhaseSpectrum
import Takagi.Prof.PLBasic

/-! # Polygonal profiles as normalized piecewise affine profiles

A nonconstant polygonal profile `ψ` becomes, after an affine change
`ψ ↦ aψ + c` with `a > 0`, a normalized piecewise affine profile in the sense
of `PLProfile`: `1`-periodic, `1`-Lipschitz, with values in `[0, 1/2]`,
finitely many knots per period, a measurable periodic right slope, and two
different slopes. -/

noncomputable section

namespace Takagi
open Set

/-- Strict monotonicity of a finite chain from its successive steps. -/
theorem lt_of_succ_chain {P : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, P i < P (i+1)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ n) : P i < P j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hl | he
    · exact (ih hl (by omega)).trans (h j (by omega))
    · subst he; exact h i (by omega)

theorem le_of_succ_chain {P : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, P i < P (i+1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : P i ≤ P j := by
  rcases hij.lt_or_eq with hl | he
  · exact (lt_of_succ_chain h hl hj).le
  · rw [he]

/-- Every point of the period lies in exactly one piece. -/
theorem exists_piece_index {P : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, P i < P (i+1)) {y : ℝ}
    (h0 : P 0 ≤ y) (hn : y < P n) : ∃ i < n, P i ≤ y ∧ y < P (i+1) := by
  classical
  have ex : ∃ j, y < P (j+1) ∧ j < n := by
    have n0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h' | h'
      · subst h'; linarith
      · exact h'
    exact ⟨n-1, by rwa [Nat.sub_add_cancel n0], by omega⟩
  let j := Nat.find ex
  have hj := Nat.find_spec ex
  refine ⟨j, hj.2, ?_, hj.1⟩
  rcases Nat.eq_zero_or_pos j with hz | hpos
  · rw [hz]; exact h0
  · have hm := Nat.find_min ex (show j - 1 < j by omega)
    have e : j - 1 + 1 = j := Nat.sub_add_cancel hpos
    rw [e] at hm
    have jn : j - 1 < n := by have := hj.2; omega
    exact not_lt.1 fun hlt => hm ⟨hlt, jn⟩

theorem piece_index_unique {P : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, P i < P (i+1)) {y : ℝ} {i j : ℕ}
    (hi : i < n) (hj : j < n) (hyi : P i ≤ y ∧ y < P (i+1)) (hyj : P j ≤ y ∧ y < P (j+1)) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := le_of_succ_chain h (show i+1 ≤ j by omega) hj.le
    linarith [hyi.2, hyj.1]
  · have := le_of_succ_chain h (show j+1 ≤ i by omega) hi.le
    linarith [hyj.2, hyi.1]

namespace PolyPL

variable {ψ : ℝ → ℝ} {n : ℕ} {P S C : ℕ → ℝ}

/-- The representative of `x` in the period `[P 0, P 0 + 1)`. -/
def red (p0 x : ℝ) : ℝ := p0 + Int.fract (x - p0)

theorem red_add_floor (p0 x : ℝ) : x = red p0 x + ⌊x - p0⌋ := by
  have := Int.floor_add_fract (x - p0)
  simp only [red]; linarith

theorem red_mem (p0 x : ℝ) : p0 ≤ red p0 x ∧ red p0 x < p0 + 1 :=
  ⟨by simp only [red]; linarith [Int.fract_nonneg (x - p0)],
   by simp only [red]; linarith [Int.fract_lt_one (x - p0)]⟩

theorem red_add_one (p0 x : ℝ) : red p0 (x+1) = red p0 x := by
  simp only [red, show x + 1 - p0 = (x - p0) + 1 by ring, Int.fract_add_one]

theorem measurable_red (p0 : ℝ) : Measurable (red p0) :=
  measurable_const.add (measurable_fract.comp (measurable_id.sub_const _))

/-- The slope function of the pieces (scaled by `a`). -/
def slopeFn (a : ℝ) (n : ℕ) (P S : ℕ → ℝ) (x : ℝ) : ℝ :=
  a * ∑ i ∈ Finset.range n, if P i ≤ red (P 0) x ∧ red (P 0) x < P (i+1) then S i else 0

theorem measurable_slopeFn (a : ℝ) (n : ℕ) (P S : ℕ → ℝ) : Measurable (slopeFn a n P S) := by
  classical
  have hr := measurable_red (P 0)
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  exact Measurable.ite ((measurableSet_le measurable_const hr).inter (measurableSet_lt hr measurable_const))
    measurable_const measurable_const

theorem slopeFn_add_one (a : ℝ) (n : ℕ) (P S : ℕ → ℝ) (x : ℝ) :
    slopeFn a n P S (x+1) = slopeFn a n P S x := by
  simp only [slopeFn, red_add_one]

/-- The piece containing a point. -/
theorem piece_at (mono : ∀ i < n, P i < P (i+1)) (top : P n = P 0 + 1) (a x : ℝ) :
    ∃ i < n, slopeFn a n P S x = a * S i ∧
      P i + ⌊x - P 0⌋ ≤ x ∧ x < P (i+1) + ⌊x - P 0⌋ := by
  classical
  obtain ⟨m0, m1⟩ := red_mem (P 0) x
  obtain ⟨i, hi, hyi⟩ := exists_piece_index mono m0 (by rw [top]; exact m1)
  have e := red_add_floor (P 0) x
  refine ⟨i, hi, ?_, by linarith [hyi.1], by linarith [hyi.2]⟩
  simp only [slopeFn]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [if_pos hyi]
  · intro j hj hji
    rw [if_neg]
    intro hyj
    exact hji (piece_index_unique mono (Finset.mem_range.1 hj) hi hyj hyi)
  · intro hn; exact absurd (Finset.mem_range.2 hi) hn

end PolyPL

open PolyPL

/-- **Normalization.** A nonconstant polygonal profile is, up to a positive
affine change of values, a normalized piecewise affine profile. -/
theorem Polygonal.exists_PLProfile {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y) :
    ∃ (I : PLProfile) (a c : ℝ), 0 < a ∧ ∀ x, I.fn x = a * ψ x + c := by
  classical
  obtain ⟨n, P, S, C, n0, mono, top, aff⟩ := hψ.pieces_nat
  obtain ⟨K, hK⟩ := hψ.lipschitz
  obtain ⟨M, hM⟩ := hψ.bounded
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set a : ℝ := 1 / ((K:ℝ) + 4*M + 1) with ha
  have den : 0 < (K:ℝ) + 4*M + 1 := by positivity
  have a0 : 0 < a := by rw [ha]; positivity
  have aK : a * K ≤ 1 := by
    rw [ha, div_mul_eq_mul_div, one_mul, div_le_one den]; linarith
  have aM : a * (2*M) ≤ 1/2 := by
    rw [ha, div_mul_eq_mul_div, one_mul, div_le_iff₀ den]; linarith [NNReal.coe_nonneg K]
  let φ : ℝ → ℝ := fun x => a * ψ x + a * M
  have per (x : ℝ) (k : ℤ) : ψ (x - k) = ψ x := by
    have := hψ.periodic.sub_int_mul_eq (n := k) (x := x)
    simpa using this
  -- knots of the form `knot + integer`
  let knot : Fin n → ℝ := fun i => Int.fract (P i)
  have knot_form (i : ℕ) (hi : i ≤ n) (k : ℤ) : ∃ (j : Fin n) (m : ℤ), P i + k = knot j + m := by
    rcases hi.lt_or_eq with hl | he
    · exact ⟨⟨i, hl⟩, ⌊P i⌋ + k, by simp only [knot]; push_cast; linarith [Int.floor_add_fract (P i)]⟩
    · refine ⟨⟨0, n0⟩, ⌊P 0⌋ + 1 + k, ?_⟩
      simp only [knot]; push_cast; rw [he, top]; linarith [Int.floor_add_fract (P 0)]
  -- affine on the lifted piece
  have lifted (i : ℕ) (hi : i < n) (k : ℤ) (z : ℝ) (hz : z ∈ Icc (P i + k) (P (i+1) + k)) :
      ψ z = S i * (z - k) + C i := by
    rw [← per z k]
    exact aff i hi (z - k) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- the increment on a clear interval
  have incr : ∀ x y, (∀ (j : Fin n) (m : ℤ), knot j + m ∉ Ioc (min x y) (max x y)) →
      φ y - φ x = slopeFn a n P S x * (y - x) := by
    intro x y hno
    obtain ⟨i, hi, hs, lo, up⟩ := piece_at (S := S) mono top a x
    set k := ⌊x - P 0⌋
    have yl : P i + k ≤ y := by
      refine not_lt.1 fun hlt => ?_
      obtain ⟨j, m, e⟩ := knot_form i hi.le k
      apply hno j m
      rw [← e, min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨hlt, lo⟩
    have yu : y ≤ P (i+1) + k := by
      refine not_lt.1 fun hlt => ?_
      obtain ⟨j, m, e⟩ := knot_form (i+1) hi k
      apply hno j m
      rw [← e, min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨up, hlt.le⟩
    have ex := lifted i hi k x ⟨lo, up.le⟩
    have ey := lifted i hi k y ⟨yl, yu⟩
    simp only [φ, hs, ex, ey]; ring
  -- affine to the right of every point
  have right (x : ℝ) : ∃ ε > 0, ∀ z ∈ Icc x (x+ε), φ z - φ x = slopeFn a n P S x * (z - x) := by
    obtain ⟨i, hi, hs, lo, up⟩ := piece_at (S := S) mono top a x
    set k := ⌊x - P 0⌋
    refine ⟨P (i+1) + k - x, by linarith, fun z hz => ?_⟩
    have ex := lifted i hi k x ⟨lo, up.le⟩
    have ez := lifted i hi k z ⟨by linarith [hz.1], by linarith [hz.2]⟩
    simp only [φ, hs, ex, ez]; ring
  have slope_of_aff {x δ s c : ℝ} (hδ : 0 < δ) (h : ∀ z ∈ Icc x (x+δ), ψ z = s*z + c) :
      slopeFn a n P S x = a * s := by
    obtain ⟨ε, hε, hr⟩ := right x
    set t := min ε δ
    have t0 : 0 < t := lt_min hε hδ
    have e1 := hr (x+t) ⟨by linarith, by linarith [min_le_left ε δ]⟩
    have e2 := h (x+t) ⟨by linarith, by linarith [min_le_right ε δ]⟩
    have e3 := h x ⟨le_rfl, by linarith⟩
    simp only [φ, e2, e3] at e1
    have : (slopeFn a n P S x - a*s) * t = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  obtain ⟨Pk, δ, sL, cL, sR, cR, hδ, hsl, hL, hR⟩ := hψ.exists_increasing_knot nonconst
  have sl := slope_of_aff (x := Pk - δ) hδ (fun z hz => hL z ⟨hz.1, by linarith [hz.2]⟩)
  have sr := slope_of_aff (x := Pk) hδ hR
  let I : PLProfile :=
    { fn := φ
      periodic := fun x => by simp only [φ, hψ.periodic x]
      lip := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        simp only [φ, Real.dist_eq, NNReal.coe_one, one_mul]
        have h := hK.dist_le_mul x y
        rw [Real.dist_eq, Real.dist_eq] at h
        calc |a * ψ x + a * M - (a * ψ y + a * M)| = a * |ψ x - ψ y| := by
              rw [show a * ψ x + a * M - (a * ψ y + a * M) = a * (ψ x - ψ y) by ring, abs_mul,
                abs_of_pos a0]
          _ ≤ a * (K * |x - y|) := mul_le_mul_of_nonneg_left h a0.le
          _ = (a * K) * |x - y| := by ring
          _ ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right aK (abs_nonneg _)
          _ = |x - y| := one_mul _
      nonneg := fun x => by
        have := hM x; rw [Real.norm_eq_abs] at this
        simp only [φ]; nlinarith [neg_abs_le (ψ x)]
      le_half := fun x => by
        have := hM x; rw [Real.norm_eq_abs] at this
        simp only [φ]; nlinarith [le_abs_self (ψ x)]
      N := n
      knot := knot
      knot_mem := fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      slope := slopeFn a n P S
      measurable_slope := measurable_slopeFn a n P S
      slope_add_one := slopeFn_add_one a n P S
      incr := incr
      slope_ne := ⟨Pk - δ, Pk, by
        rw [sl, sr]; intro h; exact absurd (mul_left_cancel₀ a0.ne' h) hsl.ne⟩ }
  exact ⟨I, a, a * M, a0, fun x => rfl⟩

end Takagi
