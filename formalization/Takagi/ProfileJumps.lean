import Takagi.PolygonalProfile
import Mathlib.NumberTheory.ZetaValues

/-! # Slope jumps of a polygonal profile

The periodic Bernoulli kernel `B(x) = -B₂({x})/2` has `B'' = δ₀ - 1`. Every
polygonal profile is its mean plus a finite combination `∑ cᵢ B(x - aᵢ)` with
`∑ cᵢ = 0`: the knots `aᵢ` and jumps `cᵢ` of its slope. This gives the
absolutely convergent Fourier expansion with coefficients
`-(∑ cᵢ e(-k aᵢ))/(4π²k²)`. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real

/-- The periodic Bernoulli kernel. -/
def bernB (x : ℝ) : ℝ := -(bernoulliFun 2 (Int.fract x)) / 2

theorem bernoulliFun_two (x : ℝ) : bernoulliFun 2 x = x^2 - x + 1/6 := by
  simp [bernoulliFun, Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_one, bernoulli_zero]
  norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_two]
  ring

theorem bernB_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : bernB x = -(x^2 - x + 1/6)/2 := by
  rcases eq_or_lt_of_le hx.2 with e | lt
  · subst e; simp [bernB, bernoulliFun_two]
  · simp [bernB, bernoulliFun_two, Int.fract_eq_self.2 ⟨hx.1, lt⟩]

theorem bernB_of_mem_neg {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 0) : bernB x = -((x+1)^2 - (x+1) + 1/6)/2 := by
  have e : bernB x = bernB (x + 1) := by simp [bernB, Int.fract_add_one]
  rw [e, bernB_of_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩]

theorem bernB_add_int (x : ℝ) (n : ℤ) : bernB (x + n) = bernB x := by
  simp [bernB, Int.fract_add_int]

theorem bernB_periodic : Function.Periodic bernB 1 := fun x => by
  simpa using bernB_add_int x 1

/-- Fourier expansion of the Bernoulli kernel. -/
theorem hasSum_bernB (x : ℝ) :
    HasSum (fun n : ℤ => (-(1 / (4 * π^2 * (n:ℂ)^2))) * fourier n (x : UnitAddCircle)) (bernB x : ℂ) := by
  have hy : Int.fract x ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have H := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) le_rfl hy
  have c : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [Int.fract, AddCircle.coe_sub]; simp
  rw [c] at H
  have e : ((bernB x : ℝ) : ℂ) = (-(1 / (4 * π^2))) * (-(2 * π * I) ^ 2 / (Nat.factorial 2 : ℂ) *
      bernoulliFun 2 (Int.fract x)) := by
    simp only [bernB]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring_nf
    try simp [I_sq]
    try ring
  rw [e]
  convert H.mul_left (-(1 / (4 * π^2) : ℂ)) using 1
  funext n
  by_cases hn : n = 0
  · subst hn; simp
  · field_simp

theorem continuous_bernB : Continuous bernB := by
  have h : Continuous ((fun y => -(bernoulliFun 2 y)/2) ∘ Int.fract) := by
    apply ContinuousOn.comp_fract''
    · exact (((Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).continuous).neg.div_const _).continuousOn
    · simp [bernoulliFun_two]
  exact h

theorem sum_Ioi_jumps {n : ℕ} (s : Fin n → ℝ) (m : Fin n) (hn : 0 < n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => m < i), (s i - s ((finRotate n).symm i)) =
      s ⟨n-1, by omega⟩ - s m := by
  classical
  let t : ℕ → ℝ := fun k => if h : k < n then s ⟨k, h⟩ else 0
  have conv : ∑ i ∈ Finset.univ.filter (fun i : Fin n => m < i), (s i - s ((finRotate n).symm i)) =
      ∑ k ∈ Finset.Ico (m.val+1) n, (t k - t (k-1)) := by
    apply Finset.sum_nbij' (fun i => i.val) (fun k => if h : k < n then ⟨k, h⟩ else m)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Ico]; exact ⟨hi, i.isLt⟩
    · intro k hk; simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hk.2, Fin.lt_def]; omega
    · intro i _; simp
    · intro k hk; simp only [Finset.mem_Ico] at hk; simp [dif_pos hk.2]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have i1 : 1 ≤ i.val := by have := Fin.lt_def.1 hi; omega
      have e : (finRotate n).symm i = ⟨i.val - 1, by omega⟩ := by
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n-1, by omega⟩
        apply (finRotate (n'+1)).injective
        rw [Equiv.apply_symm_apply]
        ext
        rw [coe_finRotate_of_ne_last]
        · simp; omega
        · intro h; rw [Fin.ext_iff] at h; simp at h; omega
      simp only [t, dif_pos i.isLt, e, dif_pos (show i.val - 1 < n by omega)]
  rw [conv]
  have tel : ∀ N, m.val + 1 ≤ N → N ≤ n → ∑ k ∈ Finset.Ico (m.val+1) N, (t k - t (k-1)) = t (N-1) - t m.val := by
    intro N h1 h2
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_lt_of_le h1 with e | lt
      · rw [← e]; simp
      · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]; ring
  rw [tel n (by omega) le_rfl]
  simp [t, dif_pos (show n-1 < n by omega), dif_pos m.isLt]

/-- **Slope-jump representation of a polygonal profile.** -/
theorem Polygonal.bern_repr {ψ : ℝ → ℝ} (hψ : Polygonal ψ) :
    ∃ (n : ℕ) (a c : Fin n → ℝ) (m : ℝ), ∑ i, c i = 0 ∧ ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i) := by
  classical
  obtain ⟨n, p, mono, top, aff⟩ := hψ.pieces
  choose s e hse using aff
  have n1 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exfalso; have := top; simp at this
    · exact h
  let a (i : Fin n) : ℝ := p i.castSucc
  let c (i : Fin n) : ℝ := s i - s ((finRotate n).symm i)
  have csum : ∑ i, c i = 0 := by
    simp only [c, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate n).symm s, sub_self]
  let G (x : ℝ) := ∑ i, c i * bernB (x - a i)
  let d (x : ℝ) := ψ x - G x
  let κ := s ⟨n-1, by omega⟩ - ∑ i, c i * a i
  -- d is affine with slope κ on each piece
  have piece (m : Fin n) : ∃ e', ∀ x ∈ Icc (p m.castSucc) (p m.succ), d x = κ * x + e' := by
    have span (i : Fin n) : p 0 ≤ a i ∧ a i ≤ p 0 + 1 := by
      constructor
      · exact mono.monotone (Fin.zero_le _)
      · rw [← top]; exact mono.monotone (Fin.le_last _)
    let K (i : Fin n) : ℝ := if i ≤ m then -(a i^2 + a i + 1/6)/2 else
      -((1 - a i)^2 - (1 - a i) + 1/6)/2 + (a i - 1) * 0
    refine ⟨e m - ∑ i, c i * (if i ≤ m then -((a i)^2 + a i + 1/6)/2 else -((a i - 1)^2 + (a i - 1) + 1/6)/2), ?_⟩
    intro x hx
    have lo : p m.castSucc ≤ x := hx.1
    have hi : x ≤ p m.succ := hx.2
    have each (i : Fin n) : bernB (x - a i) = -x^2/2 + x * (a i + 1/2 - (if i ≤ m then 0 else 1)) +
        (if i ≤ m then -((a i)^2 + a i + 1/6)/2 else -((a i - 1)^2 + (a i - 1) + 1/6)/2) := by
      by_cases h : i ≤ m
      · have hm : a i ≤ x := (mono.monotone (Fin.castSucc_le_castSucc_iff.2 h)).trans lo
        have hm2 : x - a i ≤ 1 := by
          have : p m.succ ≤ p 0 + 1 := by rw [← top]; exact mono.monotone (Fin.le_last _)
          linarith [(span i).1]
        rw [bernB_of_mem ⟨by linarith, hm2⟩, if_pos h, if_pos h]; ring
      · push_neg at h
        have hm : x ≤ a i := hi.trans (mono.monotone (by
          rw [Fin.le_def, Fin.val_succ, Fin.coe_castSucc]; exact Fin.lt_def.1 h))
        have hm2 : -1 ≤ x - a i := by
          have : p 0 ≤ p m.castSucc := mono.monotone (Fin.zero_le _)
          have := (span i).2
          linarith
        rw [bernB_of_mem_neg ⟨hm2, by linarith⟩, if_neg (not_le.2 h), if_neg (not_le.2 h)]; ring
    have jumps := sum_Ioi_jumps s m n1
    have split : ∑ i, c i * (if i ≤ m then (0:ℝ) else 1) = s ⟨n-1, by omega⟩ - s m := by
      rw [← jumps, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => m < i)]
      have z : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ m < i), c i * (if i ≤ m then (0:ℝ) else 1) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        simp [hi]
      rw [z, add_zero]
      apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [c, not_le.2 hi]
    let ind (i : Fin n) : ℝ := if i ≤ m then 0 else 1
    let Kc (i : Fin n) : ℝ := if i ≤ m then -((a i)^2 + a i + 1/6)/2 else -((a i - 1)^2 + (a i - 1) + 1/6)/2
    have Gx : G x = ∑ i, (c i * (-x^2/2) + x * (c i * a i) + x * ((1/2) * c i) - x * (c i * ind i) +
        c i * Kc i) := by
      simp only [G, each]; apply Finset.sum_congr rfl; intro i _; simp only [ind, Kc]; ring
    have Gx' : G x = (∑ i, c i) * (-x^2/2) + x * (∑ i, c i * a i) + x * ((1/2) * ∑ i, c i) -
        x * (∑ i, c i * ind i) + ∑ i, c i * Kc i := by
      rw [Gx]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have ψx := hse m x hx
    have split' : ∑ i, c i * ind i = s ⟨n-1, by omega⟩ - s m := split
    simp only [d]
    rw [Gx', csum, split', ψx]
    simp only [κ, Kc]; ring
  choose e' he' using piece
  -- glue the pieces
  have upto (k : ℕ) (hk : k ≤ n) : ∀ x ∈ Icc (p 0) (p ⟨k, by omega⟩), d x = κ * x + e' ⟨0, n1⟩ := by
    induction k with
    | zero =>
      intro x hx
      have e0 : (⟨0, by omega⟩ : Fin (n+1)) = 0 := rfl
      rw [e0, Icc_self, mem_singleton_iff] at hx
      subst hx
      exact he' ⟨0, n1⟩ _ ⟨le_rfl, mono.monotone (Fin.zero_le _)⟩
    | succ k ih =>
      intro x hx
      have c1 : (⟨k, by omega⟩ : Fin n).castSucc = (⟨k, by omega⟩ : Fin (n+1)) := rfl
      have c2 : (⟨k, by omega⟩ : Fin n).succ = (⟨k+1, by omega⟩ : Fin (n+1)) := rfl
      rcases le_total x (p ⟨k, by omega⟩) with h | h
      · exact ih (by omega) x ⟨hx.1, h⟩
      · have hp := he' ⟨k, by omega⟩ x ⟨by rw [c1]; exact h, by rw [c2]; exact hx.2⟩
        have at_k := he' ⟨k, by omega⟩ (p ⟨k, by omega⟩) ⟨by rw [c1], by
          rw [c2]; exact mono.monotone (by simp [Fin.le_def])⟩
        have at_k' := ih (by omega) (p ⟨k, by omega⟩) ⟨mono.monotone (Fin.zero_le _), le_rfl⟩
        rw [hp]; linarith
  have period : ∀ x ∈ Icc (p 0) (p 0 + 1), d x = κ * x + e' ⟨0, n1⟩ := by
    have h := upto n le_rfl
    have e : (⟨n, by omega⟩ : Fin (n+1)) = Fin.last n := rfl
    rwa [e, top] at h
  have dper (x : ℝ) : d (x + 1) = d x := by
    simp only [d, G, hψ.periodic x]
    congr 1; apply Finset.sum_congr rfl; intro i _
    rw [show x + 1 - a i = (x - a i) + 1 by ring, bernB_periodic]
  have κ0 : κ = 0 := by
    have h1 := period (p 0 + 1) ⟨by linarith, le_rfl⟩
    have h0 := period (p 0) ⟨le_rfl, by linarith⟩
    rw [dper] at h1
    linarith
  refine ⟨n, a, c, e' ⟨0, n1⟩, csum, fun x => ?_⟩
  have dx : d x = e' ⟨0, n1⟩ := by
    let k : ℤ := ⌊x - p 0⌋
    have hy : x - k ∈ Icc (p 0) (p 0 + 1) := by
      constructor
      · linarith [Int.floor_le (x - p 0)]
      · linarith [Int.lt_floor_add_one (x - p 0)]
    have dk : ∀ m : ℕ, ∀ y, d (y + m) = d y := by
      intro m; induction m with
      | zero => simp
      | succ m ih => intro y; rw [Nat.cast_succ, ← add_assoc, dper, ih]
    have dz : d x = d (x - k) := by
      rcases le_or_lt 0 k with h | h
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
        have := dk m (x - k); rw [hm] at this ⊢; push_cast at this ⊢; rw [← this]; ring_nf
      · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h.le
        have := dk m x; rw [hm]; push_cast; rw [sub_neg_eq_add, this]
    rw [dz, period _ hy, κ0, zero_mul, zero_add]
  have : ψ x = d x + G x := by simp only [d]; ring
  rw [this, dx]

end Takagi
