import Takagi.AffineSystem
import Takagi.ExceptionalPairs

/-! # A periodic cancelling phase (§8)

Bounded solutions of the jump equation are encoded as bi-infinite paths of an affine
transition system on a torus: a state lists the atoms of `ηⱼ` (positions and labelled
weights), and an edge is the jump equation at one time, written as a partition of all
the atoms involved into blocks of equal positions with vanishing coefficient sums.
By `AffSys.exists_periodic` a periodic path exists; it is a periodic bounded solution,
hence a periodic cancelling phase. -/

noncomputable section
namespace Takagi
open Set Filter Finset
open scoped Topology

set_option linter.unusedSectionVars false

/-! ### Bounded solutions satisfy the Fourier conditions -/

section converse
variable {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : Nat.Coprime u v) {τ : ℝ} (hτ : 1 < τ)
  {ν η : ℤ → PhaseCircle → ℝ}

include hu hv cop hτ in
/-- **Bounded solutions of the jump equation satisfy the Fourier conditions.** -/
theorem fourierCond_of_jump (hν : ∀ j, IsAtomic (ν j)) {B : ℝ} (hB : ∀ j, tv (ν j) ≤ B)
    (hη : ∀ j, IsAtomic (η j)) {C : ℝ} (hC : ∀ j, tv (η j) ≤ C) (jump : JumpEq u v τ ν η) :
    FourierCond u v 1 τ ν := by
  intro j k hk
  have u0 : (u:ℤ) ≠ 0 := by exact_mod_cast hu.ne'
  have v0 : (v:ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  have τ0 : τ ≠ 0 := by linarith
  have fν : ∀ i m, fhat (ν i) m = (if (v:ℤ) ∣ m then fhat (η i) (m / v) else 0) -
      (τ:ℂ) * (if (u:ℤ) ∣ m then fhat (η (i+1)) (m / u) else 0) := by
    intro i m
    have e : ν i = liftN v (η i) - τ • liftN u (η (i+1)) := by
      funext x; simp only [jump i x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, liftN]; ring
    rw [e, fhat_sub (isAtomic_liftN hv (hη i)) ((isAtomic_liftN hu (hη (i+1))).smul τ), fhat_smul,
      fhat_liftN hv (hη i), fhat_liftN hu (hη (i+1))]
  set f : ℕ → ℂ := fun ℓ => if (v:ℤ)^ℓ ∣ k then (((τ⁻¹)^ℓ : ℝ) : ℂ) *
    fhat (ν (j - 1 * ℓ)) ((u:ℤ)^ℓ * (k / (v:ℤ)^ℓ)) else 0 with hf
  set Aseq : ℕ → ℂ := fun ℓ => if (v:ℤ)^(ℓ+1) ∣ k then (((τ⁻¹)^ℓ : ℝ) : ℂ) *
    fhat (η (j - ℓ)) ((u:ℤ)^ℓ * (k / (v:ℤ)^(ℓ+1))) else 0 with hA
  have cpv : ∀ n : ℕ, IsCoprime ((v:ℤ)) ((u:ℤ)^n) := fun n =>
    (Nat.isCoprime_iff_coprime.2 cop.symm).pow_right
  have term0 : f 0 = Aseq 0 := by
    simp only [hf, hA, pow_zero, one_dvd, if_true, Nat.cast_zero, mul_zero, sub_zero, one_mul,
      Int.ediv_one, zero_add, pow_one, Complex.ofReal_one]
    rw [fν, if_neg hk, mul_zero, sub_zero]
  have termS : ∀ n : ℕ, f (n+1) = Aseq (n+1) - Aseq n := by
    intro n
    by_cases hd : (v:ℤ)^(n+1) ∣ k
    · obtain ⟨k', rfl⟩ := hd
      have e1 : (v:ℤ)^(n+1) * k' / (v:ℤ)^(n+1) = k' := Int.mul_ediv_cancel_left _ (pow_ne_zero _ v0)
      have hdiv : (v:ℤ)^(n+2) ∣ (v:ℤ)^(n+1) * k' ↔ (v:ℤ) ∣ k' := by
        rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ v0)]
      have hdiv2 : (v:ℤ) ∣ (u:ℤ)^(n+1) * k' ↔ (v:ℤ) ∣ k' :=
        ⟨fun h => (cpv (n+1)).dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
      have hu1 : (u:ℤ) ∣ (u:ℤ)^(n+1) * k' := dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero n)) _
      have eu : (u:ℤ)^(n+1) * k' / u = (u:ℤ)^n * k' := by
        rw [pow_succ, mul_comm ((u:ℤ)^n) u, mul_assoc, Int.mul_ediv_cancel_left _ u0]
      simp only [hf, hA, e1, hdiv, dvd_mul_right, if_true]
      rw [fν, if_pos hu1, eu]
      simp only [hdiv2]
      have e2 : j - 1 * ((n + 1 : ℕ) : ℤ) + 1 = j - n := by push_cast; ring
      have e3 : j - 1 * ((n + 1 : ℕ) : ℤ) = j - ((n+1 : ℕ) : ℤ) := by ring
      rw [e2, e3]
      by_cases hk' : (v:ℤ) ∣ k'
      · obtain ⟨k'', rfl⟩ := hk'
        have e4 : (u:ℤ)^(n+1) * ((v:ℤ) * k'') / v = (u:ℤ)^(n+1) * k'' := by
          rw [mul_left_comm, Int.mul_ediv_cancel_left _ v0]
        have e5 : (v:ℤ)^(n+1) * ((v:ℤ) * k'') / (v:ℤ)^(n+1+1) = k'' := by
          rw [show (v:ℤ)^(n+1) * ((v:ℤ) * k'') = (v:ℤ)^(n+1+1) * k'' by ring,
            Int.mul_ediv_cancel_left _ (pow_ne_zero _ v0)]
        rw [if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _), e4, e5]
        push_cast
        have tc : (τ:ℂ) ≠ 0 := by exact_mod_cast τ0
        rw [pow_succ]; field_simp; ring
      · rw [if_neg hk', if_neg hk']
        push_cast
        have tc : (τ:ℂ) ≠ 0 := by exact_mod_cast τ0
        rw [pow_succ]; field_simp; ring
    · have hd2 : ¬ (v:ℤ)^(n+2) ∣ k := fun h => hd ((pow_dvd_pow _ (by omega)).trans h)
      simp only [hf, hA, if_neg hd, if_neg hd2, sub_zero]
  have hpart : ∀ n, ∑ ℓ ∈ range (n+1), f ℓ = Aseq n := by
    intro n; induction n with
    | zero => simp [term0]
    | succ n ih => rw [sum_range_succ, ih, termS]; ring
  have t0 : 0 < τ⁻¹ := inv_pos.2 (zero_lt_one.trans hτ)
  have t1 : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ
  have Alim : Tendsto Aseq atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => (τ⁻¹)^n * C) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1).mul_const C
    refine squeeze_zero_norm (fun n => ?_) hg
    simp only [hA]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg t0.le _)]
      exact mul_le_mul_of_nonneg_left ((norm_fhat_le (hη _) _).trans (hC _)) (pow_nonneg t0.le _)
    · rw [norm_zero]
      have : 0 ≤ C := (tv_nonneg _).trans (hC 0)
      positivity
  have summ : Summable f := by
    have := summable_fourier_terms hu hv hτ hν hB j k
    convert this using 2 with ℓ
    simp only [hf]
    rw [one_mul]
  have h1 := summ.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ ℓ ∈ range (n+1), f ℓ) atTop (𝓝 (∑' ℓ, f ℓ)) :=
    h1.comp (tendsto_add_atTop_nat 1)
  simp only [hpart] at h2
  exact tendsto_nhds_unique h2 Alim

end converse

/-! ### Roots and slots -/

theorem nsmul_div_coe {N : ℕ} (hN : 0 < N) (l : ℕ) :
    N • ((((l:ℝ) / N : ℝ)) : PhaseCircle) = 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨l, by simp⟩

theorem exists_root_div {N : ℕ} (hN : 0 < N) {w : PhaseCircle} (hw : N • w = 0) :
    ∃ l : Fin N, w = ((((l:ℕ):ℝ) / N : ℝ) : PhaseCircle) := by
  obtain ⟨h01, hrep⟩ := unitRep_spec w
  set r := unitRep w
  have hz : (((N:ℝ) * r : ℝ) : PhaseCircle) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hrep, hw]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).1 hz
  simp only [zsmul_eq_mul, mul_one] at hm
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have m0 : 0 ≤ m := by
    have : (0:ℝ) ≤ m := by rw [hm]; exact mul_nonneg N0.le h01.1
    exact_mod_cast this
  have mN : m < N := by
    have : (m:ℝ) < N := by rw [hm]; nlinarith [h01.2]
    exact_mod_cast this
  refine ⟨⟨m.toNat, by omega⟩, ?_⟩
  rw [← hrep]
  congr 1
  simp only [Fin.val_mk]
  rw [show ((m.toNat : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast Int.toNat_of_nonneg m0, hm]
  field_simp

theorem div_coe_injective {N : ℕ} (hN : 0 < N) {l l' : Fin N}
    (h : ((((l:ℕ):ℝ) / N : ℝ) : PhaseCircle) = ((((l':ℕ):ℝ) / N : ℝ) : PhaseCircle)) : l = l' := by
  have h' : (((((l:ℕ):ℝ) - (l':ℕ)) / N : ℝ) : PhaseCircle) = 0 := by
    rw [sub_div, AddCircle.coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).1 h'
  simp only [zsmul_eq_mul, mul_one] at hm
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have e : ((l:ℕ):ℝ) - (l':ℕ) = m * N := by rw [hm]; field_simp
  have hl := l.isLt
  have hl' := l'.isLt
  have hlr : ((l:ℕ):ℝ) < N := by exact_mod_cast hl
  have hlr' : ((l':ℕ):ℝ) < N := by exact_mod_cast hl'
  have p1 : (0:ℝ) ≤ ((l:ℕ):ℝ) := Nat.cast_nonneg _
  have p2 : (0:ℝ) ≤ ((l':ℕ):ℝ) := Nat.cast_nonneg _
  have : m = 0 := by
    have h1 : (m:ℝ) * N < N := by rw [← e]; linarith
    have h2 : -(N:ℝ) < m * N := by rw [← e]; linarith
    have h3 : (m:ℝ) < 1 := by nlinarith
    have h4 : (-1:ℝ) < m := by nlinarith
    have : m < 1 := by exact_mod_cast h3
    have : -1 < m := by exact_mod_cast h4
    omega
  subst this
  apply Fin.ext
  have : ((l:ℕ):ℝ) = (l':ℕ) := by linarith [e, (by simp : ((0:ℤ):ℝ) * N = 0)]
  exact_mod_cast this

/-- Sum over the `N` roots of `N • X = x`. -/
theorem sum_roots {N : ℕ} (hN : 0 < N) {X x : PhaseCircle} (hX : N • X = x) (z : PhaseCircle) (w : ℝ) :
    ∑ l : Fin N, (if X + ((((l:ℕ):ℝ) / N : ℝ) : PhaseCircle) = z then w else 0) =
      if N • z = x then w else 0 := by
  split_ifs with hz
  · have : N • (z - X) = 0 := by rw [nsmul_sub, hz, hX, sub_self]
    obtain ⟨l, hl⟩ := exists_root_div hN this
    have key : ∀ l' : Fin N, (X + ((((l':ℕ):ℝ) / N : ℝ) : PhaseCircle) = z ↔ l' = l) := by
      intro l'
      constructor
      · intro h; apply div_coe_injective hN; rw [← hl, ← h]; abel
      · rintro rfl; rw [← hl]; abel
    simp_rw [key]
    simp
  · apply Finset.sum_eq_zero
    intro l _
    rw [if_neg]
    intro h
    apply hz
    rw [← h, nsmul_add, hX, nsmul_div_coe hN, add_zero]

/-- A finitely supported function with values in a finite set, listed in `N` slots. -/
theorem exists_slots {N : ℕ} {F : Finset PhaseCircle} (hF : F.card ≤ N) {wts : Finset ℝ}
    (h0 : (0:ℝ) ∈ wts) {f : PhaseCircle → ℝ} (hfF : ∀ y, f y ≠ 0 → y ∈ F) (hfw : ∀ y, f y ∈ wts) :
    ∃ x : Fin N → PhaseCircle, ∃ lam : Fin N → wts, ∀ y, f y = ∑ k, if x k = y then (lam k : ℝ) else 0 := by
  classical
  obtain ⟨emb⟩ : Nonempty (F ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hF)
  let x : Fin N → PhaseCircle := fun k => if h : ∃ z : F, emb z = k then (h.choose : F).1 else 0
  let lam : Fin N → wts := fun k =>
    if h : ∃ z : F, emb z = k then ⟨f (h.choose : F).1, hfw _⟩ else ⟨0, h0⟩
  refine ⟨x, lam, fun y => ?_⟩
  let g : Fin N → ℝ := fun k => if x k = y then (lam k : ℝ) else 0
  have hg0 : ∀ k ∉ (Finset.univ.map emb), g k = 0 := by
    intro k hk
    have : ¬ ∃ z : F, emb z = k := fun ⟨z, hz⟩ => hk (Finset.mem_map.2 ⟨z, Finset.mem_univ _, hz⟩)
    have hl : lam k = ⟨0, h0⟩ := dif_neg this
    show (if x k = y then ((lam k : wts) : ℝ) else 0) = 0
    rw [hl]; simp
  have hgz : ∀ z : F, g (emb z) = if z.1 = y then f z.1 else 0 := by
    intro z
    have h : ∃ z' : F, emb z' = emb z := ⟨z, rfl⟩
    have hc : (h.choose : F) = z := emb.injective h.choose_spec
    simp only [g, x, lam, dif_pos h, hc]
  change f y = ∑ k, g k
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hg0 k hk), Finset.sum_map]
  simp_rw [hgz]
  rw [Finset.sum_coe_sort F (fun z => if z = y then f z else 0), Finset.sum_ite_eq']
  split_ifs with hy
  · rfl
  · by_contra hne
    exact hy (hfF y hne)

theorem atomic_slots {N : ℕ} (x : Fin N → PhaseCircle) (w : Fin N → ℝ) :
    IsAtomic (fun y => ∑ k, if x k = y then w k else 0) ∧
      tv (fun y => ∑ k, if x k = y then w k else 0) ≤ ∑ k, |w k| := by
  classical
  set η : PhaseCircle → ℝ := fun y => ∑ k, if x k = y then w k else 0
  have supp : ∀ y ∉ Finset.univ.image x, |η y| = 0 := by
    intro y hy
    have : η y = 0 := Finset.sum_eq_zero fun k _ => by
      rw [if_neg]; intro e; exact hy (Finset.mem_image.2 ⟨k, Finset.mem_univ _, e⟩)
    rw [this, abs_zero]
  have hs : Summable (fun y => |η y|) := summable_of_ne_finset_zero supp
  refine ⟨hs, ?_⟩
  unfold tv
  rw [tsum_eq_sum supp]
  calc ∑ y ∈ Finset.univ.image x, |η y| ≤ ∑ y ∈ Finset.univ.image x, ∑ k, if x k = y then |w k| else 0 := by
        refine Finset.sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    _ = ∑ k, ∑ y ∈ Finset.univ.image x, if x k = y then |w k| else 0 := Finset.sum_comm
    _ = ∑ k, |w k| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)]

/-- Vanishing block sums of a partition by equal positions give the measure identity. -/
theorem sum_pos_eq_zero {P : Type*} [Fintype P] [DecidableEq P] (pos : P → PhaseCircle) (coef : P → ℝ)
    (β : P → P) (hβ : ∀ q, pos q = pos (β q)) (hsum : ∀ r, ∑ q, (if β q = r then coef q else 0) = 0)
    (z : PhaseCircle) : ∑ q, (if pos q = z then coef q else 0) = 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ β]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr : pos r = z
  · have : ∀ q ∈ Finset.univ.filter (fun q => β q = r),
        (if pos q = z then coef q else 0) = coef q := by
      intro q hq
      rw [if_pos]; rw [hβ q, (Finset.mem_filter.1 hq).2, hr]
    rw [Finset.sum_congr rfl this, ← hsum r, Finset.sum_filter]
  · apply Finset.sum_eq_zero
    intro q hq
    rw [if_neg]; rw [hβ q, (Finset.mem_filter.1 hq).2]; exact hr

/-! ### The transition system of the jump equation -/

section encoding

/-- Auxiliary edge variables: the phase and the roots of the two states. -/
abbrev JAux (N : ℕ) := Unit ⊕ Fin N ⊕ Fin N

/-- Atoms of one jump equation: knots, `v`-th roots of the first state, `u`-th roots of the
second state. -/
abbrev JPos (M N u v : ℕ) := Fin M ⊕ (Fin N × Fin v) ⊕ (Fin N × Fin u)

/-- Labels of a state: the weights of its atoms. -/
abbrev JLab (N : ℕ) (wts : Finset ℝ) := Fin N → wts

def thV {N : ℕ} : EVar N (JAux N) := Sum.inr (Sum.inr (Sum.inl ()))
def rXV {N : ℕ} (k : Fin N) : EVar N (JAux N) := Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
def rYV {N : ℕ} (k : Fin N) : EVar N (JAux N) := Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
def xV {N : ℕ} (k : Fin N) : EVar N (JAux N) := Sum.inl k
def yV {N : ℕ} (k : Fin N) : EVar N (JAux N) := Sum.inr (Sum.inl k)

/-- The variable carrying an atom. -/
def jvar {M N u v : ℕ} : JPos M N u v → EVar N (JAux N)
  | Sum.inl _ => thV
  | Sum.inr (Sum.inl (k, _)) => rXV k
  | Sum.inr (Sum.inr (k, _)) => rYV k

/-- Its sign. -/
def jsgn {M N u v : ℕ} : JPos M N u v → ℤ
  | Sum.inl _ => -1
  | Sum.inr _ => 1

/-- Linear part of the position of an atom. -/
noncomputable def jlin {M N u v : ℕ} (q : JPos M N u v) : EVar N (JAux N) → ℤ :=
  fun e => if e = jvar q then jsgn q else 0

/-- Constant part of the position of an atom. -/
def jconst {M N : ℕ} (a : Fin M → ℝ) (u v : ℕ) : JPos M N u v → PhaseCircle
  | Sum.inl i => ((a i : ℝ) : PhaseCircle)
  | Sum.inr (Sum.inl (_, l)) => ((((l:ℕ):ℝ) / v : ℝ) : PhaseCircle)
  | Sum.inr (Sum.inr (_, l)) => ((((l:ℕ):ℝ) / u : ℝ) : PhaseCircle)

/-- Coefficient of an atom in the jump equation. -/
def jcoef {M N u v : ℕ} (c : Fin M → ℝ) (τ : ℝ) {wts : Finset ℝ} (lam lam' : JLab N wts) :
    JPos M N u v → ℝ
  | Sum.inl i => c i
  | Sum.inr (Sum.inl (k, _)) => -((lam k : ℝ)) / v
  | Sum.inr (Sum.inr (k, _)) => τ * (lam' k : ℝ) / u

/-- Position of an atom. -/
def jpos {M N : ℕ} (a : Fin M → ℝ) (u v : ℕ) (e : EVar N (JAux N) → PhaseCircle)
    (q : JPos M N u v) : PhaseCircle :=
  dotT (jlin q) e + jconst a u v q

theorem dotT_jlin {M N u v : ℕ} (q : JPos M N u v) (e : EVar N (JAux N) → PhaseCircle) :
    dotT (jlin q) e = jsgn q • e (jvar q) := by
  unfold dotT jlin
  simp [ite_smul]

/-- Schemes: two labels and a choice of block representatives with vanishing block sums. -/
def JSch {M : ℕ} (c : Fin M → ℝ) (τ : ℝ) (N : ℕ) (wts : Finset ℝ) (u v : ℕ) :=
  {σ : JLab N wts × JLab N wts × (JPos M N u v → JPos M N u v) //
    ∀ r, ∑ q, (if σ.2.2 q = r then jcoef c τ σ.1 σ.2.1 q else 0) = 0}

open Classical in
noncomputable instance {M : ℕ} (c : Fin M → ℝ) (τ : ℝ) (N : ℕ) (wts : Finset ℝ) (u v : ℕ) :
    Fintype (JSch c τ N wts u v) := by unfold JSch; infer_instance

open Classical in
noncomputable instance {M : ℕ} (c : Fin M → ℝ) (τ : ℝ) (N : ℕ) (wts : Finset ℝ) (u v : ℕ) :
    DecidableEq (JSch c τ N wts u v) := by unfold JSch; infer_instance

/-- Root equation for the first state. -/
noncomputable def rootX {N : ℕ} (v : ℕ) (k : Fin N) : EVar N (JAux N) → ℤ :=
  fun e => (if e = rXV k then (v:ℤ) else 0) - (if e = xV k then 1 else 0)

/-- Root equation for the second state. -/
noncomputable def rootY {N : ℕ} (u : ℕ) (k : Fin N) : EVar N (JAux N) → ℤ :=
  fun e => (if e = rYV k then (u:ℤ) else 0) - (if e = yV k then 1 else 0)

/-- The transition system of the jump equation. -/
def jsys {M : ℕ} (a c : Fin M → ℝ) (u v : ℕ) (τ : ℝ) (N : ℕ) (wts : Finset ℝ) :
    AffSys N (JAux N) (JLab N wts) (JSch c τ N wts u v) where
  lab0 σ := σ.1.1
  lab1 σ := σ.1.2.1
  eqs σ := (Finset.univ.image fun k => (rootX v k, (0 : PhaseCircle))) ∪
    (Finset.univ.image fun k => (rootY u k, (0 : PhaseCircle))) ∪
    (Finset.univ.image fun q => (jlin q - jlin (σ.1.2.2 q), jconst a u v (σ.1.2.2 q) - jconst a u v q))

theorem dotT_rootX {N : ℕ} (v : ℕ) (k : Fin N) (e : EVar N (JAux N) → PhaseCircle) :
    dotT (rootX v k) e = v • e (rXV k) - e (xV k) := by
  unfold dotT rootX
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, one_smul, natCast_zsmul]

theorem dotT_rootY {N : ℕ} (u : ℕ) (k : Fin N) (e : EVar N (JAux N) → PhaseCircle) :
    dotT (rootY u k) e = u • e (rYV k) - e (yV k) := by
  unfold dotT rootY
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, one_smul, natCast_zsmul]

theorem dotT_sub_left {ι : Type*} [Fintype ι] (k k' : ι → ℤ) (e : ι → PhaseCircle) :
    dotT (k - k') e = dotT k e - dotT k' e := by
  unfold dotT; simp [sub_smul, Finset.sum_sub_distrib]

theorem mem_jedge {M : ℕ} {a c : Fin M → ℝ} {u v : ℕ} {τ : ℝ} {N : ℕ} {wts : Finset ℝ}
    {σ : JSch c τ N wts u v} {e : EVar N (JAux N) → PhaseCircle} :
    e ∈ affSet ((jsys a c u v τ N wts).eqs σ) ↔ (∀ k, v • e (rXV k) = e (xV k)) ∧
      (∀ k, u • e (rYV k) = e (yV k)) ∧ ∀ q, jpos a u v e q = jpos a u v e (σ.1.2.2 q) := by
  constructor
  · intro h
    refine ⟨fun k => ?_, fun k => ?_, fun q => ?_⟩
    · have := h _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)))
      rw [dotT_rootX] at this; exact sub_eq_zero.1 this
    · have := h _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)))
      rw [dotT_rootY] at this; exact sub_eq_zero.1 this
    · have := h _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩))
      simp only [dotT_sub_left] at this
      unfold jpos
      rw [← sub_eq_zero]
      rw [← sub_eq_zero] at this
      rw [← this]; abel
  · rintro ⟨h1, h2, h3⟩ q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
        rw [dotT_rootX, h1 k, sub_self]
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
        rw [dotT_rootY, h2 k, sub_self]
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq
      simp only [dotT_sub_left]
      have := h3 q
      unfold jpos at this
      rw [← sub_eq_zero]
      rw [← sub_eq_zero] at this
      rw [← this]; abel

/-- The jump equation at one point, as a sum over atoms. -/
theorem jatom_sum {M : ℕ} (a c : Fin M → ℝ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (τ : ℝ) {N : ℕ}
    {wts : Finset ℝ} (lam lam' : JLab N wts) (e : EVar N (JAux N) → PhaseCircle)
    (hX : ∀ k, v • e (rXV k) = e (xV k)) (hY : ∀ k, u • e (rYV k) = e (yV k)) (z : PhaseCircle) :
    ∑ q : JPos M N u v, (if jpos a u v e q = z then jcoef c τ lam lam' q else 0) =
      knotMeasure a c (z + e thV) - (∑ k, if e (xV k) = v • z then (lam k : ℝ) else 0) / v +
        τ * (∑ k, if e (yV k) = u • z then (lam' k : ℝ) else 0) / u := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have p1 : ∀ i, jpos a u v e (Sum.inl i : JPos M N u v) = ((a i : ℝ) : PhaseCircle) - e thV := by
    intro i; simp only [jpos, dotT_jlin, jvar, jsgn, jconst]; rw [neg_one_zsmul]; abel
  have p2 : ∀ k (l : Fin v), jpos a u v e (Sum.inr (Sum.inl (k, l)) : JPos M N u v) =
      e (rXV k) + ((((l:ℕ):ℝ) / v : ℝ) : PhaseCircle) := by
    intro k l; simp [jpos, dotT_jlin, jvar, jsgn, jconst]
  have p3 : ∀ k (l : Fin u), jpos a u v e (Sum.inr (Sum.inr (k, l)) : JPos M N u v) =
      e (rYV k) + ((((l:ℕ):ℝ) / u : ℝ) : PhaseCircle) := by
    intro k l; simp [jpos, dotT_jlin, jvar, jsgn, jconst]
  simp only [p1, p2, p3, jcoef]
  have s1 : ∑ i : Fin M, (if ((a i : ℝ) : PhaseCircle) - e thV = z then c i else 0) =
      knotMeasure a c (z + e thV) := by
    unfold knotMeasure
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (((a i : ℝ) : PhaseCircle) - e thV = z) ↔ (((a i : ℝ) : PhaseCircle) = z + e thV) := by
      constructor <;> intro h
      · rw [← h]; abel
      · rw [h]; abel
    simp only [this]
  have s2 : ∀ k : Fin N, ∑ l : Fin v, (if e (rXV k) + ((((l:ℕ):ℝ) / v : ℝ) : PhaseCircle) = z
      then -((lam k : ℝ)) / v else 0) = if e (xV k) = v • z then -((lam k : ℝ)) / v else 0 := by
    intro k
    rw [sum_roots hv (hX k)]
    simp only [eq_comm]
  have s3 : ∀ k : Fin N, ∑ l : Fin u, (if e (rYV k) + ((((l:ℕ):ℝ) / u : ℝ) : PhaseCircle) = z
      then τ * (lam' k : ℝ) / u else 0) = if e (yV k) = u • z then τ * (lam' k : ℝ) / u else 0 := by
    intro k
    rw [sum_roots hu (hY k)]
    simp only [eq_comm]
  rw [s1, Finset.sum_congr rfl fun k _ => s2 k, Finset.sum_congr rfl fun k _ => s3 k]
  have h2 : (∑ k : Fin N, if e (xV k) = v • z then -((lam k : ℝ)) / v else 0) =
      -((∑ k, if e (xV k) = v • z then (lam k : ℝ) else 0) / v) := by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [neg_div]
  have h3 : (∑ k : Fin N, if e (yV k) = u • z then τ * (lam' k : ℝ) / u else 0) =
      τ * (∑ k, if e (yV k) = u • z then (lam' k : ℝ) else 0) / u := by
    rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [mul_div_assoc]
  rw [h2, h3]; ring

/-- **Paths are bounded solutions.** -/
theorem jump_of_jpath {M : ℕ} {a c : Fin M → ℝ} {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {τ : ℝ} {N : ℕ}
    {wts : Finset ℝ} {s : ℤ → JSch c τ N wts u v} {x : ℤ → Fin N → PhaseCircle}
    {z : ℤ → JAux N → PhaseCircle} (hpath : (jsys a c u v τ N wts).IsPath s x z) :
    JumpEq u v τ (jumpMeas a c (fun j => unitRep (z j (Sum.inl ()))))
      (fun j y => ∑ k, if x j k = y then ((s j).1.1 k : ℝ) else 0) := by
  intro j w
  obtain ⟨hlab, hedge⟩ := hpath j
  obtain ⟨hX, hY, h3⟩ := mem_jedge.1 hedge
  have hid := sum_pos_eq_zero (jpos a u v (evec (x j) (x (j+1)) (z j)))
    (jcoef c τ (s j).1.1 (s j).1.2.1) (s j).1.2.2 h3 (s j).2 w
  rw [jatom_sum a c hu hv τ _ _ _ hX hY w] at hid
  have hlab' : (s j).1.2.1 = (s (j+1)).1.1 := hlab
  simp only [evec, thV, xV, yV, Sum.elim_inl, Sum.elim_inr, hlab'] at hid
  have e1 : jumpMeas a c (fun j => unitRep (z j (Sum.inl ()))) j w = knotMeasure a c (w + z j (Sum.inl ())) := by
    simp only [jumpMeas, transl, (unitRep_spec _).2]
  rw [e1]
  simp only [eq_comm (a := x j _), eq_comm (a := x (j+1) _)] at hid ⊢
  linarith

/-- **Bounded solutions with finitely many atoms and weights are paths.** -/
theorem jpath_of_jump {M : ℕ} {a c : Fin M → ℝ} {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {τ : ℝ} {N : ℕ}
    {wts : Finset ℝ} (h0 : (0:ℝ) ∈ wts) {θ : ℤ → ℝ} {η : ℤ → PhaseCircle → ℝ}
    (jump : JumpEq u v τ (jumpMeas a c θ) η) (cand : ℤ → Finset PhaseCircle)
    (hcard : ∀ j, (cand j).card ≤ N) (hsupp : ∀ j y, η j y ≠ 0 → y ∈ cand j)
    (hwts : ∀ j y, η j y ∈ wts) :
    ∃ s x z, (jsys a c u v τ N wts).IsPath s x z := by
  classical
  choose X Lam hXL using fun j => exists_slots (hcard j) h0 (hsupp j) (hwts j)
  let zz : ℤ → JAux N → PhaseCircle := fun j =>
    Sum.elim (fun _ => ((θ j : ℝ) : PhaseCircle))
      (Sum.elim (fun k => preim v (X j k) ⟨0, hv⟩) (fun k => preim u (X (j+1) k) ⟨0, hu⟩))
  let e : ℤ → EVar N (JAux N) → PhaseCircle := fun j => evec (X j) (X (j+1)) (zz j)
  have hX : ∀ j k, v • e j (rXV k) = e j (xV k) := fun j k => nsmul_preim hv _ _
  have hY : ∀ j k, u • e j (rYV k) = e j (yV k) := fun j k => nsmul_preim hu _ _
  let β : ℤ → JPos M N u v → JPos M N u v := fun j q =>
    @Classical.epsilon _ ⟨q⟩ (fun q' => jpos a u v (e j) q' = jpos a u v (e j) q)
  have hβ : ∀ j q, jpos a u v (e j) (β j q) = jpos a u v (e j) q := fun j q =>
    @Classical.epsilon_spec _ (fun q' => jpos a u v (e j) q' = jpos a u v (e j) q) ⟨q, rfl⟩
  have hβeq : ∀ j q q', jpos a u v (e j) q = jpos a u v (e j) q' → β j q = β j q' := by
    intro j q q' h
    show @Classical.epsilon _ ⟨q⟩ (fun q'' => jpos a u v (e j) q'' = jpos a u v (e j) q) =
      @Classical.epsilon _ ⟨q'⟩ (fun q'' => jpos a u v (e j) q'' = jpos a u v (e j) q')
    rw [h]
  have hid : ∀ j w, ∑ q : JPos M N u v,
      (if jpos a u v (e j) q = w then jcoef c τ (Lam j) (Lam (j+1)) q else 0) = 0 := by
    intro j w
    rw [jatom_sum a c hu hv τ _ _ _ (hX j) (hY j) w]
    simp only [e, evec, thV, xV, yV, Sum.elim_inl, Sum.elim_inr, zz]
    have := jump j w
    simp only [jumpMeas, transl] at this
    rw [hXL j, hXL (j+1)] at this
    simp only [eq_comm (a := X j _), eq_comm (a := X (j+1) _)] at this ⊢
    linarith
  have hsum : ∀ j r, ∑ q : JPos M N u v,
      (if β j q = r then jcoef c τ (Lam j) (Lam (j+1)) q else 0) = 0 := by
    intro j r
    by_cases hr : ∃ q0, β j q0 = r
    · obtain ⟨q0, rfl⟩ := hr
      have key : ∀ q, (β j q = β j q0 ↔ jpos a u v (e j) q = jpos a u v (e j) q0) := fun q =>
        ⟨fun h => by rw [← hβ j q, h, hβ j q0], hβeq j q q0⟩
      simp_rw [key]
      exact hid j _
    · push_neg at hr
      exact Finset.sum_eq_zero fun q _ => by rw [if_neg (hr q)]
  refine ⟨fun j => ⟨(Lam j, Lam (j+1), β j), hsum j⟩, X, zz, fun j => ⟨rfl, ?_⟩⟩
  exact mem_jedge.2 ⟨hX j, hY j, fun q => (hβ j q).symm⟩

/-- Scales of the auxiliary variables. -/
def jscale (v : ℕ) {N : ℕ} : JAux N → ℝ :=
  Sum.elim (fun _ => -(v:ℝ)) (Sum.elim (fun _ => (v:ℝ)) (fun _ => (v:ℝ)))

theorem jscale_ne {v : ℕ} (hv : 0 < v) {N : ℕ} : ∀ i : JAux N, jscale v i ≠ 0 := by
  have : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  rintro (_ | _ | _) <;> simp [jscale, this]

theorem escale_jvar {M N u v : ℕ} (q : JPos M N u v) :
    escale ((u:ℝ)/v) (jscale v (N := N)) (jvar q) = (v:ℝ) * jsgn q := by
  rcases q with i' | ⟨k, l⟩ | ⟨k, l⟩
  · show jscale v (N := N) (Sum.inl ()) = _; simp [jscale, jsgn]
  · show jscale v (N := N) (Sum.inr (Sum.inl k)) = _; simp [jscale, jsgn]
  · show jscale v (N := N) (Sum.inr (Sum.inr k)) = _; simp [jscale, jsgn]

theorem jlin_cast {M N u v : ℕ} (hv : 0 < v) (q : JPos M N u v) (i : EVar N (JAux N)) :
    (jlin q i : ℝ) = (1 / v) * (escale ((u:ℝ)/v) (jscale v (N := N)) (jvar q) *
      (if i = jvar q then 1 else 0)) := by
  have v0 : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [escale_jvar]
  unfold jlin
  by_cases h : i = jvar q
  · rw [if_pos h, if_pos h]; field_simp
  · rw [if_neg h, if_neg h]; simp

theorem jsys_normEq {M : ℕ} (a c : Fin M → ℝ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (τ : ℝ) (N : ℕ)
    (wts : Finset ℝ) :
    ∀ σ, ∀ q ∈ (jsys a c u v τ N wts).eqs σ, NormEq (escale ((u:ℝ)/v) (jscale v (N := N))) q.1 := by
  have v0 : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have u0 : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  intro σ q hq
  rcases Finset.mem_union.1 hq with hq | hq
  · rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      refine ⟨rXV k, xV k, 1, fun i => ?_⟩
      have e1 : escale ((u:ℝ)/v) (jscale v (N := N)) (rXV k) = v := by
        show jscale v (Sum.inr (Sum.inl k)) = _; rfl
      have e2 : escale ((u:ℝ)/v) (jscale v (N := N)) (xV k) = 1 := rfl
      rw [e1, e2]
      show (((if i = rXV k then (v:ℤ) else 0) - (if i = xV k then 1 else 0) : ℤ) : ℝ) = _
      push_cast
      split_ifs <;> ring
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      refine ⟨rYV k, yV k, (u:ℝ)/v, fun i => ?_⟩
      have e1 : escale ((u:ℝ)/v) (jscale v (N := N)) (rYV k) = v := by
        show jscale v (Sum.inr (Sum.inr k)) = _; rfl
      have e2 : escale ((u:ℝ)/v) (jscale v (N := N)) (yV k) = ((u:ℝ)/v)⁻¹ := rfl
      rw [e1, e2]
      show (((if i = rYV k then (u:ℤ) else 0) - (if i = yV k then 1 else 0) : ℤ) : ℝ) = _
      push_cast
      split_ifs with h1 h2 h2 <;>
        first
        | exact absurd (h1.symm.trans h2) (by simp [rYV, yV])
        | (field_simp; done)
        | (field_simp; ring)
  · obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨jvar q', jvar (σ.1.2.2 q'), 1 / v, fun i => ?_⟩
    show (((jlin q' - jlin (σ.1.2.2 q')) i : ℤ) : ℝ) = _
    rw [Pi.sub_apply, Int.cast_sub, jlin_cast hv, jlin_cast hv]
    ring

end encoding

/-! ### The periodic witness -/

/-- **Theorem 8.1 (periodic witness), rational parameters.** -/
theorem periodic_cancelling_rat {ψ : ℝ → ℝ} (hψ : Polygonal ψ)
    {u v : ℕ} (hv : 0 < v) (hvu : v < u) (cop : Nat.Coprime u v) {L : ℝ}
    (hL : ((u:ℝ) / v)⁻¹ < L) (hL1 : L < 1) (ex : Exceptional ψ ((u:ℝ) / v) L) :
    ∃ p : ℕ, 0 < p ∧ ∃ θ : ℤ → ℝ, (∀ j, θ (j + p) = θ j) ∧ Cancelling ψ ((u:ℝ) / v) L θ := by
  classical
  obtain ⟨n, a, c, m, -, repr⟩ := hψ.bern_repr
  obtain ⟨θ, cancel⟩ := ex
  have hu : 0 < u := hv.trans hvu
  have v0 : (0:ℝ) < v := by exact_mod_cast hv
  have u0 : (0:ℝ) < u := by exact_mod_cast hu
  have R1 : (1:ℝ) < (u:ℝ) / v := by rw [one_lt_div v0]; exact_mod_cast hvu
  have L0 : 0 < L := (inv_pos.2 (zero_lt_one.trans R1)).trans hL
  have RP := ratPowData_rat hv hvu cop
  have FC := (cancelling_iff_fourierCond hψ repr R1 hL hL1 RP θ).1 cancel
  set τ : ℝ := L ^ 1 * ((u:ℝ) / v) ^ 2 with hτdef
  set ν := jumpMeas a c θ
  have LR : 1 < L * ((u:ℝ) / v) := by
    have := mul_lt_mul_of_pos_right hL (zero_lt_one.trans R1)
    rwa [inv_mul_cancel₀ (zero_lt_one.trans R1).ne'] at this
  have hτ : 1 < τ := by
    rw [hτdef, pow_one, sq, ← mul_assoc]
    nlinarith
  have hsτ : τ * v / u = L * ((u:ℝ) / v) := by
    rw [hτdef]; field_simp; ring
  have hs : 1 < τ * v / u := by rw [hsτ]; exact LR
  have hν : ∀ j, IsAtomic (ν j) := isAtomic_jumpMeas a c θ
  have hB : ∀ j, tv (ν j) ≤ tv (knotMeasure a c) := fun j => (tv_jumpMeas a c θ j).le
  have FC1 : ∀ j k, ¬ (u:ℤ) ∣ k → ∑' ℓ : ℕ, (if (v:ℤ)^ℓ ∣ k then (((τ⁻¹)^ℓ : ℝ) : ℂ) *
      fhat (ν (j - ℓ)) ((u:ℤ)^ℓ * (k / (v:ℤ)^ℓ)) else 0) = 0 := by
    intro j k hk
    have := FC j k hk
    simpa only [Nat.cast_one, one_mul] using this
  set η := pastSeries u v τ ν
  have jump : JumpEq u v τ ν η := jumpEq_of_measures (jump_of_fourier hu hv hτ hν hB cop FC1)
  have hη : ∀ j, IsAtomic (η j) := isAtomic_pastSeries hu hv hτ hν hB
  have bound : ∀ i y, |η i y| ≤ tv (knotMeasure a c) / (τ - 1) := fun i y =>
    (abs_le_tv (hη i) y).trans (tv_pastSeries_le hu hv hτ hν hB i)
  set A : ℤ → Finset PhaseCircle := fun i => (knotSet a).image (fun z => z - ((θ i : ℝ) : PhaseCircle))
  have hA : ∀ i x, x ∉ A i → ν i x = 0 := by
    intro i x hx
    apply knotMeasure_eq_zero
    intro hk; apply hx
    exact mem_image.2 ⟨_, hk, by simp⟩
  have hM : ∀ i, (A i).card ≤ (knotSet a).card := fun i => card_image_le
  set M := (knotSet a).card
  have u2 : 2 ≤ u := by omega
  have hd : M < u ^ (M + 1) * (u - 1) := by
    have h1 : M < 2 ^ (M + 1) := by have := Nat.lt_two_pow_self (n := M + 1); omega
    have h2 : 2 ^ (M + 1) ≤ u ^ (M + 1) := Nat.pow_le_pow_left u2 _
    have h3 : 1 ≤ u - 1 := by omega
    calc M < u ^ (M + 1) := h1.trans_le h2
      _ = u ^ (M + 1) * 1 := (mul_one _).symm
      _ ≤ u ^ (M + 1) * (u - 1) := Nat.mul_le_mul_left _ h3
  have hm : ∑ t ∈ range (M + 1), M * v ^ t < u ^ jumpLength M v := by
    unfold jumpLength
    have := Nat.lt_two_pow_self (n := (∑ t ∈ range (M + 1), M * v ^ t) + 1)
    have h2 := Nat.pow_le_pow_left u2 ((∑ t ∈ range (M + 1), M * v ^ t) + 1)
    omega
  have hVals : ∀ i x, ν i x ∈ knotValues c := fun i x => knotMeasure_mem_values a c _
  -- finitely many atoms and weights
  set N := ∑ t ∈ range (M + 1), M * v ^ t
  set wts : Finset ℝ := (Finset.univ : Finset (Fin (jumpLength M v) → knotValues c)).image
    (fun e => -(v:ℝ) * ∑ i : Fin (jumpLength M v), (τ * v / u)⁻¹^((i:ℕ)+1) * (e i : ℝ))
  have h0 : (0:ℝ) ∈ wts :=
    Finset.mem_image.2 ⟨fun _ => ⟨0, zero_mem_knotValues c⟩, Finset.mem_univ _, by simp⟩
  have hwts : ∀ j y, η j y ∈ wts := by
    intro j y
    obtain ⟨e, he, hrep⟩ := weight_repr hu hv cop jump hs hvu hA hM bound hd hm
      (zero_mem_knotValues c) hVals j y
    exact Finset.mem_image.2 ⟨fun i => ⟨e i, he i⟩, Finset.mem_univ _, by rw [hrep]⟩
  have hsupp : ∀ j y, η j y ≠ 0 → y ∈ candSet u v A (M+1) j := fun j y hy =>
    support_candSet hu hv cop jump hs hvu hA hM bound hd hy
  have hcard : ∀ j, (candSet u v A (M+1) j).card ≤ N := fun j => card_candSet_le hv hM (M+1) j
  -- a path, and a periodic path
  obtain ⟨s0, x0, z0, hpath⟩ := jpath_of_jump hu hv h0 jump (candSet u v A (M+1)) hcard hsupp hwts
  obtain ⟨p, hp, s', x', z', hpath', hper⟩ :=
    (jsys a c u v τ N wts).exists_periodic R1 (jscale_ne hv) (jsys_normEq a c hu hv τ N wts) hpath
  set θ' : ℤ → ℝ := fun j => unitRep (z' j (Sum.inl ()))
  set η' : ℤ → PhaseCircle → ℝ := fun j y => ∑ k, if x' j k = y then ((s' j).1.1 k : ℝ) else 0
  have jump' : JumpEq u v τ (jumpMeas a c θ') η' := jump_of_jpath hu hv hpath'
  have hη' : ∀ j, IsAtomic (η' j) := fun j => (atomic_slots _ _).1
  set Wt : ℝ := ∑ w ∈ wts, |w|
  have hC : ∀ j, tv (η' j) ≤ N * Wt := by
    intro j
    refine (atomic_slots _ _).2.trans ?_
    calc ∑ k, |((s' j).1.1 k : ℝ)| ≤ ∑ _k : Fin N, Wt :=
          Finset.sum_le_sum fun k _ => Finset.single_le_sum (f := fun w => |w|)
            (fun w _ => abs_nonneg w) ((s' j).1.1 k).2
      _ = N * Wt := by simp
  have FC' := fourierCond_of_jump hu hv cop hτ (isAtomic_jumpMeas a c θ')
    (fun j => (tv_jumpMeas a c θ' j).le) hη' hC jump'
  refine ⟨p, hp, θ', fun j => by simp only [θ', (hper j).2.2], ?_⟩
  apply (cancelling_iff_fourierCond hψ repr R1 hL hL1 RP θ').2
  simpa only [Nat.cast_one] using FC'

/-- **Theorem B (B2): a cancelling phase forces a periodic cancelling phase.** -/
theorem periodic_cancelling {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y)
    {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (ex : Exceptional ψ b lam) :
    ∃ p : ℕ, 0 < p ∧ ∃ θ : ℤ → ℝ, (∀ j, θ (j + p) = θ j) ∧ Cancelling ψ b lam θ := by
  obtain ⟨h, u, v, hh, hv, hvu, cop, hpow, exR⟩ := reduce_to_rational hψ nonconst hb hs h1 ex
  have b0 : 0 < b := zero_lt_one.trans hb
  have hL : ((u:ℝ) / v)⁻¹ < lam ^ h := by
    rw [← hpow, ← inv_pow]; exact pow_lt_pow_left₀ hs (inv_pos.2 b0).le hh.ne'
  have hL1 : lam ^ h < 1 := pow_lt_one₀ ((inv_pos.2 b0).trans hs).le h1 hh.ne'
  obtain ⟨p, hp, W, hW, cancel⟩ := periodic_cancelling_rat hψ hv hvu cop hL hL1 exR
  refine ⟨h * p, Nat.mul_pos hh hp, fun j => W (j / h), fun j => ?_,
    cancelling_copy hψ hh hb hs h1 hpow rfl cancel⟩
  show W ((j + ((h * p : ℕ) : ℤ)) / h) = W (j / h)
  rw [show ((h * p : ℕ) : ℤ) = p * h by push_cast; ring,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hh.ne'), hW]

end Takagi
