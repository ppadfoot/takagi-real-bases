import Takagi.JumpEquation

/-! # Finite support and the arithmetic of bounded jump solutions

For coprime `u > v ≥ 1`, `s = τ v / u > 1` and a uniformly bounded solution of the
pointwise jump equation `νⱼ(x) = ηⱼ(v x)/v - τ η_{j+1}(u x)/u`, whose data `νⱼ`
are supported on sets of at most `M` points, every atom of `ηⱼ` lies in an
explicit finite candidate set determined by the supports of the earlier `νᵢ`
(Lemma 7.2 of the preprint). Consequently each atom weight is a polynomial in
`r = s⁻¹` with coefficients among the values of the data, and `r` is a root of
a nonzero polynomial from an explicit finite family. Finally, the positive and
negative supports of the data contain full cosets of `(1/u)ℤ/ℤ`. -/

noncomputable section
namespace Takagi
open Set Filter Finset
open scoped Topology

attribute [local instance] Classical.propDecidable

/-! ### Preimages on the circle -/

theorem preim_inj {N : ℕ} (hN : 0 < N) {y y' : PhaseCircle} {l l' : Fin N}
    (h : preim N y l = preim N y' l') : y = y' ∧ l = l' := by
  have := (mulEquiv hN).symm.injective
    (show (mulEquiv hN).symm (y, l) = (mulEquiv hN).symm (y', l') from h)
  exact Prod.mk.inj this

theorem eq_preim {N : ℕ} (hN : 0 < N) (x : PhaseCircle) : preim N (N • x) (preimIndex hN x) = x :=
  (mulEquiv hN).left_inv x

/-- The `N` preimages of a point as a finset. -/
def preimSet (N : ℕ) (y : PhaseCircle) : Finset PhaseCircle := univ.image (preim N y)

theorem card_preimSet {N : ℕ} (hN : 0 < N) (y : PhaseCircle) : (preimSet N y).card = N := by
  rw [preimSet, card_image_of_injective _ (fun l l' e => (preim_inj hN e).2), card_univ, Fintype.card_fin]

theorem mem_preimSet {N : ℕ} (hN : 0 < N) {y x : PhaseCircle} : x ∈ preimSet N y ↔ N • x = y := by
  constructor
  · intro hx; obtain ⟨l, -, rfl⟩ := mem_image.1 hx; exact nsmul_preim hN y l
  · rintro rfl; exact mem_image.2 ⟨preimIndex hN x, mem_univ _, eq_preim hN x⟩

theorem circle_eq_of_coprime {p q : ℕ} (cop : Nat.Coprime p q) {x x' : PhaseCircle}
    (h1 : p • x = p • x') (h2 : q • x = q • x') : x = x' := by
  have hz1 : p • (x - x') = 0 := by rw [nsmul_sub, h1, sub_self]
  have hz2 : q • (x - x') = 0 := by rw [nsmul_sub, h2, sub_self]
  have g := Nat.gcd_eq_gcd_ab p q
  rw [cop.gcd_eq_one, Nat.cast_one] at g
  have : (x - x') = ((p:ℤ) * Nat.gcdA p q + (q:ℤ) * Nat.gcdB p q) • (x - x') := by
    rw [← g, one_smul]
  rw [add_smul, mul_comm (p:ℤ), mul_comm (q:ℤ), mul_smul, mul_smul, natCast_zsmul, natCast_zsmul,
    hz1, hz2, smul_zero, smul_zero, add_zero] at this
  exact sub_eq_zero.1 this

/-! ### The pointwise jump equation -/

/-- The jump equation at points. -/
def JumpEq (u v : ℕ) (τ : ℝ) (ν η : ℤ → PhaseCircle → ℝ) : Prop :=
  ∀ j x, ν j x = η j (v • x) / v - τ * η (j+1) (u • x) / u

theorem jumpEq_of_measures {u v : ℕ} {τ : ℝ} {ν η : ℤ → PhaseCircle → ℝ}
    (h : ∀ j, ν j = liftN v (η j) - τ • liftN u (η (j+1))) : JumpEq u v τ ν η := by
  intro j x
  rw [h j]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, liftN]; ring

theorem jumpEq_neg {u v : ℕ} {τ : ℝ} {ν η : ℤ → PhaseCircle → ℝ} (h : JumpEq u v τ ν η) :
    JumpEq u v τ (fun j => -ν j) (fun j => -η j) := by
  intro j x; simp only [Pi.neg_apply]; rw [h j x]; ring

section support
variable {u v : ℕ} {τ : ℝ} {ν η : ℤ → PhaseCircle → ℝ} {A : ℤ → Finset PhaseCircle} {M : ℕ} {C : ℝ}

theorem JumpEq.atom (jump : JumpEq u v τ ν η) (hu : 0 < u) (hv : 0 < v) (j : ℤ) (x : PhaseCircle) :
    η j (v • x) = v * ν j x + τ * v / u * η (j+1) (u • x) := by
  have := jump j x
  have u0 : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have v0 : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [this]; field_simp; ring

/-- Points reached from `y₀` along backward paths avoiding the supports. -/
def survSet (u v : ℕ) (A : ℤ → Finset PhaseCircle) (j : ℤ) (y0 : PhaseCircle) : ℕ → Finset PhaseCircle
  | 0 => {y0}
  | l+1 => (((survSet u v A j y0 l).biUnion (preimSet u)).filter (fun x => x ∉ A (j - l - 1))).image (v • ·)

/-- All points reached from `y₀` along backward paths. -/
def pathSet (u v : ℕ) (y0 : PhaseCircle) : ℕ → Finset PhaseCircle
  | 0 => {y0}
  | l+1 => ((pathSet u v y0 l).biUnion (preimSet u)).image (v • ·)

variable (hu : 0 < u) (hv : 0 < v) (cop : Nat.Coprime u v)
include hu hv cop

theorem mem_pathSet_eq {y0 : PhaseCircle} : ∀ l, ∀ y ∈ pathSet u v y0 l, u^l • y = v^l • y0
  | 0, y, hy => by simp [pathSet] at hy; simp [hy]
  | l+1, y, hy => by
    have hy2 : y ∈ ((pathSet u v y0 l).biUnion (preimSet u)).image (v • ·) := hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy2
    obtain ⟨y', hy', hx⟩ := mem_biUnion.1 hx
    rw [mem_preimSet hu] at hx
    calc u^(l+1) • v • x = v • (u^l • (u • x)) := by rw [smul_comm, pow_succ, ← smul_smul]
      _ = v • (v^l • y0) := by rw [hx, mem_pathSet_eq l y' hy']
      _ = v^(l+1) • y0 := by rw [smul_smul, pow_succ']

theorem survSet_subset {j : ℤ} {y0 : PhaseCircle} : ∀ l, survSet u v A j y0 l ⊆ pathSet u v y0 l
  | 0 => by simp [survSet, pathSet]
  | l+1 => by
    intro y hy
    have hy2 : y ∈ (((survSet u v A j y0 l).biUnion (preimSet u)).filter
      (fun x => x ∉ A (j - l - 1))).image (v • ·) := hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy2
    obtain ⟨y', hy', hx⟩ := mem_biUnion.1 (mem_filter.1 hx).1
    show v • x ∈ ((pathSet u v y0 l).biUnion (preimSet u)).image (v • ·)
    exact mem_image.2 ⟨x, mem_biUnion.2 ⟨y', survSet_subset l hy', hx⟩, rfl⟩

/-- The covering of a level is injective after multiplication by `v`. -/
theorem injOn_level {y0 : PhaseCircle} (l : ℕ) :
    Set.InjOn (v • · : PhaseCircle → PhaseCircle) ((pathSet u v y0 l).biUnion (preimSet u) : Set PhaseCircle) := by
  intro x hx x' hx' e
  simp only [coe_biUnion, Set.mem_iUnion, mem_coe] at hx hx'
  obtain ⟨y, hy, hx⟩ := hx
  obtain ⟨y', hy', hx'⟩ := hx'
  rw [mem_preimSet hu] at hx hx'
  apply circle_eq_of_coprime (Nat.Coprime.pow_left (l+1) cop) _ e
  rw [pow_succ, ← smul_smul, ← smul_smul, hx, hx', mem_pathSet_eq hu hv cop l y hy,
    mem_pathSet_eq hu hv cop l y' hy']

theorem card_level_biUnion {S : Finset PhaseCircle} : (S.biUnion (preimSet u)).card = u * S.card := by
  rw [card_biUnion]
  · simp [card_preimSet hu, mul_comm]
  · intro y _ y' _ hne
    show Disjoint (preimSet u y) (preimSet u y')
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_preimSet hu] at hx hx'
    exact hne (hx.symm.trans hx')

theorem card_pathSet {y0 : PhaseCircle} : ∀ l, (pathSet u v y0 l).card = u^l
  | 0 => by simp [pathSet]
  | l+1 => by
    rw [pathSet, card_image_of_injOn (injOn_level hu hv cop l), card_level_biUnion hu hv cop,
      card_pathSet l, pow_succ, mul_comm]

theorem card_survSet_succ {j : ℤ} {y0 : PhaseCircle} (l : ℕ) :
    u * (survSet u v A j y0 l).card ≤ (survSet u v A j y0 (l+1)).card + (A (j - l - 1)).card := by
  set T := (survSet u v A j y0 l).biUnion (preimSet u)
  have hT : T.card = u * (survSet u v A j y0 l).card := card_level_biUnion hu hv cop
  have inj : Set.InjOn (v • · : PhaseCircle → PhaseCircle) (T.filter (fun x => x ∉ A (j - l - 1)) : Set PhaseCircle) :=
    (injOn_level hu hv cop (y0 := y0) l).mono (by
      intro x hx
      have hx2 : x ∈ T.filter (fun x => x ∉ A (j - l - 1)) := hx
      obtain ⟨y, hy, hx⟩ := mem_biUnion.1 (mem_filter.1 hx2).1
      simp only [coe_biUnion, Set.mem_iUnion, mem_coe]
      exact ⟨y, survSet_subset hu hv cop l hy, hx⟩)
  have e : (survSet u v A j y0 (l+1)).card = (T.filter (fun x => x ∉ A (j - l - 1))).card :=
    card_image_of_injOn inj
  have split := filter_card_add_filter_neg_card_eq_card (s := T) (fun x => x ∈ A (j - l - 1))
  have sub : (T.filter (fun x => x ∈ A (j - l - 1))).card ≤ (A (j - l - 1)).card :=
    card_le_card (fun x hx => (mem_filter.1 hx).2)
  omega

theorem survSet_values (jump : JumpEq u v τ ν η) (hA : ∀ i x, x ∉ A i → ν i x = 0) {j : ℤ} {y0 : PhaseCircle} :
    ∀ l, ∀ y ∈ survSet u v A j y0 l, η (j - l) y = (τ * v / u)^l * η j y0
  | 0, y, hy => by simp [survSet] at hy; simp [hy]
  | l+1, y, hy => by
    have hy2 : y ∈ (((survSet u v A j y0 l).biUnion (preimSet u)).filter
      (fun x => x ∉ A (j - l - 1))).image (v • ·) := hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy2
    obtain ⟨hx, hxA⟩ := mem_filter.1 hx
    obtain ⟨y', hy', hx⟩ := mem_biUnion.1 hx
    rw [mem_preimSet hu] at hx
    have := jump.atom hu hv (j - l - 1) x
    rw [hA _ _ hxA, show j - l - 1 + 1 = j - l by ring, hx, survSet_values jump hA l y' hy'] at this
    rw [show j - ((l+1 : ℕ) : ℤ) = j - l - 1 by push_cast; ring, this]
    ring

/-- **Finite support** (Lemma 7.2). -/
theorem jump_support (jump : JumpEq u v τ ν η) (hs : 1 < τ * v / u) (hvu : v < u)
    (hA : ∀ i x, x ∉ A i → ν i x = 0) (hM : ∀ i, (A i).card ≤ M) (bound : ∀ i y, |η i y| ≤ C)
    {d : ℕ} (hd : M < u^d * (u - 1)) {j : ℤ} {y0 : PhaseCircle} (hy : η j y0 ≠ 0) :
    ∃ t < d, ∃ a ∈ A (j - t - 1), v^t • y0 = u^(t+1) • a := by
  by_contra H
  push_neg at H
  set c : ℕ → ℝ := fun l => ((survSet u v A j y0 l).card : ℝ)
  have u1 : (1:ℝ) < u := by exact_mod_cast (show 1 < u by omega)
  have step : ∀ l, (u:ℝ) * c l ≤ c (l+1) + M := by
    intro l
    have := card_survSet_succ hu hv cop (A := A) (j := j) (y0 := y0) l
    have h2 := hM (j - l - 1)
    simp only [c]
    have : (u:ℝ) * (survSet u v A j y0 l).card ≤ (survSet u v A j y0 (l+1)).card + (A (j - l - 1)).card := by
      exact_mod_cast this
    have h3 : ((A (j - l - 1)).card : ℝ) ≤ M := by exact_mod_cast h2
    linarith
  have early : ∀ l < d, (u:ℝ) * c l ≤ c (l+1) := by
    intro l hl
    have := card_survSet_succ hu hv cop (A := A) (j := j) (y0 := y0) l
    have empty : (A (j - l - 1)).card = 0 ∨ True := Or.inr trivial
    -- no point of the level lies in the support
    have none : ∀ x ∈ (survSet u v A j y0 l).biUnion (preimSet u), x ∉ A (j - l - 1) := by
      intro x hx hxA
      obtain ⟨y, hy, hx⟩ := mem_biUnion.1 hx
      rw [mem_preimSet hu] at hx
      apply H l hl x (by simpa using hxA)
      rw [pow_succ, ← smul_smul, hx, mem_pathSet_eq hu hv cop l y (survSet_subset hu hv cop l hy)]
    have e : (survSet u v A j y0 (l+1)).card = u * (survSet u v A j y0 l).card := by
      rw [survSet, filter_true_of_mem none, card_image_of_injOn, card_level_biUnion hu hv cop]
      exact (injOn_level hu hv cop (y0 := y0) l).mono (by
        intro x hx
        simp only [coe_biUnion, Set.mem_iUnion, mem_coe] at hx ⊢
        obtain ⟨y, hy, hx⟩ := hx
        exact ⟨y, survSet_subset hu hv cop l hy, hx⟩)
    simp only [c, e]; push_cast; rfl
  have lowd : ∀ l ≤ d, (u:ℝ)^l ≤ c l := by
    intro l
    induction l with
    | zero => intro _; simp [c, survSet]
    | succ l ih =>
      intro hl
      have := early l (by omega)
      rw [pow_succ]
      nlinarith [ih (by omega), pow_pos (zero_lt_one.trans u1) l]
  have big : ∀ l, d ≤ l → (M:ℝ) < c l * (u - 1) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base =>
      have h1 : ((M:ℕ):ℝ) < ((u^d * (u - 1) : ℕ) : ℝ) := by exact_mod_cast hd
      push_cast [Nat.cast_sub (show 1 ≤ u by omega)] at h1
      have := lowd d le_rfl
      nlinarith
    | succ l _ ih =>
      have := step l
      nlinarith
  have pos : ∀ l, 0 < c l := by
    intro l
    rcases le_or_lt d l with h | h
    · have := big l h
      have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
      nlinarith
    · exact lt_of_lt_of_le (pow_pos (zero_lt_one.trans u1) l) (lowd l h.le)
  -- unbounded growth along surviving paths
  have hη : 0 < |η j y0| := abs_pos.2 hy
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (C / |η j y0|) hs
  have ne : (survSet u v A j y0 l).Nonempty := by
    rw [← card_pos]; have := pos l; simp only [c] at this; exact_mod_cast this
  obtain ⟨y, hy⟩ := ne
  have := survSet_values hu hv cop jump hA l y hy
  have b := bound (j - l) y
  rw [this, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans hs) l)] at b
  rw [div_lt_iff₀ hη] at hl
  linarith

end support

end Takagi
