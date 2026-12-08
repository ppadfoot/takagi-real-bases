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

/-- The candidate set `Bⱼ` of Lemma 7.2. -/
def candSet (u v : ℕ) (A : ℤ → Finset PhaseCircle) (d : ℕ) (j : ℤ) : Finset PhaseCircle :=
  (range d).biUnion (fun t => (A (j - t - 1)).biUnion (fun a => preimSet (v^t) (u^(t+1) • a)))

omit hu cop in
theorem card_candSet_le (hM : ∀ i, (A i).card ≤ M) (d : ℕ) (j : ℤ) :
    (candSet u v A d j).card ≤ ∑ t ∈ range d, M * v^t := by
  refine card_biUnion_le.trans (sum_le_sum fun t _ => ?_)
  refine card_biUnion_le.trans ?_
  simp only [card_preimSet (pow_pos hv t), sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hM _)

omit hu cop in
theorem mem_candSet {d : ℕ} {j : ℤ} {y0 : PhaseCircle}
    (h : ∃ t < d, ∃ a ∈ A (j - t - 1), v^t • y0 = u^(t+1) • a) : y0 ∈ candSet u v A d j := by
  obtain ⟨t, ht, a, ha, e⟩ := h
  exact mem_biUnion.2 ⟨t, mem_range.2 ht, mem_biUnion.2 ⟨a, ha, (mem_preimSet (pow_pos hv t)).2 e⟩⟩

/-- Atom weights along backward paths. -/
theorem path_repr (jump : JumpEq u v τ ν η) (hs : 1 < τ * v / u) {Vals : Finset ℝ} (h0 : (0:ℝ) ∈ Vals)
    (hVals : ∀ i x, ν i x ∈ Vals) (j : ℤ) (y0 : PhaseCircle) :
    ∀ l, ∀ y ∈ pathSet u v y0 l, ∃ e : ℕ → ℝ, (∀ i, e i ∈ Vals) ∧
      η j y0 = -(v:ℝ) * ∑ i ∈ range l, (τ * v / u)⁻¹^(i+1) * e i + (τ * v / u)⁻¹^l * η (j - l) y
  | 0, y, hy => by
    simp [pathSet] at hy; subst hy
    exact ⟨fun _ => 0, fun _ => h0, by simp⟩
  | l+1, y, hy => by
    have hy2 : y ∈ ((pathSet u v y0 l).biUnion (preimSet u)).image (v • ·) := hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy2
    obtain ⟨y', hy', hx⟩ := mem_biUnion.1 hx
    rw [mem_preimSet hu] at hx
    obtain ⟨e, he, rep⟩ := path_repr jump hs h0 hVals j y0 l y' hy'
    refine ⟨Function.update e l (ν (j - l - 1) x), fun i => ?_, ?_⟩
    · by_cases hi : i = l
      · subst hi; rw [Function.update_self]; exact hVals _ _
      · rw [Function.update_of_ne hi]; exact he i
    · have atom := jump.atom hu hv (j - l - 1) x
      rw [show j - l - 1 + 1 = j - l by ring, hx] at atom
      have s0 : τ * v / u ≠ 0 := by linarith
      rw [sum_range_succ, Function.update_self]
      have e2 : ∑ i ∈ range l, (τ * v / u)⁻¹^(i+1) * Function.update e l (ν (j - l - 1) x) i =
          ∑ i ∈ range l, (τ * v / u)⁻¹^(i+1) * e i := by
        apply sum_congr rfl; intro i hi
        rw [Function.update_of_ne (ne_of_lt (mem_range.1 hi))]
      rw [e2, rep, show j - ((l+1 : ℕ) : ℤ) = j - l - 1 by push_cast; ring]
      have : η (j - l) y' = (τ * v / u)⁻¹ * (η (j - l - 1) (v • x) - v * ν (j - l - 1) x) := by
        rw [atom]
        have u0 : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
        have v0 : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
        have t0 : τ ≠ 0 := by rintro rfl; simp at hs; linarith
        field_simp; ring
      rw [this, pow_succ]
      ring

/-- Supports of bounded solutions lie in the candidate sets. -/
theorem support_candSet (jump : JumpEq u v τ ν η) (hs : 1 < τ * v / u) (hvu : v < u)
    (hA : ∀ i x, x ∉ A i → ν i x = 0) (hM : ∀ i, (A i).card ≤ M) (bound : ∀ i y, |η i y| ≤ C)
    {d : ℕ} (hd : M < u^d * (u - 1)) {j : ℤ} {y : PhaseCircle} (hy : η j y ≠ 0) :
    y ∈ candSet u v A d j :=
  mem_candSet hv (jump_support hu hv cop jump hs hvu hA hM bound hd hy)

/-- **Atom weights are polynomials in `r = s⁻¹`.** -/
theorem weight_repr (jump : JumpEq u v τ ν η) (hs : 1 < τ * v / u) (hvu : v < u)
    (hA : ∀ i x, x ∉ A i → ν i x = 0) (hM : ∀ i, (A i).card ≤ M) (bound : ∀ i y, |η i y| ≤ C)
    {d : ℕ} (hd : M < u^d * (u - 1)) {m : ℕ} (hm : ∑ t ∈ range d, M * v^t < u^m)
    {Vals : Finset ℝ} (h0 : (0:ℝ) ∈ Vals) (hVals : ∀ i x, ν i x ∈ Vals) (j : ℤ) (y : PhaseCircle) :
    ∃ e : Fin m → ℝ, (∀ i, e i ∈ Vals) ∧ η j y = -(v:ℝ) * ∑ i : Fin m, (τ * v / u)⁻¹^((i:ℕ)+1) * e i := by
  by_cases hy : η j y = 0
  · exact ⟨fun _ => 0, fun _ => h0, by simp [hy]⟩
  have lt : (candSet u v A d (j - m)).card < (pathSet u v y m).card := by
    rw [card_pathSet hu hv cop]
    exact (card_candSet_le hv hM d (j - m)).trans_lt hm
  obtain ⟨y', hy', hn⟩ := exists_mem_not_mem_of_card_lt_card lt
  have z : η (j - m) y' = 0 := by
    by_contra h
    exact hn (support_candSet hu hv cop jump hs hvu hA hM bound hd h)
  obtain ⟨e, he, rep⟩ := path_repr hu hv cop jump hs h0 hVals j y m y' hy'
  refine ⟨fun i => e i, fun i => he i, ?_⟩
  rw [rep, z, mul_zero, add_zero, Finset.sum_range (fun i => (τ * v / u)⁻¹^(i+1) * e i)]

end support

/-! ### Polynomials -/

open Polynomial in
/-- The polynomial form `c + ∑ eᵢ X^{i+1} - ∑ e'ᵢ Xⁱ` of the atom equation. -/
def jumpPoly {m : ℕ} (c : ℝ) (e e' : Fin m → ℝ) : ℝ[X] :=
  C c + ∑ i : Fin m, (C (e i) * X^((i:ℕ)+1) - C (e' i) * X^(i:ℕ))

open Polynomial in
theorem eval_jumpPoly {m : ℕ} (c : ℝ) (e e' : Fin m → ℝ) (r : ℝ) :
    (jumpPoly c e e').eval r = c + ∑ i : Fin m, (e i * r^((i:ℕ)+1) - e' i * r^(i:ℕ)) := by
  simp [jumpPoly, eval_finset_sum]

open Polynomial in
theorem coeff_jumpPoly_zero {m : ℕ} (hm : 0 < m) (c : ℝ) (e e' : Fin m → ℝ) :
    (jumpPoly c e e').coeff 0 = c - e' ⟨0, hm⟩ := by
  simp only [jumpPoly, coeff_add, coeff_C_zero, finset_sum_coeff, coeff_sub, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp [sub_eq_add_neg]
  · intro i _ hi
    have : (i:ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [this, Ne.symm this]
  · simp

open Polynomial in
theorem coeff_jumpPoly_succ {m : ℕ} (c : ℝ) (e e' : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    (jumpPoly c e e').coeff (k+1) = e ⟨k, hk⟩ - (if h : k + 1 < m then e' ⟨k+1, h⟩ else 0) := by
  simp only [jumpPoly, coeff_add, coeff_C_succ, finset_sum_coeff, coeff_sub, coeff_C_mul_X_pow, zero_add]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have : k ≠ (i:ℕ) := fun h => hi (Fin.ext h.symm)
      simp [this]
    · simp
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨k+1, h⟩]
      · simp
      · intro i _ hi
        have : k + 1 ≠ (i:ℕ) := fun h' => hi (Fin.ext h'.symm)
        simp [this]
      · simp
    · apply Finset.sum_eq_zero; intro i _
      have : k + 1 ≠ (i:ℕ) := fun h' => h (h' ▸ i.isLt)
      simp [this]

/-- If all atom polynomials vanish identically, the data vanish. -/
theorem data_zero_of_polys_zero {u v : ℕ} (hv : 0 < v) {ν : ℤ → PhaseCircle → ℝ} {m : ℕ} (hm : 0 < m)
    (E : ℤ → PhaseCircle → Fin m → ℝ)
    (hz : ∀ j x, jumpPoly (ν j x) (E j (v • x)) (E (j+1) (u • x)) = 0) : ∀ j x, ν j x = 0 := by
  have P : ∀ k ≤ m, ∀ j y (i : Fin m), m - k ≤ (i:ℕ) → E j y i = 0 := by
    intro k
    induction k with
    | zero => intro _ j y i hi; exact absurd i.isLt (by omega)
    | succ k ih =>
      intro hk j y i hi
      by_cases hi' : m - k ≤ (i:ℕ)
      · exact ih (by omega) j y i hi'
      · have hieq : (i:ℕ) = m - k - 1 := by omega
        set x := preim v y ⟨0, hv⟩
        have hx : v • x = y := nsmul_preim hv y _
        have := congrArg (fun p => Polynomial.coeff p ((i:ℕ)+1)) (hz j x)
        simp only [Polynomial.coeff_zero] at this
        rw [coeff_jumpPoly_succ _ _ _ i.isLt, hx] at this
        have tail : (if h : (i:ℕ) + 1 < m then E (j+1) (u • x) ⟨(i:ℕ)+1, h⟩ else 0) = 0 := by
          split_ifs with h
          · exact ih (by omega) _ _ _ (by simp; omega)
          · rfl
        rw [tail, sub_zero] at this
        exact this
  intro j x
  have := congrArg (fun p => Polynomial.coeff p 0) (hz j x)
  simp only [Polynomial.coeff_zero] at this
  rw [coeff_jumpPoly_zero hm, P m le_rfl (j+1) (u • x) ⟨0, hm⟩ (by simp), sub_zero] at this
  exact this

/-- The finite family of atom polynomials with coefficients in `Vals`. -/
def jumpPolys (Vals : Finset ℝ) (m : ℕ) : Finset (Polynomial ℝ) :=
  (Vals ×ˢ (Fintype.piFinset (fun _ : Fin m => Vals) ×ˢ Fintype.piFinset (fun _ : Fin m => Vals))).image
    (fun p => jumpPoly p.1 p.2.1 p.2.2)

section roots
variable {u v : ℕ} {τ : ℝ} {ν η : ℤ → PhaseCircle → ℝ} {A : ℤ → Finset PhaseCircle} {M : ℕ} {C : ℝ}

/-- **The amplitude is a root.** For nonzero data, `r = (τ v / u)⁻¹` is a root of a nonzero
polynomial of the finite family `jumpPolys Vals m`. -/
theorem exists_root (hu : 0 < u) (hv : 0 < v) (cop : Nat.Coprime u v) (jump : JumpEq u v τ ν η)
    (hs : 1 < τ * v / u) (hvu : v < u)
    (hA : ∀ i x, x ∉ A i → ν i x = 0) (hM : ∀ i, (A i).card ≤ M) (bound : ∀ i y, |η i y| ≤ C)
    {d : ℕ} (hd : M < u^d * (u - 1)) {m : ℕ} (hm : ∑ t ∈ range d, M * v^t < u^m) (hm0 : 0 < m)
    {Vals : Finset ℝ} (h0 : (0:ℝ) ∈ Vals) (hVals : ∀ i x, ν i x ∈ Vals) (hν : ∃ j x, ν j x ≠ 0) :
    ∃ Q ∈ jumpPolys Vals m, Q ≠ 0 ∧ Q.eval (τ * v / u)⁻¹ = 0 := by
  choose E hE hrep using weight_repr hu hv cop jump hs hvu hA hM bound hd hm h0 hVals
  have s0 : τ * v / u ≠ 0 := by linarith
  have ev : ∀ j x, (jumpPoly (ν j x) (E j (v • x)) (E (j+1) (u • x))).eval (τ * v / u)⁻¹ = 0 := by
    intro j x
    rw [eval_jumpPoly]
    have J := jump j x
    rw [hrep j (v • x), hrep (j+1) (u • x)] at J
    set r := (τ * v / u)⁻¹ with hr
    have key : (τ * v / u) * ∑ i : Fin m, r^((i:ℕ)+1) * E (j+1) (u • x) i =
        ∑ i : Fin m, E (j+1) (u • x) i * r^(i:ℕ) := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro i _
      rw [pow_succ]
      have : (τ * v / u) * r = 1 := mul_inv_cancel₀ s0
      linear_combination (r^(i:ℕ) * E (j+1) (u • x) i) * this
    have v0 : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    have u0 : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have J2 : ν j x = -∑ i : Fin m, r^((i:ℕ)+1) * E j (v • x) i +
        (τ * v / u) * ∑ i : Fin m, r^((i:ℕ)+1) * E (j+1) (u • x) i := by
      rw [J]; field_simp; ring
    rw [J2, key, Finset.sum_sub_distrib]
    have : ∑ i : Fin m, E j (v • x) i * r^((i:ℕ)+1) = ∑ i : Fin m, r^((i:ℕ)+1) * E j (v • x) i :=
      sum_congr rfl fun i _ => mul_comm _ _
    rw [this]; ring
  have mem : ∀ j x, jumpPoly (ν j x) (E j (v • x)) (E (j+1) (u • x)) ∈ jumpPolys Vals m := by
    intro j x
    refine mem_image.2 ⟨(ν j x, E j (v • x), E (j+1) (u • x)), ?_, rfl⟩
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨hVals j x, fun i => hE _ _ i, fun i => hE _ _ i⟩
  by_contra hne
  push_neg at hne
  obtain ⟨j, x, hx⟩ := hν
  apply hx
  refine data_zero_of_polys_zero (u := u) hv hm0 E (fun j' x' => ?_) j x
  by_contra hp
  exact hne _ (mem j' x') hp (ev j' x')

/-- **Sign argument.** Some full coset of preimages under `u` lies in the negative support. -/
theorem exists_negative_coset (hu : 0 < u) (hv : 0 < v) (jump : JumpEq u v τ ν η)
    (hs : 1 < τ * v / u) (bound : ∀ i y, |η i y| ≤ C) (hat : ∀ i, IsAtomic (η i))
    (mass : ∀ i, ∑' y, η i y = 0) (hν : ∃ j x, ν j x ≠ 0) :
    ∃ i y, ∀ x, u • x = y → ν (i - 1) x < 0 := by
  have ne : ∃ i y, η i y ≠ 0 := by
    by_contra H; push_neg at H
    obtain ⟨j, x, hx⟩ := hν
    apply hx; rw [jump j x, H, H]; simp
  have pos : ∃ i y, 0 < η i y := by
    obtain ⟨i, y, hy⟩ := ne
    by_contra H; push_neg at H
    have nn : ∀ y, 0 ≤ -η i y := fun y => by linarith [H i y]
    have hsum : HasSum (fun y => -η i y) 0 := by
      have := (hat i).summable.neg.hasSum
      simp only [Pi.neg_apply] at this
      rwa [tsum_neg, mass i, neg_zero] at this
    have := (hasSum_zero_iff_of_nonneg nn).1 hsum
    exact hy (by simpa using congrFun this y)
  obtain ⟨i0, y0, h0⟩ := pos
  set S := Set.range (fun p : ℤ × PhaseCircle => η p.1 p.2)
  have bdd : BddAbove S := ⟨C, by rintro _ ⟨p, rfl⟩; exact (le_abs_self _).trans (bound _ _)⟩
  have Tpos : 0 < sSup S := h0.trans_le (le_csSup bdd ⟨(i0, y0), rfl⟩)
  have s0 : 0 < τ * v / u := zero_lt_one.trans hs
  have lt : sSup S / (τ * v / u) < sSup S := by
    rw [div_lt_iff₀ s0]; nlinarith
  obtain ⟨_, ⟨⟨i, y⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) lt
  refine ⟨i, y, fun x hx => ?_⟩
  have atom := jump.atom hu hv (i - 1) x
  rw [show i - 1 + 1 = i by ring, hx] at atom
  have le : η (i - 1) (v • x) ≤ sSup S := le_csSup bdd ⟨(i - 1, v • x), rfl⟩
  rw [div_lt_iff₀ s0] at hlt
  have v0 : (0:ℝ) < v := by exact_mod_cast hv
  have : (v:ℝ) * ν (i - 1) x < 0 := by
    have : η i y * (τ * v / u) = τ * v / u * η i y := mul_comm _ _
    linarith
  exact neg_of_mul_neg_right this v0.le

end roots

end Takagi
