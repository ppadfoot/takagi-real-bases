import Takagi.JumpMeasures
import Mathlib.GroupTheory.CosetCover
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Real.Cardinality

/-! # Translates of subtori

Elementary geometry of integer-affine subsets of a finite-dimensional torus,
used in §8 to close cycles of the transition relation.

* A *piece* is a translate `z + π(W)` of the image of a real subspace `W`
  under reduction modulo one.
* A line leaving `W` meets a translate of `π(W)` at countably many times;
  consequently inclusions of pieces are detected by their subspaces, and a
  piece covered by finitely many pieces lies in one of them.
* An integer-affine set `{x : ⟨k, x⟩ = c}` is a finite union of translates
  of the image of its real tangent space (by compactness).
* Decreasing sequences of finite unions of pieces are eventually constant:
  the multiset of dimensions of the maximal pieces decreases in the
  Dershowitz–Manna order. -/

noncomputable section
namespace Takagi
open Set Filter Topology Module

set_option linter.unusedSectionVars false

section pieces
variable {ι : Type*} [Fintype ι]

/-- Coordinatewise reduction modulo one. -/
def tpr (X : ι → ℝ) : ι → PhaseCircle := fun i => ((X i : ℝ) : PhaseCircle)

@[simp] theorem tpr_apply (X : ι → ℝ) (i : ι) : tpr X i = ((X i : ℝ) : PhaseCircle) := rfl

theorem tpr_add (X Y : ι → ℝ) : tpr (X + Y) = tpr X + tpr Y := by
  funext i; simp [tpr]

theorem tpr_neg (X : ι → ℝ) : tpr (-X) = -tpr X := by
  funext i; simp [tpr]

theorem tpr_sub (X Y : ι → ℝ) : tpr (X - Y) = tpr X - tpr Y := by
  funext i; simp [tpr]

@[simp] theorem tpr_zero : tpr (0 : ι → ℝ) = 0 := by
  funext i; simp [tpr]

theorem tpr_eq_zero_iff (X : ι → ℝ) : tpr X = 0 ↔ ∃ m : ι → ℤ, ∀ i, X i = m i := by
  constructor
  · intro h
    have : ∀ i, ∃ n : ℤ, X i = n := fun i => by
      have h' := congrFun h i
      simp only [tpr, Pi.zero_apply] at h'
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).1 h'
      exact ⟨n, by simpa using hn.symm⟩
    choose m hm using this
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩; funext i; simp [tpr, hm i]

theorem tpr_surjective : Function.Surjective (tpr : (ι → ℝ) → ι → PhaseCircle) :=
  fun x => ⟨fun i => unitRep (x i), funext fun i => (unitRep_spec (x i)).2⟩

/-- The translate `z + π(W)` of the image of a real subspace. -/
def piece (z : ι → PhaseCircle) (W : Submodule ℝ (ι → ℝ)) : Set (ι → PhaseCircle) :=
  {x | ∃ X ∈ W, x = z + tpr X}

theorem mem_piece_self (z : ι → PhaseCircle) (W : Submodule ℝ (ι → ℝ)) : z ∈ piece z W :=
  ⟨0, W.zero_mem, by simp⟩

theorem piece_add {z x : ι → PhaseCircle} {W : Submodule ℝ (ι → ℝ)} (hx : x ∈ piece z W)
    {X : ι → ℝ} (hX : X ∈ W) : x + tpr X ∈ piece z W := by
  obtain ⟨Y, hY, rfl⟩ := hx
  exact ⟨Y + X, W.add_mem hY hX, by rw [tpr_add, add_assoc]⟩

theorem piece_sub_mem {z x y : ι → PhaseCircle} {W : Submodule ℝ (ι → ℝ)} (hx : x ∈ piece z W)
    (hy : y ∈ piece z W) : ∃ X ∈ W, x - y = tpr X := by
  obtain ⟨X, hX, rfl⟩ := hx
  obtain ⟨Y, hY, rfl⟩ := hy
  exact ⟨X - Y, W.sub_mem hX hY, by rw [tpr_sub]; abel⟩

theorem piece_eq_of_mem {z y : ι → PhaseCircle} {W : Submodule ℝ (ι → ℝ)} (h : y ∈ piece z W) :
    piece y W = piece z W := by
  obtain ⟨Y, hY, rfl⟩ := h
  ext x; constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨Y + X, W.add_mem hY hX, by rw [tpr_add, add_assoc]⟩
  · rintro ⟨X, hX, rfl⟩
    refine ⟨X - Y, W.sub_mem hX hY, ?_⟩
    rw [tpr_sub]; abel

/-- **Countable hitting times.** A line whose direction leaves `W` meets a
translate of `π(W)` at countably many times. -/
theorem countable_hits (x z : ι → PhaseCircle) {W : Submodule ℝ (ι → ℝ)} {Z : ι → ℝ} (hZ : Z ∉ W) :
    {t : ℝ | x + tpr (t • Z) ∈ piece z W}.Countable := by
  obtain ⟨D, hD⟩ := tpr_surjective (x - z)
  have key : ∀ t ∈ {t : ℝ | x + tpr (t • Z) ∈ piece z W},
      ∃ m : ι → ℤ, D + t • Z - (fun i => (m i : ℝ)) ∈ W := by
    rintro t ⟨Y, hY, hxy⟩
    have h0 : tpr (D + t • Z - Y) = 0 := by
      rw [tpr_sub, tpr_add, hD]
      have : x + tpr (t • Z) - z - tpr Y = 0 := by rw [hxy]; abel
      rw [← this]; abel
    obtain ⟨m, hm⟩ := (tpr_eq_zero_iff _).1 h0
    refine ⟨m, ?_⟩
    have e : D + t • Z - (fun i => (m i : ℝ)) = Y := by
      funext i
      have := hm i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    rw [e]; exact hY
  choose! m hm using key
  refine Set.MapsTo.countable_of_injOn (f := m) (Set.mapsTo_univ _ _) ?_ Set.countable_univ
  intro t ht t' ht' e
  by_contra hne
  apply hZ
  have h1 := hm t ht
  have h2 := hm t' ht'
  have hsub := W.sub_mem h1 h2
  have e2 : (D + t • Z - fun i => (m t i : ℝ)) - (D + t' • Z - fun i => (m t' i : ℝ)) =
      (t - t') • Z := by
    rw [e]; funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e2] at hsub
  have ht0 : t - t' ≠ 0 := sub_ne_zero.2 hne
  have := W.smul_mem (t - t')⁻¹ hsub
  rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this

/-- Inclusions of pieces are detected by their subspaces. -/
theorem le_of_piece_subset {z y : ι → PhaseCircle} {U V : Submodule ℝ (ι → ℝ)}
    (h : piece z U ⊆ piece y V) : U ≤ V := by
  intro X hX
  by_contra hXV
  have hc := countable_hits z y hXV
  have : {t : ℝ | z + tpr (t • X) ∈ piece y V} = univ :=
    eq_univ_of_forall fun t => h ⟨t • X, U.smul_mem t hX, rfl⟩
  rw [this] at hc
  exact Cardinal.not_countable_real hc

theorem piece_subset_piece_iff {z y : ι → PhaseCircle} {U V : Submodule ℝ (ι → ℝ)} :
    piece z U ⊆ piece y V ↔ U ≤ V ∧ z ∈ piece y V := by
  constructor
  · intro h; exact ⟨le_of_piece_subset h, h (mem_piece_self z U)⟩
  · rintro ⟨hUV, hz⟩ x ⟨X, hX, rfl⟩
    exact piece_add hz (hUV hX)

theorem eq_of_piece_eq {z y : ι → PhaseCircle} {U V : Submodule ℝ (ι → ℝ)}
    (h : piece z U = piece y V) : U = V :=
  le_antisymm (le_of_piece_subset h.le) (le_of_piece_subset h.ge)

/-- **Covering lemma.** A piece covered by finitely many pieces lies in one of them. -/
theorem piece_subset_of_cover {κ : Type*} {s : Finset κ} {z : κ → ι → PhaseCircle}
    {W : κ → Submodule ℝ (ι → ℝ)} {x : ι → PhaseCircle} {V : Submodule ℝ (ι → ℝ)}
    (h : piece x V ⊆ ⋃ i ∈ s, piece (z i) (W i)) : ∃ i ∈ s, piece x V ⊆ piece (z i) (W i) := by
  classical
  by_contra hno
  push_neg at hno
  set s1 := s.filter (fun i => ¬ V ≤ W i)
  have disj : ∀ i ∈ s, V ≤ W i → ∀ X ∈ V, x + tpr X ∉ piece (z i) (W i) := by
    intro i hi hVW X hX hmem
    apply hno i hi
    rw [piece_subset_piece_iff]
    refine ⟨hVW, ?_⟩
    have : x = (x + tpr X) + tpr (-X) := by rw [tpr_neg]; abel
    rw [this]
    exact piece_add hmem (hVW (V.neg_mem hX))
  obtain ⟨Z, hZV, hZ⟩ : ∃ Z ∈ V, ∀ i ∈ s1, Z ∉ W i := by
    let F : Finset (Submodule ℝ V) := s1.image (fun i => (W i).comap V.subtype)
    have htop : (⊤ : Submodule ℝ V) ∉ F := by
      intro hm
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hm
      apply (Finset.mem_filter.1 hi).2
      intro X hX
      have : (⟨X, hX⟩ : V) ∈ (W i).comap V.subtype := by rw [e]; trivial
      simpa using this
    have hne := Subspace.biUnion_ne_univ_of_top_nmem htop
    obtain ⟨Z, hZ⟩ : ∃ Z : V, Z ∉ ⋃ p ∈ F, (p : Set V) := by
      by_contra hall; push_neg at hall; exact hne (eq_univ_of_forall hall)
    refine ⟨Z, Z.2, fun i hi hZi => hZ ?_⟩
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)) (by simpa using hZi)
  have hcount : (⋃ i ∈ s1, {t : ℝ | x + tpr (t • Z) ∈ piece (z i) (W i)}).Countable :=
    (s1.countable_toSet).biUnion fun i hi => countable_hits x (z i) (hZ i hi)
  obtain ⟨t, ht⟩ : ∃ t, t ∉ ⋃ i ∈ s1, {t : ℝ | x + tpr (t • Z) ∈ piece (z i) (W i)} := by
    by_contra hall; push_neg at hall
    exact Cardinal.not_countable_real (hcount.mono fun t _ => hall t)
  obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.1 (h ⟨t • Z, V.smul_mem t hZV, rfl⟩)
  by_cases hVW : V ≤ W i
  · exact disj i hi hVW _ (V.smul_mem t hZV) hmem
  · exact ht (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, hVW⟩, hmem⟩)

/-- Restriction of coordinates maps pieces to pieces. -/
theorem image_comp_piece {κ : Type*} (f : κ → ι) (z : ι → PhaseCircle) (W : Submodule ℝ (ι → ℝ)) :
    (fun x : ι → PhaseCircle => x ∘ f) '' piece z W =
      piece (z ∘ f) (W.map (LinearMap.funLeft ℝ ℝ f)) := by
  ext y; constructor
  · rintro ⟨x, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨X ∘ f, ⟨X, hX, rfl⟩, rfl⟩
  · rintro ⟨Y, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨z + tpr X, ⟨X, hX, rfl⟩, rfl⟩

/-! ### Integer-affine sets -/

/-- Integer pairing on the torus. -/
def dotT (k : ι → ℤ) (x : ι → PhaseCircle) : PhaseCircle := ∑ i, k i • x i

/-- Integer pairing on the reals. -/
noncomputable def dotR (k : ι → ℤ) (X : ι → ℝ) : ℝ := ∑ i, (k i : ℝ) * X i

theorem dotT_add (k : ι → ℤ) (x y : ι → PhaseCircle) : dotT k (x + y) = dotT k x + dotT k y := by
  simp [dotT, smul_add, Finset.sum_add_distrib]

theorem dotT_sub (k : ι → ℤ) (x y : ι → PhaseCircle) : dotT k (x - y) = dotT k x - dotT k y := by
  simp [dotT, smul_sub, Finset.sum_sub_distrib]

theorem dotT_tpr (k : ι → ℤ) (X : ι → ℝ) : dotT k (tpr X) = ((dotR k X : ℝ) : PhaseCircle) := by
  unfold dotT dotR
  have : ((∑ i, (k i : ℝ) * X i : ℝ) : PhaseCircle) = ∑ i, (((k i : ℝ) * X i : ℝ) : PhaseCircle) :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) _ _
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tpr_apply, ← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem continuous_dotT (k : ι → ℤ) : Continuous (dotT k) := by
  unfold dotT
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).zsmul (k i)

/-- An integer-affine subset of the torus. -/
def affSet (S : Finset ((ι → ℤ) × PhaseCircle)) : Set (ι → PhaseCircle) :=
  {x | ∀ q ∈ S, dotT q.1 x = q.2}

/-- Its real tangent space. -/
def tang (S : Finset ((ι → ℤ) × PhaseCircle)) : Submodule ℝ (ι → ℝ) where
  carrier := {X | ∀ q ∈ S, dotR q.1 X = 0}
  add_mem' := by
    intro X Y hX hY q hq
    simp only [mem_setOf_eq, dotR, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hX hY ⊢
    rw [hX q hq, hY q hq, add_zero]
  zero_mem' := by intro q _; simp [dotR]
  smul_mem' := by
    intro c X hX q hq
    simp only [mem_setOf_eq, dotR, Pi.smul_apply, smul_eq_mul] at hX ⊢
    have : ∑ i, (q.1 i : ℝ) * (c * X i) = c * ∑ i, (q.1 i : ℝ) * X i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hX q hq, mul_zero]

theorem mem_tang {S : Finset ((ι → ℤ) × PhaseCircle)} {X : ι → ℝ} :
    X ∈ tang S ↔ ∀ q ∈ S, dotR q.1 X = 0 := Iff.rfl

theorem affSet_add {S : Finset ((ι → ℤ) × PhaseCircle)} {x : ι → PhaseCircle} (hx : x ∈ affSet S)
    {X : ι → ℝ} (hX : X ∈ tang S) : x + tpr X ∈ affSet S := by
  intro q hq
  rw [dotT_add, dotT_tpr, hX q hq, hx q hq]; simp

theorem piece_subset_affSet {S : Finset ((ι → ℤ) × PhaseCircle)} {y : ι → PhaseCircle}
    (hy : y ∈ affSet S) : piece y (tang S) ⊆ affSet S := by
  rintro x ⟨X, hX, rfl⟩; exact affSet_add hy hX

theorem isClosed_affSet (S : Finset ((ι → ℤ) × PhaseCircle)) : IsClosed (affSet S) := by
  have : affSet S = ⋂ q ∈ S, (dotT q.1) ⁻¹' {q.2} := by ext; simp [affSet]
  rw [this]
  exact isClosed_biInter fun q _ => isClosed_singleton.preimage (continuous_dotT q.1)

private theorem exists_small_lift {d : PhaseCircle} {ε : ℝ} (hd : ‖d‖ < ε) :
    ∃ D : ℝ, ((D : ℝ) : PhaseCircle) = d ∧ |D| < ε := by
  set r := unitRep d
  refine ⟨r - round r, ?_, ?_⟩
  · have : (((round r : ℤ) : ℝ) : PhaseCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨round r, by simp⟩
    rw [AddCircle.coe_sub, this, sub_zero, (unitRep_spec d).2]
  · have h := (unitRep_spec d).2
    rw [← h, AddCircle.norm_eq] at hd
    simpa using hd

/-- **Finite decomposition.** An integer-affine set is a finite union of translates of
the image of its tangent space. -/
theorem affSet_finite_cover (S : Finset ((ι → ℤ) × PhaseCircle)) :
    ∃ F : Finset (ι → PhaseCircle), (∀ y ∈ F, y ∈ affSet S) ∧
      affSet S = ⋃ y ∈ F, piece y (tang S) := by
  classical
  set K : ℝ := (∑ q ∈ S, ∑ i, |(q.1 i : ℝ)|) + 1 with hK
  have K0 : 0 < K := by
    have : 0 ≤ ∑ q ∈ S, ∑ i, |(q.1 i : ℝ)| :=
      Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  set ε : ℝ := 1 / (2 * K) with hε
  have ε0 : 0 < ε := by positivity
  have hcomp : IsCompact (affSet S) := (isClosed_affSet S).isCompact
  let U : (ι → PhaseCircle) → Set (ι → PhaseCircle) := fun y => {x | ∀ i, ‖x i - y i‖ < ε}
  have hU : ∀ y ∈ affSet S, U y ∈ 𝓝 y := by
    intro y _
    apply IsOpen.mem_nhds
    · have : U y = ⋂ i, {x : ι → PhaseCircle | ‖x i - y i‖ < ε} := by ext; simp [U]
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((continuous_apply i).sub continuous_const).norm continuous_const
    · intro i; simp [ε0]
  obtain ⟨F, hF, hcov⟩ := hcomp.elim_nhds_subcover U hU
  refine ⟨F, hF, Subset.antisymm ?_ (iUnion₂_subset fun y hy => piece_subset_affSet (hF y hy))⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
  have lift : ∀ i, ∃ D : ℝ, ((D : ℝ) : PhaseCircle) = x i - y i ∧ |D| < ε :=
    fun i => exists_small_lift (hxy i)
  choose D hD1 hD2 using lift
  have htpr : tpr D = x - y := funext fun i => hD1 i
  refine ⟨D, ?_, ?_⟩
  · intro q hq
    have h0 : ((dotR q.1 D : ℝ) : PhaseCircle) = 0 := by
      rw [← dotT_tpr, htpr, dotT_sub, hx q hq, hF y hy q hq, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).1 h0
    have hn' : (n : ℝ) = dotR q.1 D := by simpa using hn
    have hsum : ∑ i, |(q.1 i : ℝ)| ≤ K - 1 := by
      rw [hK, add_sub_cancel_right]
      exact Finset.single_le_sum (f := fun q : (ι → ℤ) × PhaseCircle => ∑ i, |(q.1 i : ℝ)|)
        (fun q _ => Finset.sum_nonneg fun i _ => abs_nonneg _) hq
    have hsmall : |dotR q.1 D| < 1 := by
      calc |dotR q.1 D| ≤ ∑ i, |(q.1 i : ℝ) * D i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |(q.1 i : ℝ)| * |D i| := by simp only [abs_mul]
        _ ≤ ∑ i, |(q.1 i : ℝ)| * ε :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hD2 i).le (abs_nonneg _)
        _ = (∑ i, |(q.1 i : ℝ)|) * ε := by rw [Finset.sum_mul]
        _ ≤ (K - 1) * ε := mul_le_mul_of_nonneg_right hsum ε0.le
        _ < 1 := by
          rw [hε, mul_one_div, div_lt_one (by positivity)]; linarith
    rw [← hn'] at hsmall
    have : n = 0 := by
      have : |n| < 1 := by exact_mod_cast hsmall
      exact Int.abs_lt_one_iff.1 this
    rw [← hn', this, Int.cast_zero]
  · rw [htpr]; abel

/-! ### Stabilization of decreasing finite unions of pieces -/

/-- A set is a piece. -/
def IsPiece (C : Set (ι → PhaseCircle)) : Prop := ∃ z W, C = piece z W

/-- Dimension of a piece. -/
def pdim (C : Set (ι → PhaseCircle)) : ℕ :=
  sInf {d : ℕ | ∃ z W, C = piece z W ∧ finrank ℝ W = d}

theorem pdim_piece (z : ι → PhaseCircle) (W : Submodule ℝ (ι → ℝ)) : pdim (piece z W) = finrank ℝ W := by
  have : {d : ℕ | ∃ z' W', piece z W = piece z' W' ∧ finrank ℝ W' = d} = {finrank ℝ W} := by
    ext d; constructor
    · rintro ⟨z', W', e, rfl⟩; rw [eq_of_piece_eq e]; rfl
    · rintro rfl; exact ⟨z, W, rfl, rfl⟩
  unfold pdim; rw [this, csInf_singleton]

theorem pdim_mono {C D : Set (ι → PhaseCircle)} (hC : IsPiece C) (hD : IsPiece D) (h : C ⊆ D) :
    pdim C ≤ pdim D := by
  obtain ⟨z, U, rfl⟩ := hC
  obtain ⟨y, V, rfl⟩ := hD
  rw [pdim_piece, pdim_piece]
  exact Submodule.finrank_mono (le_of_piece_subset h)

theorem eq_of_subset_of_pdim {C D : Set (ι → PhaseCircle)} (hC : IsPiece C) (hD : IsPiece D) (h : C ⊆ D)
    (hd : pdim D ≤ pdim C) : C = D := by
  obtain ⟨z, U, rfl⟩ := hC
  obtain ⟨y, V, rfl⟩ := hD
  rw [pdim_piece, pdim_piece] at hd
  rw [piece_subset_piece_iff] at h
  have : U = V := Submodule.eq_of_le_of_finrank_le h.1 hd
  subst this
  exact (piece_eq_of_mem h.2)

/-- Covering lemma for pieces given as sets. -/
theorem isPiece_subset_of_cover {C : Set (ι → PhaseCircle)} (hC : IsPiece C)
    {s : Finset (Set (ι → PhaseCircle))} (hs : ∀ D ∈ s, IsPiece D) (h : C ⊆ ⋃ D ∈ s, D) :
    ∃ D ∈ s, C ⊆ D := by
  classical
  obtain ⟨x, V, rfl⟩ := hC
  choose z W hzW using hs
  have h' : piece x V ⊆ ⋃ D ∈ (Finset.univ : Finset s), piece (z D.1 D.2) (W D.1 D.2) := by
    intro y hy
    obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 (h hy)
    exact mem_iUnion₂.2 ⟨⟨D, hD⟩, Finset.mem_univ _, by rw [← hzW D hD]; exact hyD⟩
  obtain ⟨D, -, hsub⟩ := piece_subset_of_cover h'
  exact ⟨D.1, D.2, by rw [hzW D.1 D.2]; exact hsub⟩

/-- A finite union of pieces. -/
def FinPieces (U : Set (ι → PhaseCircle)) : Prop :=
  ∃ s : Finset (Set (ι → PhaseCircle)), (∀ C ∈ s, IsPiece C) ∧ U = ⋃ C ∈ s, C

/-- Maximal pieces of a set. -/
def maxP (U : Set (ι → PhaseCircle)) : Set (Set (ι → PhaseCircle)) :=
  {C | IsPiece C ∧ C ⊆ U ∧ ∀ C', IsPiece C' → C ⊆ C' → C' ⊆ U → C' = C}

theorem exists_maxP_of_cover {U : Set (ι → PhaseCircle)} {s : Finset (Set (ι → PhaseCircle))}
    (hs : ∀ C ∈ s, IsPiece C) (hU : U = ⋃ C ∈ s, C) {C : Set (ι → PhaseCircle)} (hC : IsPiece C)
    (hCU : C ⊆ U) : ∃ D ∈ maxP U, D ∈ s ∧ C ⊆ D := by
  classical
  have hne : (s.filter (fun D => C ⊆ D)).Nonempty := by
    obtain ⟨D, hD, hsub⟩ := isPiece_subset_of_cover hC hs (hU ▸ hCU)
    exact ⟨D, Finset.mem_filter.2 ⟨hD, hsub⟩⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image (s.filter (fun D => C ⊆ D)) pdim hne
  obtain ⟨hDs, hCD⟩ := Finset.mem_filter.1 hD
  refine ⟨D, ⟨hs D hDs, fun x hx => hU ▸ mem_iUnion₂.2 ⟨D, hDs, hx⟩, ?_⟩, hDs, hCD⟩
  intro D' hD' hDD' hD'U
  obtain ⟨D'', hD''s, hD'D''⟩ := isPiece_subset_of_cover hD' hs (hU ▸ hD'U)
  have h1 : pdim D'' ≤ pdim D := hmax D'' (Finset.mem_filter.2 ⟨hD''s, hCD.trans (hDD'.trans hD'D'')⟩)
  have h2 : pdim D ≤ pdim D' := pdim_mono (hs D hDs) hD' hDD'
  have h3 : pdim D' ≤ pdim D'' := pdim_mono hD' (hs D'' hD''s) hD'D''
  have e1 : D = D'' := eq_of_subset_of_pdim (hs D hDs) (hs D'' hD''s) (hDD'.trans hD'D'') h1
  subst e1
  exact Subset.antisymm hD'D'' hDD'

theorem maxP_subset_of_cover {U : Set (ι → PhaseCircle)} {s : Finset (Set (ι → PhaseCircle))}
    (hs : ∀ C ∈ s, IsPiece C) (hU : U = ⋃ C ∈ s, C) : maxP U ⊆ s := by
  intro C hC
  obtain ⟨D, -, hDs, hCD⟩ := exists_maxP_of_cover hs hU hC.1 hC.2.1
  have hDU : D ⊆ U := fun x hx => hU ▸ mem_iUnion₂.2 ⟨D, hDs, hx⟩
  rw [hC.2.2 D (hs D hDs) hCD hDU] at hDs
  exact hDs

theorem maxP_finite {U : Set (ι → PhaseCircle)} (hU : FinPieces U) : (maxP U).Finite := by
  obtain ⟨s, hs, hsU⟩ := hU
  exact (s.finite_toSet).subset (maxP_subset_of_cover hs hsU)

theorem sUnion_maxP {U : Set (ι → PhaseCircle)} (hU : FinPieces U) : U = ⋃₀ maxP U := by
  obtain ⟨s, hs, hsU⟩ := hU
  apply Subset.antisymm
  · intro x hx
    have hx' := hsU ▸ hx
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx'
    have hCU : C ⊆ U := fun y hy => hsU ▸ mem_iUnion₂.2 ⟨C, hC, hy⟩
    obtain ⟨D, hD, -, hCD⟩ := exists_maxP_of_cover hs hsU (hs C hC) hCU
    exact ⟨D, hD, hCD hxC⟩
  · rintro x ⟨C, hC, hx⟩; exact hC.2.1 hx

/-- Multiset of dimensions of the maximal pieces. -/
def dimMS (U : Set (ι → PhaseCircle)) : Multiset ℕ := by
  classical
  exact if h : (maxP U).Finite then h.toFinset.val.map pdim else 0

theorem dimMS_lt {U V : Set (ι → PhaseCircle)} (hU : FinPieces U) (hV : FinPieces V) (hVU : V ⊆ U)
    (hne : V ≠ U) : Multiset.IsDershowitzMannaLT (dimMS V) (dimMS U) := by
  classical
  have fU := maxP_finite hU
  have fV := maxP_finite hV
  obtain ⟨sU, hsU, eU⟩ := hU
  have hUmax : ∀ C, IsPiece C → C ⊆ U → ∃ D ∈ maxP U, C ⊆ D := fun C hC hCU => by
    obtain ⟨D, hD, -, hCD⟩ := exists_maxP_of_cover hsU eU hC hCU
    exact ⟨D, hD, hCD⟩
  set A := fV.toFinset
  set B := fU.toFinset
  set X := A.filter (fun C => C ∈ maxP U)
  set Y := A.filter (fun C => C ∉ maxP U)
  set Z := B.filter (fun C => C ∉ maxP V)
  have eA : A = X ∪ Y := (Finset.filter_union_filter_neg_eq _ A).symm
  have dA : Disjoint X Y := Finset.disjoint_filter_filter_neg A A _
  have eXB : X = B.filter (fun C => C ∈ maxP V) := by
    ext C; simp only [X, A, B, Finset.mem_filter, Set.Finite.mem_toFinset]; tauto
  have eB : B = X ∪ Z := by
    rw [eXB]; exact (Finset.filter_union_filter_neg_eq _ B).symm
  have dB : Disjoint X Z := by rw [eXB]; exact Finset.disjoint_filter_filter_neg B B _
  have hmapV : dimMS V = X.val.map pdim + Y.val.map pdim := by
    unfold dimMS; rw [dif_pos fV]
    change A.val.map pdim = _
    rw [eA, ← Finset.disjUnion_eq_union X Y dA]
    change (X.val + Y.val).map pdim = _
    rw [Multiset.map_add]
  have hmapU : dimMS U = X.val.map pdim + Z.val.map pdim := by
    unfold dimMS; rw [dif_pos fU]
    change B.val.map pdim = _
    rw [eB, ← Finset.disjUnion_eq_union X Z dB]
    change (X.val + Z.val).map pdim = _
    rw [Multiset.map_add]
  refine ⟨X.val.map pdim, Y.val.map pdim, Z.val.map pdim, ?_, hmapV, hmapU, ?_⟩
  · intro hZ
    have hZ' : Z = ∅ := by
      have : Z.val = 0 := Multiset.map_eq_zero.1 hZ
      exact Finset.val_eq_zero.1 this
    apply hne
    apply Subset.antisymm hVU
    rw [sUnion_maxP ⟨sU, hsU, eU⟩]
    rintro x ⟨C, hC, hx⟩
    have hCV : C ∈ maxP V := by
      by_contra hCV
      have : C ∈ Z := Finset.mem_filter.2 ⟨fU.mem_toFinset.2 hC, hCV⟩
      rw [hZ'] at this; exact Finset.not_mem_empty _ this
    exact hCV.2.1 hx
  · intro y hy
    obtain ⟨C, hCY, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨hCA, hCU⟩ := Finset.mem_filter.1 hCY
    have hCV : C ∈ maxP V := fV.mem_toFinset.1 hCA
    obtain ⟨D, hD, hCD⟩ := hUmax C hCV.1 (hCV.2.1.trans hVU)
    have hDV : D ∉ maxP V := by
      intro hDV
      have := hCV.2.2 D hDV.1 hCD hDV.2.1
      subst this
      exact hCU hD
    refine ⟨pdim D, Multiset.mem_map.2 ⟨D, Finset.mem_filter.2 ⟨fU.mem_toFinset.2 hD, hDV⟩, rfl⟩, ?_⟩
    refine lt_of_le_of_ne (pdim_mono hCV.1 hD.1 hCD) fun e => ?_
    have := eq_of_subset_of_pdim hCV.1 hD.1 hCD e.ge
    subst this
    exact hCU hD

/-- **Stabilization.** A decreasing sequence of finite unions of pieces is eventually constant. -/
theorem finPieces_stabilize {U : ℕ → Set (ι → PhaseCircle)} (hU : Antitone U)
    (hf : ∀ n, FinPieces (U n)) : ∃ n0, ∀ n ≥ n0, U n = U n0 := by
  by_contra hno
  push_neg at hno
  choose g hg hne using hno
  let f : ℕ → ℕ := fun k => Nat.rec 0 (fun _ m => g m) k
  have fs : ∀ k, f (k+1) = g (f k) := fun k => rfl
  have wf := Multiset.wellFounded_isDershowitzMannaLT (α := ℕ)
  rw [WellFounded.wellFounded_iff_no_descending_seq] at wf
  apply wf.false
  refine ⟨fun k => dimMS (U (f k)), fun k => ?_⟩
  simp only [fs]
  exact dimMS_lt (hf _) (hf _) (hU (hg (f k))) (hne (f k))

end pieces

end Takagi
