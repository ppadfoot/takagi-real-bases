import Takagi.TorusPieces

/-! # Tangent spaces described by equalities

In normalized coordinates the tangent spaces of the transition relation of §8 are
described by equalities among variables. If the normalization at the end of a
path is a strictly smaller multiple `ρ < 1` of that at the start, the map
"end minus start" is onto the space of initial tangent vectors: its linear part
is `ρ⁻¹ J - I` for a matrix `J` following a partial map of coordinates, and
`ρ⁻¹ J - I` is injective. -/

noncomputable section
namespace Takagi
open Set Module

set_option linter.unusedSectionVars false

section partition
variable {I : Type*} [Fintype I]

/-- Vectors whose normalized coordinates agree along a relation. -/
def partSub (s : I → ℝ) (E : I → I → Prop) : Submodule ℝ (I → ℝ) where
  carrier := {X | ∀ a b, E a b → s a * X a = s b * X b}
  add_mem' := by
    intro X Y hX hY a b h
    simp only [mem_setOf_eq, Pi.add_apply, mul_add] at hX hY ⊢
    rw [hX a b h, hY a b h]
  zero_mem' := by intro a b _; simp
  smul_mem' := by
    intro c X hX a b h
    simp only [mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at hX ⊢
    rw [mul_left_comm, hX a b h, mul_left_comm]

theorem mem_partSub {s : I → ℝ} {E : I → I → Prop} {X : I → ℝ} :
    X ∈ partSub s E ↔ ∀ a b, E a b → s a * X a = s b * X b := Iff.rfl

theorem partSub_eqv {s : I → ℝ} {E : I → I → Prop} {X : I → ℝ} (hX : X ∈ partSub s E) {a b : I}
    (h : Relation.EqvGen E a b) : s a * X a = s b * X b := by
  induction h with
  | rel a b h => exact hX a b h
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- **The closing lemma in tangent form.** -/
theorem partSub_end_sub_start {N : ℕ} {s : I → ℝ} (hs : ∀ a, s a ≠ 0) {E : I → I → Prop}
    {st en : Fin N → I} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hst : ∀ k, s (st k) = 1)
    (hen : ∀ k, s (en k) = ρ)
    (hend : ∀ X ∈ partSub s E, ∃ X' ∈ partSub s E, X' ∘ st = X ∘ en) :
    ∀ X ∈ partSub s E, ∃ X' ∈ partSub s E, X' ∘ en - X' ∘ st = X ∘ st := by
  classical
  set T := partSub s E
  let V : Submodule ℝ (Fin N → ℝ) := T.map (LinearMap.funLeft ℝ ℝ st)
  have memV : ∀ Z, Z ∈ V ↔ ∃ X ∈ T, X ∘ st = Z := fun Z => by
    simp [V, LinearMap.funLeft]
  -- a source index for every coordinate linked to the start
  let src : I → Option (Fin N) := fun a =>
    if h : ∃ k, Relation.EqvGen E (st k) a then some (Classical.choose h) else none
  have src_some : ∀ a k, src a = some k → Relation.EqvGen E (st k) a := by
    intro a k h
    simp only [src] at h
    split_ifs at h with h'
    · cases h; exact Classical.choose_spec h'
  have src_none : ∀ a, src a = none → ∀ k, ¬ Relation.EqvGen E (st k) a := by
    intro a h k hk
    simp only [src] at h
    split_ifs at h with h'
    exact h' ⟨k, hk⟩
  -- values agree along linked start coordinates
  have Vconst : ∀ Z ∈ V, ∀ k k', Relation.EqvGen E (st k) (st k') → Z k = Z k' := by
    intro Z hZ k k' hkk
    obtain ⟨X, hX, rfl⟩ := (memV Z).1 hZ
    have := partSub_eqv hX hkk
    rw [hst, hst, one_mul, one_mul] at this
    exact this
  let liftF : (Fin N → ℝ) → I → ℝ := fun Z a =>
    match src a with
    | some k => Z k / s a
    | none => 0
  let liftL : (Fin N → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := liftF
      map_add' := by
        intro Z Z'; funext a; simp only [liftF, Pi.add_apply]
        cases src a <;> simp [add_div]
      map_smul' := by
        intro c Z; funext a; simp only [liftF, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        cases src a <;> simp [mul_div_assoc] }
  have liftL_apply : ∀ Z a, liftL Z a = liftF Z a := fun _ _ => rfl
  have lift_mem : ∀ Z ∈ V, liftL Z ∈ T := by
    intro Z hZ a b hab
    rw [liftL_apply, liftL_apply]
    simp only [liftF]
    rcases ha : src a with _ | ka <;> rcases hb : src b with _ | kb
    · simp
    · exact absurd ((src_some b kb hb).trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hab)))
        (src_none a ha kb)
    · exact absurd ((src_some a ka ha).trans _ _ _ (Relation.EqvGen.rel _ _ hab)) (src_none b hb ka)
    · simp only
      rw [mul_div_cancel₀ _ (hs a), mul_div_cancel₀ _ (hs b)]
      apply Vconst Z hZ
      exact (src_some a ka ha).trans _ _ _ ((Relation.EqvGen.rel _ _ hab).trans _ _ _
        (Relation.EqvGen.symm _ _ (src_some b kb hb)))
  have lift_st : ∀ Z ∈ V, liftL Z ∘ st = Z := by
    intro Z hZ; funext k
    simp only [Function.comp, liftL_apply, liftF]
    rcases h : src (st k) with _ | k'
    · exact absurd (Relation.EqvGen.refl _) (src_none _ h k)
    · simp only; rw [hst, div_one]
      exact Vconst Z hZ k' k (src_some _ _ h)
  -- the map Z ↦ (lift Z) ∘ en - Z on V
  let M' : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := LinearMap.funLeft ℝ ℝ en ∘ₗ liftL - LinearMap.id
  have M'_apply : ∀ Z, M' Z = liftL Z ∘ en - Z := fun _ => rfl
  have maps : ∀ Z ∈ V, M' Z ∈ V := by
    intro Z hZ
    rw [M'_apply]
    obtain ⟨X', hX', e⟩ := hend _ (lift_mem Z hZ)
    exact V.sub_mem ((memV _).2 ⟨X', hX', e⟩) hZ
  let M : V →ₗ[ℝ] V := M'.restrict maps
  have inj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ0
    have hZV := Z.2
    have hz : ∀ k, (Z : Fin N → ℝ) k = liftL Z (en k) := by
      intro k
      have := congrArg (fun W : V => (W : Fin N → ℝ) k) hZ0
      simp only [M, LinearMap.restrict_apply, M'_apply, Pi.sub_apply, Function.comp,
        ZeroMemClass.coe_zero, Pi.zero_apply] at this
      linarith
    by_contra hne
    have hex : (Finset.univ.filter (fun k => (Z : Fin N → ℝ) k ≠ 0)).Nonempty := by
      by_contra hem
      apply hne
      ext k
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
      by_contra hk
      exact hem ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (fun k => |(Z : Fin N → ℝ) k|) hex
    have hk0 := (Finset.mem_filter.1 hk).2
    have e := hz k
    rw [liftL_apply] at e
    simp only [liftF] at e
    rcases h : src (en k) with _ | k'
    · rw [h] at e; exact hk0 e
    · rw [h] at e
      simp only at e
      rw [hen] at e
      have hk' : (Z : Fin N → ℝ) k' = ρ * (Z : Fin N → ℝ) k := by
        rw [e]; field_simp
      have hk'0 : (Z : Fin N → ℝ) k' ≠ 0 := by rw [hk']; exact mul_ne_zero hρ0.ne' hk0
      have := hmin k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'0⟩)
      rw [hk', abs_mul, abs_of_pos hρ0] at this
      have hpos : 0 < |(Z : Fin N → ℝ) k| := abs_pos.2 hk0
      nlinarith
  have surj : Function.Surjective M := LinearMap.injective_iff_surjective.1 inj
  intro X hX
  have hY : X ∘ st ∈ V := (memV _).2 ⟨X, hX, rfl⟩
  obtain ⟨Z, hZ⟩ := surj ⟨X ∘ st, hY⟩
  refine ⟨liftL Z, lift_mem Z Z.2, ?_⟩
  have := congrArg Subtype.val hZ
  simp only [M, LinearMap.restrict_apply, M'_apply] at this
  rw [lift_st Z Z.2]
  exact this

end partition

end Takagi
