import Takagi.ComplexHeightPieces

/-! # Codes of eventually constant sequences

Sequences in a countable alphabet that are eventually equal to a default
letter form a countable set. They are labelled injectively by positive
naturals, all other sequences by `0`. The label and the cut after which a
sequence is constant are measurable for the product σ-algebra. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open Set MeasureTheory

instance instMeasurableSingletonClassSum {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] : MeasurableSingletonClass (β ⊕ γ) := by
  constructor; intro x
  rcases x with x | x
  · have : ({Sum.inl x} : Set (β ⊕ γ)) = Sum.inl '' {x} := by simp
    rw [this]; exact measurableSet_inl_image.2 (measurableSet_singleton x)
  · have : ({Sum.inr x} : Set (β ⊕ γ)) = Sum.inr '' {x} := by simp
    rw [this]; exact measurableSet_inr_image.2 (measurableSet_singleton x)

variable {α : Type*}

/-- A sequence eventually equal to `d`. -/
def EventuallyConst (d : α) (f : ℕ → α) : Prop := ∃ N, ∀ j ≥ N, f j = d

theorem measurableSet_eventuallyConst [MeasurableSpace α] [MeasurableSingletonClass α] (d : α) : MeasurableSet {f : ℕ → α | EventuallyConst d f} := by
  have e : {f : ℕ → α | EventuallyConst d f} = ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j), {f | f j = d} := by
    ext f; simp [EventuallyConst]
  rw [e]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (show MeasurableSet ((fun f : ℕ → α => f j) ⁻¹' {d}) from (measurable_pi_apply j) (measurableSet_singleton d))

theorem countable_eventuallyConst [Countable α] (d : α) : {f : ℕ → α | EventuallyConst d f}.Countable := by
  classical
  let ext (p : Σ N : ℕ, Fin N → α) : ℕ → α := fun j => if h : j < p.1 then p.2 ⟨j, h⟩ else d
  refine (countable_range ext).mono ?_
  rintro f ⟨N, hN⟩
  refine ⟨⟨N, fun i => f i⟩, funext fun j => ?_⟩
  by_cases h : j < N
  · simp [ext, h]
  · simp [ext, h, hN j (not_lt.1 h)]

/-- The first index after which the sequence is constant, `0` if there is none. -/
def codeCut (d : α) (f : ℕ → α) : ℕ := by
  classical
  exact if h : EventuallyConst d f then Nat.find h else 0

theorem codeCut_spec {d : α} {f : ℕ → α} (h : EventuallyConst d f) : ∀ j ≥ codeCut d f, f j = d := by
  classical
  unfold codeCut; rw [dif_pos h]; exact Nat.find_spec h

theorem measurable_codeCut [MeasurableSpace α] [MeasurableSingletonClass α] (d : α) : Measurable (codeCut d) := by
  classical
  apply measurable_to_countable'
  intro n
  let E := {f : ℕ → α | EventuallyConst d f}
  have mE := measurableSet_eventuallyConst d
  let T (N : ℕ) := ⋂ j : ℕ, ⋂ (_ : N ≤ j), {f : ℕ → α | f j = d}
  have mT (N : ℕ) : MeasurableSet (T N) := MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (show MeasurableSet ((fun f : ℕ → α => f j) ⁻¹' {d}) from (measurable_pi_apply j) (measurableSet_singleton d))
  have memT (N : ℕ) (f : ℕ → α) : f ∈ T N ↔ ∀ j ≥ N, f j = d := by simp [T]
  cases n with
  | zero =>
    have e : codeCut d ⁻¹' {0} = Eᶜ ∪ T 0 := by
      ext f
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, memT]
      unfold codeCut
      by_cases h : EventuallyConst d f
      · rw [dif_pos h, Nat.find_eq_zero]; simp [E, h]
      · simp [E, h]
    rw [e]; exact mE.compl.union (mT 0)
  | succ n =>
    have e : codeCut d ⁻¹' {n+1} = T (n+1) \ T n := by
      ext f
      simp only [mem_preimage, mem_singleton_iff, mem_diff, memT]
      unfold codeCut
      by_cases h : EventuallyConst d f
      · rw [dif_pos h, Nat.find_eq_iff]
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, b n (by omega)⟩
        · rintro ⟨a, b⟩
          refine ⟨a, fun m hm hall => b fun j hj => hall j (by omega)⟩
      · rw [dif_neg h]
        constructor
        · intro e; omega
        · rintro ⟨a, _⟩; exact (h ⟨n+1, a⟩).elim
    rw [e]; exact (mT _).diff (mT _)

/-- Injective label of eventually constant sequences by positive naturals. -/
def codeLabel [Countable α] (d : α) (f : ℕ → α) : ℕ := by
  classical
  haveI : Encodable {f : ℕ → α | EventuallyConst d f} := (countable_eventuallyConst d).toEncodable
  exact if h : EventuallyConst d f then Encodable.encode (⟨f, h⟩ : {f : ℕ → α | EventuallyConst d f}) + 1 else 0

theorem codeLabel_pos [Countable α] {d : α} {f : ℕ → α} (h : EventuallyConst d f) : codeLabel d f ≠ 0 := by
  classical
  unfold codeLabel; rw [dif_pos h]; omega

theorem codeLabel_eq_zero [Countable α] {d : α} {f : ℕ → α} (h : ¬ EventuallyConst d f) : codeLabel d f = 0 := by
  classical
  unfold codeLabel; rw [dif_neg h]

theorem eventuallyConst_of_codeLabel [Countable α] {d : α} {f : ℕ → α} (h : codeLabel d f ≠ 0) : EventuallyConst d f := by
  by_contra h'; exact h (codeLabel_eq_zero h')

theorem codeLabel_inj [Countable α] {d : α} {f g : ℕ → α} (e : codeLabel d f = codeLabel d g) (nz : codeLabel d f ≠ 0) :
    f = g := by
  classical
  have hf := eventuallyConst_of_codeLabel nz
  have hg := eventuallyConst_of_codeLabel (e ▸ nz)
  unfold codeLabel at e
  rw [dif_pos hf, dif_pos hg] at e
  have := @Encodable.encode_injective _ (countable_eventuallyConst d).toEncodable _ _ (Nat.succ_injective e)
  exact congrArg Subtype.val this

theorem measurable_codeLabel [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] (d : α) : Measurable (codeLabel d) := by
  classical
  apply measurable_to_countable'
  intro n
  let E := {f : ℕ → α | EventuallyConst d f}
  have mE := measurableSet_eventuallyConst d
  have cE := countable_eventuallyConst d
  cases n with
  | zero =>
    have e : codeLabel d ⁻¹' {0} = Eᶜ := by
      ext f
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
      constructor
      · intro h hf; exact codeLabel_pos hf h
      · intro h; exact codeLabel_eq_zero h
    rw [e]; exact mE.compl
  | succ n =>
    have sub : codeLabel d ⁻¹' {n+1} ⊆ E := fun f hf => eventuallyConst_of_codeLabel (by
      simp only [mem_preimage, mem_singleton_iff] at hf; omega)
    exact (cE.mono sub).measurableSet

end Takagi
