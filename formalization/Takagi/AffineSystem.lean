import Takagi.PartitionTangent

/-! # Periodic paths of affine transition systems on tori

A labelled transition system whose states are points of `𝕋ᴺ` and whose edges are
integer-affine relations (with auxiliary variables). If every edge equation is,
in normalized coordinates, an equality between two variables, and the end state
of an edge is normalized by a factor `R⁻¹ < 1`, then the existence of a
bi-infinite path implies the existence of a periodic path (§8, Lemmas 8.2–8.3).

The proof stabilizes the sets of states admitting long forward paths, decomposes
them into finitely many pieces, follows a cycle of pieces, and closes it with
the tangent lemma `partSub_end_sub_start`. -/

noncomputable section
namespace Takagi
open Set Module

set_option linter.unusedSectionVars false

section normEq
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An integer vector which is, in normalized coordinates, a multiple of a difference of
two coordinate vectors. -/
def NormEq (sc : ι → ℝ) (k : ι → ℤ) : Prop :=
  ∃ a b : ι, ∃ r : ℝ, ∀ i, (k i : ℝ) = r * (sc a * (if i = a then 1 else 0) - sc b * (if i = b then 1 else 0))

theorem dotR_of_rep {sc : ι → ℝ} {k : ι → ℤ} {a b : ι} {r : ℝ}
    (h : ∀ i, (k i : ℝ) = r * (sc a * (if i = a then 1 else 0) - sc b * (if i = b then 1 else 0)))
    (X : ι → ℝ) : dotR k X = r * (sc a * X a - sc b * X b) := by
  unfold dotR
  simp_rw [h]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The relation of a family of normalized equations. -/
def eqRel (sc : ι → ℝ) (S : Finset ((ι → ℤ) × PhaseCircle)) (a b : ι) : Prop :=
  ∃ q ∈ S, ∃ r : ℝ, r ≠ 0 ∧
    ∀ i, (q.1 i : ℝ) = r * (sc a * (if i = a then 1 else 0) - sc b * (if i = b then 1 else 0))

theorem tang_eq_partSub {sc : ι → ℝ} {S : Finset ((ι → ℤ) × PhaseCircle)}
    (hS : ∀ q ∈ S, NormEq sc q.1) : tang S = partSub sc (eqRel sc S) := by
  ext X; constructor
  · intro hX a b ⟨q, hq, r, hr, rep⟩
    have := hX q hq
    rw [dotR_of_rep rep] at this
    have := (mul_eq_zero.1 this).resolve_left hr
    linarith
  · intro hX q hq
    obtain ⟨a, b, r, rep⟩ := hS q hq
    rw [dotR_of_rep rep]
    by_cases hr : r = 0
    · rw [hr, zero_mul]
    · rw [hX a b ⟨q, hq, r, hr, rep⟩, sub_self, mul_zero]

theorem partSub_smul_scale {sc : ι → ℝ} {E : ι → ι → Prop} {c : ℝ} (hc : c ≠ 0) :
    partSub (fun i => c * sc i) E = partSub sc E := by
  ext X; constructor
  · intro h a b hab
    have := h a b hab
    simp only [mul_assoc] at this
    exact mul_left_cancel₀ hc this
  · intro h a b hab
    simp only [mul_assoc]; rw [h a b hab]

end normEq

section pullback
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Pullback of an equation along a map of variables. -/
noncomputable def pullEq (φ : ι → κ) (k : ι → ℤ) : κ → ℤ := fun v => ∑ e, if φ e = v then k e else 0

theorem dotT_pullEq (φ : ι → κ) (k : ι → ℤ) (y : κ → PhaseCircle) :
    dotT (pullEq φ k) y = dotT k (y ∘ φ) := by
  unfold dotT pullEq
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ite_smul]

theorem dotR_pullEq (φ : ι → κ) (k : ι → ℤ) (Y : κ → ℝ) :
    dotR (pullEq φ k) Y = dotR k (Y ∘ φ) := by
  unfold dotR pullEq
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ite_mul]

theorem normEq_pullEq [DecidableEq ι] {φ : ι → κ} {sc : ι → ℝ} {sc' : κ → ℝ}
    {c : ℝ} (hc : c ≠ 0) (hsc : ∀ e, sc' (φ e) = c * sc e) {k : ι → ℤ} (h : NormEq sc k) :
    NormEq sc' (pullEq φ k) := by
  obtain ⟨a, b, r, rep⟩ := h
  refine ⟨φ a, φ b, r / c, fun v => ?_⟩
  have key : ∀ e, ((if φ e = v then k e else 0 : ℤ) : ℝ) =
      r * (sc a * (if e = a ∧ φ a = v then 1 else 0) - sc b * (if e = b ∧ φ b = v then 1 else 0)) := by
    intro e
    by_cases he : φ e = v
    · rw [if_pos he, rep]
      by_cases ha : e = a <;> by_cases hb : e = b <;> simp_all
    · rw [if_neg he]
      have ha : ¬ (e = a ∧ φ a = v) := fun ⟨h1, h2⟩ => he (h1 ▸ h2)
      have hb : ¬ (e = b ∧ φ b = v) := fun ⟨h1, h2⟩ => he (h1 ▸ h2)
      simp [ha, hb]
  unfold pullEq
  rw [Int.cast_sum]
  simp_rw [key]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [hsc, hsc]
  have ha' : (v = φ a) ↔ (φ a = v) := eq_comm
  have hb' : (v = φ b) ↔ (φ b = v) := eq_comm
  by_cases ha : φ a = v <;> by_cases hb : φ b = v <;>
    simp only [ha', hb', ha, hb, if_true, if_false, mul_one, mul_zero, sub_zero, zero_sub] <;>
    field_simp <;> ring

end pullback

section system
variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
variable {Lab Sch : Type*} [Fintype Lab] [DecidableEq Lab] [Fintype Sch] [DecidableEq Sch]

/-- Edge variables: start state, end state and auxiliary variables. -/
abbrev EVar (N : ℕ) (A : Type*) := Fin N ⊕ Fin N ⊕ A

/-- The vector of edge variables. -/
def evec (x y : Fin N → PhaseCircle) (z : A → PhaseCircle) : EVar N A → PhaseCircle :=
  Sum.elim x (Sum.elim y z)

/-- A labelled transition system with integer-affine edges. -/
structure AffSys (N : ℕ) (A Lab Sch : Type*) [Fintype A] where
  lab0 : Sch → Lab
  lab1 : Sch → Lab
  eqs : Sch → Finset ((EVar N A → ℤ) × PhaseCircle)

/-- Normalized scales of the edge variables. -/
def escale (R : ℝ) (σ : A → ℝ) : EVar N A → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => R⁻¹) σ)

/-- Path variables of length `n`: states at times `0, …, n` and auxiliary variables at
edges `0, …, n-1`. -/
abbrev PVar (N : ℕ) (A : Type*) (n : ℕ) := (Fin (n+1) × Fin N) ⊕ (Fin n × A)

/-- Normalized scales of path variables. -/
def pscale (R : ℝ) (σ : A → ℝ) (n : ℕ) : PVar N A n → ℝ :=
  Sum.elim (fun p => (R ^ (p.1 : ℕ))⁻¹) (fun p => (R ^ (p.1 : ℕ))⁻¹ * σ p.2)

/-- The variables of edge `j` inside a path. -/
def evar {n : ℕ} (j : Fin n) : EVar N A → PVar N A n :=
  Sum.elim (fun k => Sum.inl (j.castSucc, k)) (Sum.elim (fun k => Sum.inl (j.succ, k)) (fun a => Sum.inr (j, a)))

theorem evar_injective {n : ℕ} (j : Fin n) : Function.Injective (evar (N := N) (A := A) j) := by
  intro e e' h
  rcases e with k | k | a <;> rcases e' with k' | k' | a' <;>
    simp_all [evar, Fin.ext_iff, Prod.ext_iff]

theorem pscale_evar {R : ℝ} (σ : A → ℝ) {n : ℕ} (j : Fin n) (e : EVar N A) :
    pscale R σ n (evar j e) = (R ^ (j : ℕ))⁻¹ * escale R σ e := by
  rcases e with k | k | a <;> simp [evar, pscale, escale, pow_succ, mul_comm]

namespace AffSys
variable (S : AffSys N A Lab Sch)

/-- A bi-infinite path. -/
def IsPath (s : ℤ → Sch) (x : ℤ → Fin N → PhaseCircle) (z : ℤ → A → PhaseCircle) : Prop :=
  ∀ j, S.lab1 (s j) = S.lab0 (s (j+1)) ∧ evec (x j) (x (j+1)) (z j) ∈ affSet (S.eqs (s j))

/-- Equations of a finite path with word `w`. -/
def pathEqs {n : ℕ} (w : Fin n → Sch) : Finset ((PVar N A n → ℤ) × PhaseCircle) :=
  Finset.univ.biUnion (fun j => (S.eqs (w j)).image (fun q => (pullEq (evar j) q.1, q.2)))

/-- Paths of word `w`. -/
def pathSet {n : ℕ} (w : Fin n → Sch) : Set (PVar N A n → PhaseCircle) := affSet (S.pathEqs w)

theorem mem_pathSet {n : ℕ} {w : Fin n → Sch} {y : PVar N A n → PhaseCircle} :
    y ∈ S.pathSet w ↔ ∀ j, y ∘ evar j ∈ affSet (S.eqs (w j)) := by
  constructor
  · intro h j q hq
    have := h _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨q, hq, rfl⟩⟩)
    rwa [dotT_pullEq] at this
  · intro h q hq
    obtain ⟨j, -, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    rw [dotT_pullEq]; exact h j q' hq'

/-- Words whose consecutive labels match. -/
def Valid {n : ℕ} (w : Fin n → Sch) : Prop := ∀ j : ℕ, ∀ h : j + 1 < n,
  S.lab1 (w ⟨j, by omega⟩) = S.lab0 (w ⟨j+1, h⟩)

/-- Start state of a path. -/
def startV {n : ℕ} (k : Fin N) : PVar N A n := Sum.inl (0, k)

/-- Second state of a path. -/
def secV {n : ℕ} (k : Fin N) : PVar N A (n+1) := Sum.inl (1, k)

/-- States admitting a forward path of length `n+1` from label `λ`. -/
def fwd (n : ℕ) (lab : Lab) : Set (Fin N → PhaseCircle) :=
  ⋃ w ∈ {w : Fin (n+1) → Sch | S.Valid w ∧ S.lab0 (w 0) = lab},
    (fun y : PVar N A (n+1) → PhaseCircle => y ∘ startV) '' S.pathSet w

theorem normEq_pathEqs {R : ℝ} (hR : R ≠ 0) {σ : A → ℝ}
    (hnorm : ∀ s, ∀ q ∈ S.eqs s, NormEq (escale R σ) q.1) {n : ℕ} (w : Fin n → Sch) :
    ∀ q ∈ S.pathEqs w, NormEq (pscale R σ n) q.1 := by
  intro q hq
  obtain ⟨j, -, hq⟩ := Finset.mem_biUnion.1 hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
  exact normEq_pullEq (inv_ne_zero (pow_ne_zero _ hR))
    (pscale_evar σ j) (hnorm _ q' hq')

/-! ### Truncation and shift of paths -/

/-- Variables of a path of length `n` inside a path of length `n+1` (initial part). -/
def truncV {n : ℕ} : PVar N A n → PVar N A (n+1) :=
  Sum.elim (fun p => Sum.inl (p.1.castSucc, p.2)) (fun p => Sum.inr (p.1.castSucc, p.2))

/-- Variables of a path of length `n` inside a path of length `n+1` (final part). -/
def shiftV {n : ℕ} : PVar N A n → PVar N A (n+1) :=
  Sum.elim (fun p => Sum.inl (p.1.succ, p.2)) (fun p => Sum.inr (p.1.succ, p.2))

theorem truncV_evar {n : ℕ} (j : Fin n) :
    truncV ∘ evar (N := N) (A := A) j = evar j.castSucc := by
  funext e; rcases e with k | k | a <;> simp [truncV, evar, Fin.succ_castSucc]

theorem shiftV_evar {n : ℕ} (j : Fin n) :
    shiftV ∘ evar (N := N) (A := A) j = evar j.succ := by
  funext e; rcases e with k | k | a <;> simp [shiftV, evar, Fin.succ_castSucc]

theorem pathSet_trunc {n : ℕ} {w : Fin (n+1) → Sch} {y : PVar N A (n+1) → PhaseCircle}
    (hy : y ∈ S.pathSet w) : y ∘ truncV ∈ S.pathSet (w ∘ Fin.castSucc) := by
  rw [mem_pathSet] at hy ⊢
  intro j
  have := hy j.castSucc
  rwa [← truncV_evar, ← Function.comp_assoc] at this

theorem pathSet_shift {n : ℕ} {w : Fin (n+1) → Sch} {y : PVar N A (n+1) → PhaseCircle}
    (hy : y ∈ S.pathSet w) : y ∘ shiftV ∈ S.pathSet (w ∘ Fin.succ) := by
  rw [mem_pathSet] at hy ⊢
  intro j
  have := hy j.succ
  rwa [← shiftV_evar, ← Function.comp_assoc] at this

theorem valid_trunc {n : ℕ} {w : Fin (n+1) → Sch} (hw : S.Valid w) : S.Valid (w ∘ Fin.castSucc) :=
  fun j h => hw j (by omega)

theorem valid_shift {n : ℕ} {w : Fin (n+1) → Sch} (hw : S.Valid w) : S.Valid (w ∘ Fin.succ) :=
  fun j h => hw (j+1) (by omega)

theorem fwd_succ_subset (n : ℕ) (lab : Lab) : S.fwd (n+1) lab ⊆ S.fwd n lab := by
  intro x hx
  obtain ⟨w, ⟨hw, hl⟩, y, hy, rfl⟩ := mem_iUnion₂.1 hx
  refine mem_iUnion₂.2 ⟨w ∘ Fin.castSucc, ⟨S.valid_trunc hw, hl⟩, y ∘ truncV, S.pathSet_trunc hy, ?_⟩
  rfl

theorem fwd_antitone (lab : Lab) : Antitone (fun n => S.fwd n lab) :=
  antitone_nat_of_succ_le fun n => S.fwd_succ_subset n lab

theorem sec_mem_fwd {n : ℕ} {w : Fin (n+2) → Sch} (hw : S.Valid w) {y : PVar N A (n+2) → PhaseCircle}
    (hy : y ∈ S.pathSet w) : y ∘ secV ∈ S.fwd n (S.lab1 (w 0)) := by
  refine mem_iUnion₂.2 ⟨w ∘ Fin.succ, ⟨S.valid_shift hw, (hw 0 (by omega)).symm⟩, y ∘ shiftV,
    S.pathSet_shift hy, ?_⟩
  rfl

/-! ### Finite decompositions -/

/-- Translates covering the paths of a word. -/
def pcov {n : ℕ} (w : Fin n → Sch) : Finset (PVar N A n → PhaseCircle) :=
  Classical.choose (affSet_finite_cover (S.pathEqs w))

/-- Tangent space of the paths of a word. -/
def ptang {n : ℕ} (w : Fin n → Sch) : Submodule ℝ (PVar N A n → ℝ) := tang (S.pathEqs w)

theorem pcov_mem {n : ℕ} {w : Fin n → Sch} {y : PVar N A n → PhaseCircle} (hy : y ∈ S.pcov w) :
    y ∈ S.pathSet w :=
  (Classical.choose_spec (affSet_finite_cover (S.pathEqs w))).1 y hy

theorem pathSet_eq_cover {n : ℕ} (w : Fin n → Sch) :
    S.pathSet w = ⋃ y ∈ S.pcov w, piece y (S.ptang w) :=
  (Classical.choose_spec (affSet_finite_cover (S.pathEqs w))).2

theorem piece_subset_pathSet {n : ℕ} {w : Fin n → Sch} {y : PVar N A n → PhaseCircle}
    (hy : y ∈ S.pathSet w) : piece y (S.ptang w) ⊆ S.pathSet w :=
  piece_subset_affSet hy

/-- The start-projection of a piece of paths. -/
def startPiece {n : ℕ} (w : Fin (n+1) → Sch) (y : PVar N A (n+1) → PhaseCircle) :
    Set (Fin N → PhaseCircle) :=
  piece (y ∘ startV) ((S.ptang w).map (LinearMap.funLeft ℝ ℝ startV))

theorem startPiece_eq {n : ℕ} (w : Fin (n+1) → Sch) (y : PVar N A (n+1) → PhaseCircle) :
    S.startPiece w y = (fun y : PVar N A (n+1) → PhaseCircle => y ∘ startV) '' piece y (S.ptang w) :=
  (image_comp_piece _ _ _).symm

open Classical in
theorem fwd_eq (n : ℕ) (lab : Lab) :
    S.fwd n lab = ⋃ p ∈ (Finset.univ.filter (fun w : Fin (n+1) → Sch => S.Valid w ∧ S.lab0 (w 0) = lab)).sigma
      (fun w => S.pcov w), S.startPiece p.1 p.2 := by
  ext x; constructor
  · intro hx
    obtain ⟨w, hw, y, hy, rfl⟩ := mem_iUnion₂.1 hx
    rw [pathSet_eq_cover] at hy
    obtain ⟨y', hy', hyy'⟩ := mem_iUnion₂.1 hy
    refine mem_iUnion₂.2 ⟨⟨w, y'⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩, hy'⟩, ?_⟩
    rw [startPiece_eq]; exact ⟨y, hyy', rfl⟩
  · intro hx
    obtain ⟨⟨w, y'⟩, hp, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨hw, hy'⟩ := Finset.mem_sigma.1 hp
    rw [startPiece_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact mem_iUnion₂.2 ⟨w, (Finset.mem_filter.1 hw).2, y,
      S.piece_subset_pathSet (S.pcov_mem hy') hy, rfl⟩

theorem fwd_finPieces (n : ℕ) (lab : Lab) : FinPieces (S.fwd n lab) := by
  classical
  refine ⟨((Finset.univ.filter (fun w : Fin (n+1) → Sch => S.Valid w ∧ S.lab0 (w 0) = lab)).sigma
    (fun w => S.pcov w)).image (fun p => S.startPiece p.1 p.2), ?_, ?_⟩
  · intro C hC
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hC
    exact ⟨_, _, rfl⟩
  · rw [fwd_eq]
    ext x; simp only [mem_iUnion, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨p, hp, hx⟩; exact ⟨_, ⟨p, hp, rfl⟩, hx⟩
    · rintro ⟨C, ⟨p, hp, rfl⟩, hx⟩; exact ⟨p, hp, hx⟩

/-! ### Closing a cycle -/

theorem ptang_eq_partSub {R : ℝ} (hR : R ≠ 0) {σ : A → ℝ}
    (hnorm : ∀ s, ∀ q ∈ S.eqs s, NormEq (escale R σ) q.1) {n : ℕ} (w : Fin n → Sch) :
    S.ptang w = partSub (pscale R σ n) (eqRel (pscale R σ n) (S.pathEqs w)) :=
  tang_eq_partSub (S.normEq_pathEqs hR hnorm w)

theorem pscale_startV (R : ℝ) (σ : A → ℝ) {n : ℕ} (k : Fin N) :
    pscale R σ n (startV (A := A) k) = 1 := by simp [pscale, startV]

theorem pscale_secV (R : ℝ) (σ : A → ℝ) {n : ℕ} (k : Fin N) :
    pscale R σ (n+1) (secV (A := A) k) = R⁻¹ := by simp [pscale, secV]

theorem evec_evar_zero {n : ℕ} (y : PVar N A (n+1) → PhaseCircle) :
    y ∘ evar 0 = evec (y ∘ startV) (y ∘ secV) (fun a => y (Sum.inr (0, a))) := by
  funext e; rcases e with k | k | a <;> rfl

theorem int_emod_succ {p : ℕ} (hp : 0 < p) (j : ℤ) :
    ((j + 1) % (p:ℤ)).toNat = if (j % (p:ℤ)).toNat + 1 < p then (j % (p:ℤ)).toNat + 1 else 0 := by
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have h0 := Int.emod_nonneg j hp'.ne'
  have h1 := Int.emod_lt_of_pos j hp'
  have e : (j + 1) % (p:ℤ) = (j % p + 1) % p := (Int.emod_add_emod j p 1).symm
  rw [e]
  split_ifs with h
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · have : j % (p:ℤ) + 1 = p := by omega
    rw [this, Int.emod_self]; rfl

/-- **Closing a cycle of pieces.** -/
theorem cycle_closes {R : ℝ} (hR : 1 < R) {σ : A → ℝ} (hσ : ∀ a, σ a ≠ 0)
    (hnorm : ∀ s, ∀ q ∈ S.eqs s, NormEq (escale R σ) q.1)
    {n0 p : ℕ} (hp : 0 < p)
    (kz : ℕ → Fin N → PhaseCircle) (KV : ℕ → Submodule ℝ (Fin N → ℝ))
    (we : ℕ → Fin (n0+2) → Sch) (ye : ℕ → PVar N A (n0+2) → PhaseCircle)
    (hkz : kz p = kz 0) (hKV : KV p = KV 0) (hwe : ∀ t, we (t + p) = we t)
    (hye : ∀ t, ye t ∈ S.pathSet (we t))
    (hb : ∀ t, piece (kz t) (KV t) ⊆ S.startPiece (we t) (ye t))
    (hc : ∀ t, piece (ye t ∘ secV) ((S.ptang (we t)).map (LinearMap.funLeft ℝ ℝ secV)) ⊆
      piece (kz (t+1)) (KV (t+1)))
    (hlab : ∀ t, S.lab1 (we t 0) = S.lab0 (we (t+1) 0)) :
    ∃ s x z, S.IsPath s x z ∧ ∀ j : ℤ, s (j + p) = s j ∧ x (j + p) = x j ∧ z (j + p) = z j := by
  classical
  have R0 : (0:ℝ) < R := zero_lt_one.trans hR
  set Pt : ℕ → Submodule ℝ (PVar N A (n0+2) → ℝ) := fun t => S.ptang (we t) with hPt
  have hbT : ∀ t, KV t ≤ (Pt t).map (LinearMap.funLeft ℝ ℝ startV) := fun t =>
    le_of_piece_subset (hb t)
  have hcT : ∀ t, (Pt t).map (LinearMap.funLeft ℝ ℝ secV) ≤ KV (t+1) := fun t =>
    le_of_piece_subset (hc t)
  -- the configuration space
  let I := Fin p × PVar N A (n0+2)
  let sc : I → ℝ := fun i => (R ^ (i.1 : ℕ))⁻¹ * pscale R σ (n0+2) i.2
  let E : I → I → Prop := fun i i' =>
    (i.1 = i'.1 ∧ eqRel (pscale R σ (n0+2)) (S.pathEqs (we i.1)) i.2 i'.2) ∨
      ((i'.1 : ℕ) = i.1 + 1 ∧ ∃ k, i.2 = secV k ∧ i'.2 = startV k)
  have hsc : ∀ i, sc i ≠ 0 := by
    rintro ⟨t, v⟩
    rcases v with ⟨q, k⟩ | ⟨q, a⟩ <;> simp [sc, pscale, R0.ne', hσ]
  have memT : ∀ X : I → ℝ, X ∈ partSub sc E ↔
      (∀ t : Fin p, (fun v => X (t, v)) ∈ Pt t) ∧
      (∀ t t' : Fin p, (t' : ℕ) = t + 1 → ∀ k, X (t, secV k) = X (t', startV k)) := by
    intro X
    constructor
    · intro hX
      refine ⟨fun t => ?_, fun t t' htt' k => ?_⟩
      · show _ ∈ S.ptang (we t)
        rw [S.ptang_eq_partSub R0.ne' hnorm]
        intro a b hab
        have := hX (t, a) (t, b) (Or.inl ⟨rfl, hab⟩)
        simp only [sc, mul_assoc] at this
        exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ R0.ne')) this
      · have := hX (t, secV k) (t', startV k) (Or.inr ⟨htt', k, rfl, rfl⟩)
        simp only [sc, pscale_secV, pscale_startV, htt', pow_succ, mul_inv, mul_one] at this
        exact mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero _ R0.ne')) (inv_ne_zero R0.ne')) this
    · rintro ⟨h1, h2⟩ ⟨t, a⟩ ⟨t', b⟩ hE
      rcases hE with ⟨htt, hab⟩ | ⟨htt, k, ha, hb⟩
      · simp only at htt hab
        subst htt
        have : (fun v => X (t, v)) ∈ S.ptang (we t) := h1 t
        rw [S.ptang_eq_partSub R0.ne' hnorm] at this
        have := this a b hab
        simp only [sc, mul_assoc]; rw [this]
      · simp only at htt ha hb
        subst ha hb
        simp only [sc, pscale_secV, pscale_startV, htt, pow_succ, mul_inv, mul_one]
        rw [h2 t t' htt k]
  set T' := partSub sc E with hT'
  have p1 : p - 1 < p := by omega
  let t0 : Fin p := ⟨0, hp⟩
  let tl : Fin p := ⟨p - 1, p1⟩
  let st : Fin N → I := fun k => (t0, startV k)
  let en : Fin N → I := fun k => (tl, secV k)
  have hst : ∀ k, sc (st k) = 1 := by intro k; simp [sc, st, t0, pscale_startV]
  have hen : ∀ k, sc (en k) = (R^p)⁻¹ := by
    intro k; simp only [sc, en, tl, pscale_secV]
    rw [← mul_inv, ← pow_succ, Nat.sub_add_cancel hp]
  -- successive extension of initial tangent vectors
  have ext : ∀ Y ∈ KV 0, ∃ X ∈ T', X ∘ st = Y := by
    intro Y hY
    let g : ℕ → (Fin N → ℝ) → PVar N A (n0+2) → ℝ := fun t Z =>
      if h : ∃ X ∈ Pt t, X ∘ startV = Z then h.choose else 0
    have hg : ∀ t, ∀ Z ∈ KV t, g t Z ∈ Pt t ∧ g t Z ∘ startV = Z := by
      intro t Z hZ
      have h : ∃ X ∈ Pt t, X ∘ startV = Z := by
        obtain ⟨X, hX, e⟩ := Submodule.mem_map.1 (hbT t hZ)
        exact ⟨X, hX, e⟩
      simp only [g, dif_pos h]
      exact h.choose_spec
    let Ys : ℕ → Fin N → ℝ := fun t => Nat.rec Y (fun t Z => g t Z ∘ secV) t
    have hYs : ∀ t, Ys (t+1) = g t (Ys t) ∘ secV := fun t => rfl
    have hYK : ∀ t, Ys t ∈ KV t := by
      intro t; induction t with
      | zero => exact hY
      | succ t ih =>
        rw [hYs]
        exact hcT t (Submodule.mem_map.2 ⟨g t (Ys t), (hg t _ ih).1, rfl⟩)
    refine ⟨fun i => g i.1 (Ys i.1) i.2, (memT _).2 ⟨fun t => (hg t _ (hYK t)).1, ?_⟩, ?_⟩
    · intro t t' htt' k
      simp only
      rw [htt']
      have e1 : g (↑t) (Ys ↑t) (secV k) = Ys (t + 1) k := by rw [hYs]; rfl
      rw [e1]
      exact (congrFun (hg (t+1) _ (hYK (t+1))).2 k).symm
    · funext k
      exact congrFun (hg 0 _ (hYK 0)).2 k
  have hendT : ∀ X ∈ T', X ∘ en ∈ KV 0 := by
    intro X hX
    have h1 := ((memT X).1 hX).1 tl
    have := hcT tl (Submodule.mem_map.2 ⟨_, h1, rfl⟩)
    have e : (tl : ℕ) + 1 = p := by simp only [tl]; omega
    rw [e, hKV] at this
    exact this
  have hend : ∀ X ∈ T', ∃ X' ∈ T', X' ∘ st = X ∘ en := fun X hX => ext _ (hendT X hX)
  have J := partSub_end_sub_start hsc (by positivity : (0:ℝ) < (R^p)⁻¹)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hR hp.ne')) hst hen hend
  -- a base configuration following the cycle
  let c : ℕ → (Fin N → PhaseCircle) → PVar N A (n0+2) → PhaseCircle := fun t x =>
    if h : ∃ y ∈ piece (ye t) (Pt t), y ∘ startV = x then h.choose else 0
  have hcmem : ∀ t, ∀ x ∈ piece (kz t) (KV t), c t x ∈ piece (ye t) (Pt t) ∧ c t x ∘ startV = x := by
    intro t x hx
    have h : ∃ y ∈ piece (ye t) (Pt t), y ∘ startV = x := by
      have := hb t hx
      rw [startPiece_eq] at this
      obtain ⟨y, hy, e⟩ := this
      exact ⟨y, hy, e⟩
    simp only [c, dif_pos h]; exact h.choose_spec
  let stt : ℕ → Fin N → PhaseCircle := fun t => Nat.rec (kz 0) (fun t x => c t x ∘ secV) t
  have hstt : ∀ t, stt (t+1) = c t (stt t) ∘ secV := fun t => rfl
  have hsttK : ∀ t, stt t ∈ piece (kz t) (KV t) := by
    intro t; induction t with
    | zero => exact mem_piece_self _ _
    | succ t ih =>
      rw [hstt]
      apply hc t
      rw [← image_comp_piece]
      exact ⟨_, (hcmem t _ ih).1, rfl⟩
  let b : I → PhaseCircle := fun i => c i.1 (stt i.1) i.2
  have hbend : b ∘ en = stt p := by
    funext k
    have : stt p = stt ((p-1) + 1) := by rw [Nat.sub_add_cancel hp]
    rw [this, hstt]; rfl
  have hbst : b ∘ st = stt 0 := by
    funext k
    exact congrFun (hcmem 0 _ (hsttK 0)).2 k
  have hp_mem : stt p ∈ piece (kz 0) (KV 0) := by rw [← hkz, ← hKV]; exact hsttK p
  obtain ⟨Y, hY, hYe⟩ := piece_sub_mem hp_mem (hsttK 0)
  obtain ⟨X, hX, hXst⟩ := ext (-Y) ((KV 0).neg_mem hY)
  obtain ⟨X', hX', hX'e⟩ := J X hX
  let b' : I → PhaseCircle := fun i => b i + ((X' i : ℝ) : PhaseCircle)
  have hclose : b' ∘ en = b' ∘ st := by
    have : b' ∘ en - b' ∘ st = 0 := by
      have e1 : b' ∘ en = b ∘ en + tpr (X' ∘ en) := rfl
      have e2 : b' ∘ st = b ∘ st + tpr (X' ∘ st) := rfl
      rw [e1, e2, hbend, hbst]
      have : stt p + tpr (X' ∘ en) - (stt 0 + tpr (X' ∘ st)) =
          (stt p - stt 0) + tpr (X' ∘ en - X' ∘ st) := by
        rw [tpr_sub]; abel
      rw [this, hYe, hX'e, hXst, ← tpr_add, add_neg_cancel, tpr_zero]
    exact sub_eq_zero.1 this
  have hD : ∀ t : Fin p, (fun v => b' (t, v)) ∈ S.pathSet (we t) := by
    intro t
    have h1 := (hcmem t _ (hsttK t)).1
    have h2 := ((memT X').1 hX').1 t
    exact S.piece_subset_pathSet (hye t) (piece_add h1 h2)
  have hglue : ∀ t t' : Fin p, (t' : ℕ) = t + 1 → ∀ k, b' (t, secV k) = b' (t', startV k) := by
    intro t t' htt' k
    simp only [b']
    rw [((memT X').1 hX').2 t t' htt' k]
    congr 1
    have e1 : b (t, secV k) = stt (t+1) k := by
      show c t (stt t) (secV k) = _
      rw [hstt]; rfl
    have e2 := congrFun (hcmem t' _ (hsttK t')).2 k
    rw [e1, ← htt']
    exact e2.symm
  -- the periodic path
  have hpz : (0:ℤ) < p := by exact_mod_cast hp
  let tj : ℤ → Fin p := fun j => ⟨(j % (p:ℤ)).toNat, by
    have := Int.emod_lt_of_pos j hpz; have := Int.emod_nonneg j hpz.ne'; omega⟩
  let D : Fin p → PVar N A (n0+2) → PhaseCircle := fun t v => b' (t, v)
  refine ⟨fun j => we (tj j) 0, fun j => D (tj j) ∘ startV, fun j a => D (tj j) (Sum.inr (0, a)), ?_, ?_⟩
  · intro j
    have hnext : D (tj (j+1)) ∘ startV = D (tj j) ∘ secV ∧
        S.lab1 (we (tj j) 0) = S.lab0 (we (tj (j+1)) 0) := by
      have e := int_emod_succ hp j
      by_cases h : (j % (p:ℤ)).toNat + 1 < p
      · have htj : tj (j+1) = ⟨(tj j : ℕ) + 1, h⟩ := Fin.ext (by simp only [tj, e, if_pos h])
        rw [htj]
        exact ⟨funext fun k => (hglue (tj j) _ rfl k).symm, hlab _⟩
      · have htj : tj (j+1) = t0 := Fin.ext (by simp only [tj, t0, e, if_neg h])
        have htl : tj j = tl := Fin.ext (by
          have h0 := Int.emod_nonneg j hpz.ne'
          have h1 := Int.emod_lt_of_pos j hpz
          simp only [tj, tl]; omega)
        rw [htj, htl]
        refine ⟨hclose.symm, ?_⟩
        have := hlab (p - 1)
        rw [Nat.sub_add_cancel hp] at this
        have hw0 : we p = we 0 := by have := hwe 0; rwa [zero_add] at this
        rw [hw0] at this
        exact this
    refine ⟨hnext.2, ?_⟩
    have := (S.mem_pathSet.1 (hD (tj j))) 0
    rw [evec_evar_zero] at this
    show evec (D (tj j) ∘ startV) (D (tj (j+1)) ∘ startV) (fun a => D (tj j) (Sum.inr (0, a))) ∈ _
    rw [hnext.1]
    exact this
  · intro j
    have : tj (j + p) = tj j := Fin.ext (by simp only [tj, Int.add_emod_self])
    simp only [this, and_self]

/-! ### The periodic path theorem -/

theorem exists_stable : ∃ n0, ∀ lab, S.fwd (n0+1) lab = S.fwd n0 lab := by
  have h : ∀ lab, ∃ n, ∀ m ≥ n, S.fwd m lab = S.fwd n lab := fun lab =>
    finPieces_stabilize (S.fwd_antitone lab) (fun n => S.fwd_finPieces n lab)
  choose nl hnl using h
  refine ⟨Finset.univ.sup nl, fun lab => ?_⟩
  have hle := Finset.le_sup (f := nl) (Finset.mem_univ lab)
  rw [hnl lab _ (by omega), hnl lab _ hle]

theorem startPiece_subset_fwd {n : ℕ} {w : Fin (n+1) → Sch} {y : PVar N A (n+1) → PhaseCircle}
    (hw : S.Valid w) (hy : y ∈ S.pathSet w) : S.startPiece w y ⊆ S.fwd n (S.lab0 (w 0)) := by
  rw [startPiece_eq]
  rintro x ⟨y', hy', rfl⟩
  exact mem_iUnion₂.2 ⟨w, ⟨hw, rfl⟩, y', S.piece_subset_pathSet hy hy', rfl⟩

open Classical in
theorem cover_fwd {n : ℕ} {lab : Lab} {x : Fin N → PhaseCircle} {V : Submodule ℝ (Fin N → ℝ)}
    (h : piece x V ⊆ S.fwd n lab) : ∃ w : Fin (n+1) → Sch, ∃ y, S.Valid w ∧ S.lab0 (w 0) = lab ∧
      y ∈ S.pcov w ∧ piece x V ⊆ S.startPiece w y := by
  rw [fwd_eq] at h
  obtain ⟨q, hq, hsub⟩ := piece_subset_of_cover (z := fun q : (Σ _ : Fin (n+1) → Sch, PVar N A (n+1) → PhaseCircle) =>
    q.2 ∘ startV) (W := fun q => (S.ptang q.1).map (LinearMap.funLeft ℝ ℝ startV)) h
  obtain ⟨hw, hy⟩ := Finset.mem_sigma.1 hq
  obtain ⟨-, hv, hl⟩ := Finset.mem_filter.1 hw
  exact ⟨q.1, q.2, hv, hl, hy, hsub⟩

/-- One step out of a piece of the stable set. -/
theorem next_step {n0 : ℕ} (hst : ∀ lab, S.fwd (n0+1) lab = S.fwd n0 lab)
    {w : Fin (n0+1) → Sch} {y : PVar N A (n0+1) → PhaseCircle} (hw : S.Valid w) (hy : y ∈ S.pathSet w) :
    ∃ w' : Fin (n0+2) → Sch, ∃ y' : PVar N A (n0+2) → PhaseCircle,
    ∃ w'' : Fin (n0+1) → Sch, ∃ y'' : PVar N A (n0+1) → PhaseCircle,
      S.Valid w' ∧ y' ∈ S.pathSet w' ∧ S.startPiece w y ⊆ S.startPiece w' y' ∧
      S.lab0 (w' 0) = S.lab0 (w 0) ∧
      S.Valid w'' ∧ y'' ∈ S.pcov w'' ∧ S.lab0 (w'' 0) = S.lab1 (w' 0) ∧
      piece (y' ∘ secV) ((S.ptang w').map (LinearMap.funLeft ℝ ℝ secV)) ⊆ S.startPiece w'' y'' := by
  have h1 := S.startPiece_subset_fwd hw hy
  rw [← hst] at h1
  obtain ⟨w', y', hw', hl', hy', hsub'⟩ := S.cover_fwd h1
  have h2 : piece (y' ∘ secV) ((S.ptang w').map (LinearMap.funLeft ℝ ℝ secV)) ⊆
      S.fwd n0 (S.lab1 (w' 0)) := by
    rw [← image_comp_piece]
    rintro x ⟨y1, hy1, rfl⟩
    exact S.sec_mem_fwd hw' (S.piece_subset_pathSet (S.pcov_mem hy') hy1)
  obtain ⟨w'', y'', hw'', hl'', hy'', hsub''⟩ := S.cover_fwd h2
  exact ⟨w', y', w'', y'', hw', S.pcov_mem hy', hsub', hl', hw'', hy'', hl'', hsub''⟩

/-- **Periodic paths (§8, Theorem 8.1).** If a bi-infinite path exists, a periodic one exists. -/
theorem exists_periodic {R : ℝ} (hR : 1 < R) {σ : A → ℝ} (hσ : ∀ a, σ a ≠ 0)
    (hnorm : ∀ s, ∀ q ∈ S.eqs s, NormEq (escale R σ) q.1)
    {s0 : ℤ → Sch} {x0 : ℤ → Fin N → PhaseCircle} {z0 : ℤ → A → PhaseCircle}
    (hpath : S.IsPath s0 x0 z0) :
    ∃ p : ℕ, 0 < p ∧ ∃ s x z, S.IsPath s x z ∧
      ∀ j : ℤ, s (j + p) = s j ∧ x (j + p) = x j ∧ z (j + p) = z j := by
  classical
  obtain ⟨n0, hst⟩ := S.exists_stable
  let VS : Finset (Σ _ : Fin (n0+1) → Sch, PVar N A (n0+1) → PhaseCircle) :=
    (Finset.univ.filter (fun w => S.Valid w)).sigma (fun w => S.pcov w)
  have memVS : ∀ v ∈ VS, S.Valid v.1 ∧ v.2 ∈ S.pathSet v.1 := by
    intro v hv
    obtain ⟨hw, hy⟩ := Finset.mem_sigma.1 hv
    exact ⟨(Finset.mem_filter.1 hw).2, S.pcov_mem hy⟩
  have hnx : ∀ v : VS, ∃ w' : Fin (n0+2) → Sch, ∃ y' : PVar N A (n0+2) → PhaseCircle, ∃ v' : VS,
      S.Valid w' ∧ y' ∈ S.pathSet w' ∧ S.startPiece v.1.1 v.1.2 ⊆ S.startPiece w' y' ∧
      S.lab0 (w' 0) = S.lab0 (v.1.1 0) ∧ S.lab0 (v'.1.1 0) = S.lab1 (w' 0) ∧
      piece (y' ∘ secV) ((S.ptang w').map (LinearMap.funLeft ℝ ℝ secV)) ⊆ S.startPiece v'.1.1 v'.1.2 := by
    intro v
    obtain ⟨hv1, hv2⟩ := memVS v.1 v.2
    obtain ⟨w', y', w'', y'', hw', hy', hs1, hl1, hw'', hy'', hl2, hs2⟩ := S.next_step hst hv1 hv2
    refine ⟨w', y', ⟨⟨w'', y''⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hw''⟩, hy''⟩⟩,
      hw', hy', hs1, hl1, hl2, hs2⟩
  choose W' Y' nxt hW' using hnx
  -- a vertex
  obtain ⟨v0⟩ : Nonempty VS := by
    let w0 : Fin (n0+1) → Sch := fun t => s0 t
    let y0 : PVar N A (n0+1) → PhaseCircle := Sum.elim (fun q => x0 q.1 q.2) (fun q => z0 q.1 q.2)
    have hv0 : S.Valid w0 := by
      intro j h
      have := (hpath j).1
      simpa [w0] using this
    have hy0 : y0 ∈ S.pathSet w0 := by
      rw [mem_pathSet]
      intro j
      have := (hpath j).2
      have e : y0 ∘ evar j = evec (x0 j) (x0 (j+1)) (z0 j) := by
        funext e; rcases e with k | k | a <;> simp [y0, evar, evec]
      rw [e]; simpa [w0] using this
    rw [pathSet_eq_cover] at hy0
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 hy0
    exact ⟨⟨⟨w0, y⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hv0⟩, hy⟩⟩⟩
  -- a cycle of vertices
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => nxt^[n] v0)
  obtain ⟨i, j, hlt, e⟩ : ∃ i j : ℕ, i < j ∧ nxt^[i] v0 = nxt^[j] v0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, e⟩
    · exact ⟨j, i, h, e.symm⟩
  set p := j - i with hp
  have hp0 : 0 < p := by omega
  set u0 := nxt^[i] v0
  have hper : nxt^[p] u0 = u0 := by
    rw [← Function.iterate_add_apply, show p + i = j by omega]; exact e.symm
  let u : ℕ → VS := fun t => nxt^[t] u0
  have hu : ∀ t, u (t + p) = u t := by
    intro t; simp only [u]; rw [Function.iterate_add_apply, hper]
  have hus : ∀ t, u (t + 1) = nxt (u t) := fun t => Function.iterate_succ_apply' _ _ _
  refine ⟨p, hp0, S.cycle_closes hR hσ hnorm hp0 (fun t => (u t).1.2 ∘ startV)
    (fun t => (S.ptang (u t).1.1).map (LinearMap.funLeft ℝ ℝ startV)) (fun t => W' (u t)) (fun t => Y' (u t))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have := hu 0; rw [zero_add] at this; simp only [this]
  · have := hu 0; rw [zero_add] at this; simp only [this]
  · intro t; simp only [hu]
  · intro t; exact (hW' (u t)).2.1
  · intro t; exact (hW' (u t)).2.2.1
  · intro t; simp only; rw [hus]; exact (hW' (u t)).2.2.2.2.2
  · intro t; simp only
    rw [← (hW' (u t)).2.2.2.2.1, hus, (hW' (nxt (u t))).2.2.2.1]

end AffSys

end system

end Takagi
