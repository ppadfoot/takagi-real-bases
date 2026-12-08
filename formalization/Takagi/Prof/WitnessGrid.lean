import Takagi.Prof.PLBasic
import Takagi.WitnessGrid
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.Oscillation
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.TransferWindows
import Takagi.Prof.StripMass

/-! Realization of the finite square estimate on a half-open grid. The same
input witnesses every ancestor of its leaf. The estimate applies directly
to the Lebesgue mass of inputs with enough good times. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set MeasureTheory
open scoped ENNReal

private def gridCellAt (a w : ℝ) (i : ℤ) := Ico (a+i*w) (a+i*w+w)

private lemma gridCell_floor {a x w : ℝ} (hw : 0<w) {i : ℤ} :
    x ∈ gridCellAt a w i ↔ ⌊(x-a)/w⌋ = i := by
  rw [Int.floor_eq_iff]
  change (a+↑i*w≤x ∧ x<a+↑i*w+w) ↔ _
  rw [le_div_iff₀ hw,div_lt_iff₀ hw]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

private lemma gridCell_index {a s w x : ℝ} {N : ℕ} (hw : 0<w) (span : (N:ℝ)*w=s)
    (hx : x ∈ Ico a (a+s)) :
    ⌊(x-a)/w⌋ ∈ Finset.Ico (0:ℤ) (N:ℤ) := by
  rw [Finset.mem_Ico]
  refine ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith [hx.1]) hw.le),?_⟩
  apply Int.floor_lt.mpr
  push_cast
  apply (div_lt_iff₀ hw).2
  linarith [hx.2]

private lemma gridCell_parent {a d w : ℝ} {m : ℕ} (hd : 0<d) (hm : 0<m)
    (division : d*m=w) (i : ℤ) :
    gridCellAt a d i ⊆ gridCellAt a w (i/m) := by
  let p := i / (m:ℤ)
  have mp : 0<(m:ℤ) := by exact_mod_cast hm
  have lower : (p:ℝ)*m ≤ (i:ℝ) := by exact_mod_cast Int.ediv_mul_le i mp.ne'
  have upper : (i:ℝ)+1 ≤ ((p:ℝ)+1)*m := by
    exact_mod_cast Int.add_one_le_iff.mpr (Int.lt_ediv_add_one_mul_self i mp)
  intro x hx
  change a+(i:ℝ)*d ≤ x ∧ x<a+i*d+d at hx
  change a+(p:ℝ)*w ≤ x ∧ x<a+p*w+w
  rw [←division]
  constructor
  · linarith [mul_le_mul_of_nonneg_right lower hd.le,hx.1]
  · nlinarith [mul_le_mul_of_nonneg_right upper hd.le,hx.2]

private lemma grid_pairwise (a : ℝ) {w : ℝ} (hw : 0<w) (U : Set ℤ) :
    U.PairwiseDisjoint (gridCellAt a w) := by
  intro i _ j _ ne
  exact disjoint_left.2 fun _ hx hy => ne (((gridCell_floor hw).1 hx).symm.trans ((gridCell_floor hw).1 hy))

open scoped Classical in
/-- A direct mass bound for one physical square. Each input must pass at
least k true return-length tests along its own branch. The retained nodes,
their witnesses and all ancestor counts are constructed in the proof. -/
theorem tent_witness_square_mass {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ B>0, ∀ (V : ℤ → ℝ) (L k m : ℕ) (n : ℕ → ℕ) (w : ℕ → ℝ)
      (N branch : ℕ → ℕ) (a v s τ : ℝ) (E : Set ℝ),
      0<τ → τ≤1 → (∀ j, 0<w j) → (∀ j≤L, (N j:ℝ)*w j=s) →
      (∀ j<L, n (j+1)=n j+m ∧ w (j+1)*branch j=w j ∧ s≤lam^(n j+m)) →
      (∀ j≤L, w j≤(b^(n j))⁻¹ ∧ (b^(n j))⁻¹≤2*w j) →
      (∀ x ∈ E, x ∈ Ico a (a+s) ∧ height tent b lam V x ∈ Ico v (v+s)) →
      (∀ x ∈ E, k ≤ ((Finset.range L).filter (fun j =>
        volume (returnSet tent b lam (shift (physical V b x) (n j)) ((B+1)*lam^m))
          ≤ ENNReal.ofReal (τ/2))).card) →
      volume E ≤ ENNReal.ofReal (s*τ^k) := by
  classical
  obtain ⟨B,hB,square⟩ := tent_square_leaf_length hb hs h1
  refine ⟨B,hB,?_⟩
  intro V L k m n w N branch a v s τ E ht ht1 width span next scale inside gain
  let cell (j : ℕ) := gridCellAt a (w j)
  let level (j : ℕ) := (Finset.Ico (0:ℤ) (N j:ℤ)).filter (fun i => ∃ x ∈ E, x ∈ cell j i)
  let parent (j : ℕ) (i : ℤ) := i/(branch j:ℤ)
  let pass (j : ℕ) (x : ℝ) := volume (returnSet tent b lam (shift (physical V b x) (n j)) ((B+1)*lam^m))
    ≤ ENNReal.ofReal (τ/2)
  let good (j : ℕ) (i : ℤ) := decide (∃ x ∈ E, x ∈ cell j i ∧ pass j x)
  have retained {j i x} (hj : j≤L) (hE : x ∈ E) (hx : x ∈ cell j i) : i ∈ level j := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,x,hE,hx⟩
    rw [←(gridCell_floor (width j)).1 hx]
    exact gridCell_index (width j) (span j hj) (inside x hE).1
  have sub (j : ℕ) (hj : j<L) (i : ℤ) : cell (j+1) i ⊆ cell j (parent j i) := by
    have d := (next j hj).2.1
    have bpos : 0<branch j := by
      by_contra! h
      rw [show branch j=0 by omega] at d
      simp only [Nat.cast_zero,mul_zero] at d
      linarith [width j]
    exact gridCell_parent (width _) bpos d i
  have ancestors {x : ℝ} (hE : x ∈ E) (j : ℕ) (hj : j≤L) (i : ℤ) (hx : x ∈ cell j i) :
      ((Finset.range j).filter (fun t => pass t x)).card ≤ goodAncestors parent good j i := by
    induction j generalizing i with
    | zero => simp [goodAncestors]
    | succ j ih =>
      have prev := ih (by omega) _ (sub j (by omega) i hx)
      have goodIf (h : pass j x) : good j (parent j i)=true :=
        decide_eq_true ⟨x,hE,sub j (by omega) i hx,h⟩
      rw [Finset.range_succ,goodAncestors]
      by_cases ok : pass j x
      · simpa [Finset.filter_insert,ok,goodIf ok] using Nat.add_le_add_right prev 1
      · simp [Finset.filter_insert,ok]; omega
  have constr := square V L k n m w branch (fun j i => a+i*w j) level parent good v s τ
    ht ht1 width next scale
    (fun j _ => grid_pairwise a (width j) _)
    (by
      intro j hj i hi
      obtain ⟨x,hE,hx⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨retained hj.le hE (sub j hj i hx),sub j hj i⟩)
    (by
      intro j _ i hi
      obtain ⟨x,hE,hx⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨x,hx,(inside x hE).2⟩)
    (by
      intro j _ i _ hg
      obtain ⟨x,hE,hx,hp⟩ := of_decide_eq_true hg
      exact ⟨x,hx,(inside x hE).2,hp⟩)
    (by
      intro i hi
      obtain ⟨x,hE,hx⟩ := (Finset.mem_filter.mp hi).2
      exact (gain x hE).trans (ancestors hE L le_rfl i hx))
  have rootCount : (level 0).card ≤ N 0 := by
    simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.Ico (0:ℤ) (N 0:ℤ)))
  have rootLen : ((level 0).card:ℝ)*w 0 ≤ s := (mul_le_mul_of_nonneg_right
    (show ((level 0).card:ℝ) ≤ N 0 by exact_mod_cast rootCount) (width 0).le).trans_eq (span 0 (Nat.zero_le _))
  have cover : E ⊆ ⋃ i ∈ level L, cell L i := by
    intro x hE
    let i := ⌊(x-a)/(w L)⌋
    have hx : x ∈ cell L i := (gridCell_floor (width L)).2 rfl
    exact mem_iUnion₂.mpr ⟨i,retained le_rfl hE hx,hx⟩
  have mass := measure_mono (μ := volume) cover
  rw [measure_biUnion_finset (grid_pairwise a (width L) _) (fun _ _ => measurableSet_Ico)] at mass
  simp only [cell,gridCellAt,Real.volume_Ico,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul] at mass
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)] at mass
  exact mass.trans (ENNReal.ofReal_le_ofReal (constr.trans (mul_le_mul_of_nonneg_right rootLen (pow_nonneg ht.le k))))

end Takagi.Prof