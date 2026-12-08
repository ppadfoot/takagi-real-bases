import Takagi.Prof.PLBasic
import Takagi.TransferWindows
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.Oscillation
import Takagi.TransferCount

/-! The geometric estimate for one subdivision in the transfer argument.
The only data at a retained child are one witness in the vertical interval
and the actual length of that child. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set MeasureTheory

private theorem scale_displacement {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (V : ℤ → ℝ) (n : ℕ) (x y : ℝ) :
    height tent b lam V y - height tent b lam V x =
      lam^n * height tent b lam (shift (physical V b x) n) (b^n*(y-x)) := by
  have H := height_translate tent_lipschitz tent_norm_le hb hs h1 V x (y-x)
  rw [show x+(y-x)=y by ring,height_scale (zero_lt_one.trans hb).ne'
    ((inv_pos.mpr (zero_lt_one.trans hb)).trans hs).ne' _ n] at H
  exact H.symm

private theorem unit_rescale {b : ℝ} (hb : 0 < b) (n : ℕ) {x y a w : ℝ}
    (hx : x ∈ Ico a (a+w)) (hy : y ∈ Ico a (a+w)) (hw : w ≤ (b^n)⁻¹) :
    |b^n*(y-x)| ≤ 1 := by
  have h : |y-x| ≤ w := abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hy.2,hx.1]⟩
  rw [abs_mul,abs_of_pos (pow_pos hb n)]
  simpa [(pow_pos hb n).ne'] using
    (mul_le_mul_of_nonneg_left (h.trans hw) (pow_nonneg hb.le n))

/-- The combined length of every retained child is controlled by one physical
return set evaluated at the parent's witness. This also covers identical
successive grid depths and half-open boundary cells. -/
theorem tent_retained_child_length {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (V : ℤ → ℝ) (n m : ℕ) (x a w d v s : ℝ)
      (left : ℤ → ℝ) (C : Finset ℤ),
      x ∈ Ico a (a+w) → w ≤ (b^n)⁻¹ → d ≤ (b^(n+m))⁻¹ →
      height tent b lam V x ∈ Ico v (v+s) → s ≤ lam^(n+m) →
      (∀ i ∈ C, Ico (left i) (left i+d) ⊆ Ico a (a+w)) →
      (∀ i ∈ C, ∃ z ∈ Ico (left i) (left i+d), height tent b lam V z ∈ Ico v (v+s)) →
      Set.PairwiseDisjoint (↑C : Set ℤ) (fun i => Ico (left i) (left i+d)) →
      (C.card : ENNReal) * ENNReal.ofReal d ≤
        ENNReal.ofReal ((b^n)⁻¹) * volume
          (returnSet tent b lam (shift (physical V b x) n) ((B+1)*lam^m)) := by
  obtain ⟨B,hB,bound⟩ := tent_height_unit_bound hb hs h1
  refine ⟨B,hB,?_⟩
  intro V n m x a w d v s left C hx hw hd hfx hside inside witness disj
  let A := returnSet tent b lam (shift (physical V b x) n) ((B+1)*lam^m)
  let cell (i : ℤ) := Ico (left i) (left i+d)
  let full := ⋃ i ∈ C, cell i
  have hb₀ := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb₀).trans hs
  have cover : full ⊆ (fun y : ℝ => y + (-x)) ⁻¹' ((fun u : ℝ => b^n*u) ⁻¹' A) := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨z,hz,hfz⟩ := witness i hi
    have H := bound (shift (physical V b z) (n+m)) _ (unit_rescale hb₀ (n+m) hz hy hd)
    have U : |height tent b lam V y-height tent b lam V z| ≤ lam^(n+m)*B := by
      rw [scale_displacement hb hs h1 V (n+m),abs_mul,abs_of_pos (pow_pos hl _)]
      exact mul_le_mul_of_nonneg_left H (pow_nonneg hl.le _)
    have W : |height tent b lam V z-height tent b lam V x| ≤ s :=
      abs_le.mpr ⟨by linarith [hfz.1,hfx.2],by linarith [hfx.1,hfz.2]⟩
    have total := abs_sub_le (height tent b lam V y) (height tent b lam V z) (height tent b lam V x)
    have T : |height tent b lam V y-height tent b lam V x| ≤ lam^(n+m)*(B+1) := by linarith
    rw [scale_displacement hb hs h1 V n,abs_mul,abs_of_pos (pow_pos hl _),pow_add] at T
    change |b^n*(y + -x)| ≤ 1 ∧ |height _ _ _ _ (b^n*(y + -x))| ≤ _
    rw [← sub_eq_add_neg]
    refine ⟨unit_rescale hb₀ n hx (inside i hi hy) hw,?_⟩
    apply le_of_mul_le_mul_left _ (pow_pos hl n)
    convert T using 1; ring
  have len : volume full = C.card * ENNReal.ofReal d := by
    change volume (⋃ i ∈ C, cell i) = _
    rw [measure_biUnion_finset disj (fun _ _ => measurableSet_Ico)]
    simp [cell,Real.volume_Ico,nsmul_eq_mul]
  have estimate := measure_mono (μ := volume) cover
  rw [len,measure_preimage_add_right,Real.volume_preimage_mul_left (pow_pos hb₀ n).ne',
    abs_of_pos (inv_pos.mpr (pow_pos hb₀ n))] at estimate
  exact estimate

/-- A square with a pathwise gain. Nodes need not have the same good times.
The hypotheses are on physical return lengths, widths and witnesses on the
graph. The number of surviving intervals is a conclusion. -/
theorem tent_square_leaf_length {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (V : ℤ → ℝ) (L k : ℕ) (n : ℕ → ℕ) (m : ℕ)
      (w : ℕ → ℝ) (fullBranch : ℕ → ℕ) (left : ℕ → ℤ → ℝ)
      (level : ℕ → Finset ℤ) (parent : ℕ → ℤ → ℤ) (good : ℕ → ℤ → Bool)
      (v s τ : ℝ), 0 < τ → τ ≤ 1 →
      (∀ j, 0 < w j) →
      (∀ j < L, n (j+1) = n j + m ∧ w (j+1)*fullBranch j = w j ∧ s ≤ lam^(n j+m)) →
      (∀ j ≤ L, w j ≤ (b^(n j))⁻¹ ∧ (b^(n j))⁻¹ ≤ 2*w j) →
      (let cell (j : ℕ) (i : ℤ) := Ico (left j i) (left j i+w j)
       (∀ j ≤ L, PairwiseDisjoint (↑(level j) : Set ℤ) (cell j)) →
       (∀ j < L, ∀ i ∈ level (j+1), parent j i ∈ level j ∧
         cell (j+1) i ⊆ cell j (parent j i)) →
       (∀ j ≤ L, ∀ i ∈ level j, ∃ z ∈ cell j i, height tent b lam V z ∈ Ico v (v+s)) →
       (∀ j < L, ∀ p ∈ level j, good j p = true →
         ∃ x ∈ cell j p, height tent b lam V x ∈ Ico v (v+s) ∧
           volume (returnSet tent b lam (shift (physical V b x) (n j)) ((B+1)*lam^m))
             ≤ ENNReal.ofReal (τ/2)) →
       (∀ i ∈ level L, k ≤ goodAncestors parent good L i) →
       (level L).card * w L ≤ (level 0).card * w 0 * τ^k) := by
  obtain ⟨B,hB,child⟩ := tent_retained_child_length hb hs h1
  refine ⟨B,hB,?_⟩
  intro V L k n m w fullBranch left level parent good v s τ hτ hτ1 hw next scale
  intro cell disjoint nest witness gain visits
  have branch (j : ℕ) (hj : j < L) (p : ℤ) (hp : p ∈ level j) :
      (((level (j+1)).filter (fun i => parent j i = p)).card : ℝ) ≤
        (fullBranch j : ℝ) * if good j p then τ else 1 := by
    let C := (level (j+1)).filter (fun i => parent j i = p)
    have sub : C ⊆ level (j+1) := Finset.filter_subset _ _
    have below (i : ℤ) (hi : i ∈ C) : cell (j+1) i ⊆ cell j p := by
      simpa only [(Finset.mem_filter.mp hi).2] using (nest j hj i (sub hi)).2
    have sep : PairwiseDisjoint (↑C : Set ℤ) (cell (j+1)) :=
      fun _ hi _ hk ne => disjoint (j+1) hj (sub hi) (sub hk) ne
    obtain ⟨hn,hbgt,hside⟩ := next j hj
    have lw := (hw (j+1)).le
    apply le_of_mul_le_mul_left _ (hw (j+1))
    change w (j+1)*C.card ≤ _
    rw [← mul_assoc,hbgt]
    cases hg : good j p
    · simp only [Bool.false_eq_true,if_false,mul_one]
      have h := measure_mono (μ := volume) (iUnion₂_subset below)
      rw [measure_biUnion_finset sep (fun _ _ => measurableSet_Ico)] at h
      simp only [cell,Real.volume_Ico,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul] at h
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
      simpa [mul_comm] using (ENNReal.ofReal_le_ofReal_iff (hw j).le).mp h
    · simp only [if_true]
      obtain ⟨x,hx,hfx,hret⟩ := gain j hj p hp hg
      have E := child V (n j) m x (left j p) (w j) (w (j+1)) v s (left (j+1)) C
        hx (scale j hj.le).1 (hn ▸ (scale (j+1) hj).1) hfx hside below
        (fun i hi => witness (j+1) hj i (sub hi)) sep
      have D := E.trans (mul_le_mul_left' hret _)
      have bp : 0 < (b^(n j))⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans hb) _)
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul bp.le] at D
      have D' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg bp.le (by positivity))).mp D
      nlinarith [mul_le_mul_of_nonneg_right (scale j hj.le).2 hτ.le]
  have bound := transfer_leaf_count level parent good fullBranch hτ hτ1 L k
    (fun j hj i hi => (nest j hj i hi).1) branch visits
  have scaleProduct (j : ℕ) (hj : j ≤ L) :
      (∏ i ∈ Finset.range j, (fullBranch i:ℝ)) * w j = w 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ,mul_assoc,mul_comm (fullBranch j:ℝ),(next j (by omega)).2.1]
      exact ih (by omega)
  calc
    _ ≤ ((level 0).card * (∏ i ∈ Finset.range L, (fullBranch i:ℝ)) * τ^k) * w L :=
      mul_le_mul_of_nonneg_right bound (hw _).le
    _ = _ := by rw [← scaleProduct L le_rfl]; ring

end Takagi.Prof