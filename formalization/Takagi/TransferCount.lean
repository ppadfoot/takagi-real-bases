import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole

/-! The finite counting step in transfer to a prescribed phase. A different
set of scales can give the gain on each surviving path. -/
noncomputable section
namespace Takagi
open Finset
open scoped BigOperators

/-- A window with visit frequency above p has a residue class whose own
visit frequency exceeds p. The residue classes may have different sizes. -/
theorem good_residue_in_window (S : Finset ℕ) (g : ℕ → Bool) (m : ℕ) (hm : 0 < m) (p : ℝ)
    (h : p * S.card < ((S.filter (fun j => g j)).card:ℝ)) :
    ∃ r < m, let T := S.filter (fun j => j % m = r)
             p*T.card < ((T.filter (fun j => g j)).card:ℝ) := by
  let score (j : ℕ) : ℝ := (if g j then 1 else 0)-p
  have H (U : Finset ℕ) : ∑ j ∈ U, score j =
      ((U.filter (fun j => g j)).card:ℝ) - p*U.card := by
    simp [score,sum_sub_distrib,nsmul_eq_mul,mul_comm]
  have pos : 0 < ∑ j ∈ S, score j := by rw [H]; linarith
  obtain ⟨r,hr,hpos⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (t := range m) (w := score) (b := (0:ℝ))
    (fun j (_ : j ∈ S) => mem_range.mpr (Nat.mod_lt j hm)) (by simpa using pos)
  rw [H] at hpos
  exact ⟨r,mem_range.mp hr,sub_pos.mp hpos⟩

/-- Count marked parents along the unique ancestry of a retained interval. -/
def goodAncestors {ι : Type*} (parent : ℕ → ι → ι) (good : ℕ → ι → Bool) : ℕ → ι → ℕ
  | 0, _ => 0
  | j+1, c => goodAncestors parent good j (parent j c) + if good j (parent j c) then 1 else 0

/-- Pathwise pruning. The full branching factor may change with depth and can
equal one. Even the good levels may differ from one surviving leaf to another. -/
theorem transfer_leaf_count {ι : Type*} [DecidableEq ι] (level : ℕ → Finset ι)
    (parent : ℕ → ι → ι) (good : ℕ → ι → Bool) (B : ℕ → ℕ) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (L k : ℕ)
    (maps : ∀ j < L, ∀ c ∈ level (j+1), parent j c ∈ level j)
    (branch : ∀ j < L, ∀ p ∈ level j,
      (((level (j+1)).filter (fun c => parent j c = p)).card : ℝ) ≤
        (B j : ℝ) * if good j p then τ else 1)
    (visits : ∀ c ∈ level L, k ≤ goodAncestors parent good L c) :
    ((level L).card : ℝ) ≤ (level 0).card * (∏ j ∈ range L, (B j : ℝ)) * τ^k := by
  let W (j : ℕ) (c : ι) := τ⁻¹ ^ goodAncestors parent good j c
  have one : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).2 hτ1
  have step (j : ℕ) (hj : j < L) :
      ∑ c ∈ level (j+1), W (j+1) c ≤ (∑ p ∈ level j, W j p) * B j := by
    rw [← sum_fiberwise_of_maps_to (maps j hj),sum_mul]
    apply sum_le_sum
    intro p hp
    let children := (level (j+1)).filter (fun c => parent j c = p)
    have wt : ∀ c ∈ children, W (j+1) c = W j p * (if good j p then τ⁻¹ else 1) := by
      intro c hc
      have eq := (mem_filter.mp hc).2
      simp only [W,goodAncestors,eq,pow_add]
      split <;> simp
    rw [show (∑ c ∈ children, W (j+1) c) =
      children.card * (W j p * (if good j p then τ⁻¹ else 1)) from by
        rw [sum_congr rfl wt,sum_const,nsmul_eq_mul]]
    have count := branch j hj p hp
    change (children.card:ℝ) ≤ _ at count
    have pos : 0 ≤ W j p := pow_nonneg (inv_nonneg.mpr hτ.le) _
    cases g : good j p <;> simp [g] at count ⊢
    · have h : (children.card:ℝ) ≤ B j := by exact_mod_cast count
      nlinarith [mul_le_mul_of_nonneg_right h pos]
    · have h := mul_le_mul_of_nonneg_right count (mul_nonneg pos (inv_nonneg.mpr hτ.le))
      calc
        _ ≤ ((B j:ℝ)*τ)*(W j p*τ⁻¹) := h
        _ = _ := by field_simp; ring
  have total (j : ℕ) (hj : j ≤ L) :
      ∑ p ∈ level j, W j p ≤ (level 0).card * (∏ d ∈ range j, (B d : ℝ)) := by
    induction j with
    | zero => simp [W,goodAncestors]
    | succ j ih =>
      rw [prod_range_succ,← mul_assoc]
      exact (step j (by omega)).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))
  have hl : (level L).card * (τ⁻¹)^k ≤ (level 0).card * (∏ d ∈ range L, (B d : ℝ)) := by
    apply le_trans _ (total L le_rfl)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro c hc
    exact pow_le_pow_right₀ one (visits c hc)
  rw [inv_pow,← div_eq_mul_inv] at hl
  exact (div_le_iff₀ (pow_pos hτ _)).mp hl

end Takagi
