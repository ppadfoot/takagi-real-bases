import Takagi.Prof.PLBasic
import Takagi.DyadicTransfer
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.StripMass
import Takagi.Prof.GoodScales
import Takagi.Prof.WitnessGrid
import Takagi.EmpiricalPhase
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Actual dyadic square masses on an arithmetic progression in the physical
scale window. All mesh sizes and branch counts are computed from b and λ. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set MeasureTheory
open scoped ENNReal

private def meshDepth (b : ℝ) (n : ℕ) := ⌈(n:ℝ)*Real.logb 2 b⌉₊
private def meshSide (K : ℕ) := ((2:ℝ)^K)⁻¹

private lemma exp_log_depth {b : ℝ} (hb : 0<b) (n : ℕ) :
    (2:ℝ)^((n:ℝ)*Real.logb 2 b)=b^n := by
  rw [mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_logb (by norm_num) (by norm_num) hb,
    Real.rpow_natCast]

private lemma mesh_physical_scale {b : ℝ} (hb : 1<b) (n : ℕ) :
    meshSide (meshDepth b n) ≤ (b^n)⁻¹ ∧ (b^n)⁻¹ ≤ 2*meshSide (meshDepth b n) := by
  let t := (n:ℝ)*Real.logb 2 b
  have pos := zero_lt_one.trans hb
  have ht : 0≤t := mul_nonneg (Nat.cast_nonneg _) (Real.logb_pos (by norm_num) hb).le
  have eq := exp_log_depth pos n
  change (2:ℝ)^t=b^n at eq
  have lo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (Nat.le_ceil t)
  have hi := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (Nat.ceil_lt_add_one ht).le
  rw [Real.rpow_natCast,eq] at lo
  rw [Real.rpow_natCast,Real.rpow_add_one (by norm_num),eq] at hi
  change ((2:ℝ)^⌈t⌉₊)⁻¹ ≤ _ ∧ _ ≤ 2*((2:ℝ)^⌈t⌉₊)⁻¹
  constructor
  · exact inv_anti₀ (pow_pos pos _) lo
  · rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    rw [←div_eq_inv_mul,div_le_iff₀ (pow_pos pos _)]
    linarith

private lemma mesh_ratio {d e : ℕ} (h : d≤e) :
    meshSide e * (2:ℝ)^(e-d) = meshSide d := by
  unfold meshSide
  rw [show (2:ℝ)^e = 2^(e-d)*2^d by rw [←pow_add,Nat.sub_add_cancel h]]
  field_simp

private lemma cast_physical_phase {b : ℝ} (hb : b≠0) (V : ℤ → ℝ) (x : ℝ) (n : ℕ) :
    (fun j => ((shift (physical V b x) n j : ℝ):PhaseCircle)) =
      physicalPhase b (fun j => (V j:PhaseCircle)) x n := by
  funext j
  change ((V (j+n)+b^(j+(n:ℤ))*x:ℝ):PhaseCircle)=((V (j+n):ℝ):PhaseCircle)+_
  rw [AddCircle.coe_add,zpow_add₀ hb,zpow_natCast,mul_assoc]
  rfl

open scoped Classical in
/-- For inputs in any half-open square of side 2^(-(K+1)), k successful
visits along a progression in the physical window cost a factor τ^k in
Lebesgue mass. A different set of k times may work at each input. -/
theorem tent_physical_square_mass {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ B>0, ∀ (V : ℤ → ℝ) (K n₀ m L k : ℕ) (a v τ : ℝ) (E : Set ℝ),
      0<τ → τ≤1 →
      (let n (j : ℕ) := n₀+j*m
       let s := ((2:ℝ)^(K+1))⁻¹
       (∀ j≤L, n j ∈ Finset.Ico (windowStart (Real.logb 2 b) K)
         (windowStop (Real.logb 2 lam⁻¹) K)) →
       (∀ x ∈ E, x ∈ Ico a (a+s) ∧ height tent b lam V x ∈ Ico v (v+s)) →
       (∀ x ∈ E, k ≤ ((Finset.range L).filter (fun j =>
         physicalPhase b (fun i => (V i:PhaseCircle)) x (n j) ∈
           returnPhases b lam ((B+1)*lam^m) (ENNReal.ofReal (τ/2)))).card) →
       volume E ≤ ENNReal.ofReal (s*τ^k)) := by
  classical
  obtain ⟨B,hB,grid⟩ := tent_witness_square_mass hb hs h1
  refine ⟨B,hB,?_⟩
  intro V K n₀ m L k a v τ E ht ht1 n s win inside visits
  have bl := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bl).trans hs
  have A := Real.logb_pos (by norm_num : (1:ℝ)<2) hb
  have D := Real.logb_pos (by norm_num : (1:ℝ)<2) ((one_lt_inv₀ lp).2 h1)
  let d (j : ℕ) := meshDepth b (n j)
  let w (j : ℕ) := meshSide (d j)
  let N (j : ℕ) := 2^(d j-(K+1))
  let branch (j : ℕ) := 2^(d (j+1)-d j)
  have window (j : ℕ) (hj : j≤L) := (mem_physical_window A D K (n j)).1 (win j hj)
  have mono (j : ℕ) : d j≤d (j+1) := by
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_right _ A.le
    exact_mod_cast (show n j≤n (j+1) by dsimp [n]; rw [Nat.add_mul,one_mul]; omega)
  have jump (j : ℕ) : n (j+1)=n j+m := by dsimp [n]; ring
  apply grid V L k m n w N branch a v s τ E ht ht1 (fun _ => by dsimp [w,meshSide]; positivity)
  · intro j hj
    simpa [N,w,s,meshSide,mul_comm] using mesh_ratio ((window j hj).1)
  · intro j hj
    refine ⟨jump j,?_,?_⟩
    · simpa [branch,w] using mesh_ratio (mono j)
    · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (window (j+1) hj).2
      rw [exp_log_depth (inv_pos.mpr lp),inv_pow,show (K:ℝ)+1=((K+1:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast] at h
      rw [←jump j]
      change ((2:ℝ)^(K+1))⁻¹ ≤ lam^(n (j+1))
      simpa using inv_anti₀ (inv_pos.mpr (pow_pos lp _)) h
  · exact fun j _ => mesh_physical_scale hb (n j)
  · exact inside
  · intro x hx
    apply (visits x hx).trans
    apply Finset.card_le_card
    intro j hj
    obtain ⟨range,good⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨range,?_⟩
    rw [←cast_physical_phase bl.ne' V x (n j)] at good
    exact ((mem_returnPhases_of_real ..).1 good).le

end Takagi.Prof