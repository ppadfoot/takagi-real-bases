import Takagi.Prof.PLBasic
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ComplexPlacement
import Takagi.Prof.ComplexRescaling
import Takagi.Prof.ComplexChildren
import Mathlib.Topology.MetricSpace.PiNat

/-! Infinite addresses for the four kink-free complex children. The horizontal
coordinate rotates at every block and the slope is evaluated at the actual
limit of that address. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter
open scoped Topology

abbrev FourAddress := ℕ → Fin 4

structure ComplexSlopeBlocks (c : ℂ) (q : ℝ) where
  n : ℕ
  depth_pos : 0 < n
  κ : ℝ
  radius_pos : 0 < κ
  place : ∀ e>0, ∀ᶠ l : ℕ in atTop, ∀ (U : ℕ → ℝ) (x : ℂ), ∃ y : ℂ,
    Metric.closedBall y (κ*‖c‖^l) ⊆ Metric.ball x e ∧
      ∀ i<l, Disjoint (Metric.closedBall y (κ*‖c‖^l)) (complexKinkLevel c (U i) i)
  δ : ℝ
  width_pos : 0 < δ
  center : (ℕ → ℝ) → Fin 4 → ℂ
  inside (U j) : Metric.closedBall (center U j) (κ*‖c‖^n) ⊆ Metric.ball 0 κ
  clear (U j i) (hi : i<n) :
    Disjoint (Metric.closedBall (center U j) (κ*‖c‖^n)) (complexKinkLevel c (U i) i)
  separate (U j k) (ne : j ≠ k) {x y : ℂ}
    (hx : x ∈ Metric.closedBall (center U j) (κ*‖c‖^n))
    (hy : y ∈ Metric.closedBall (center U k) (κ*‖c‖^n)) :
    δ < |complexSlopeSeries c q U x-complexSlopeSeries c q U y|
  escape (U) (l : Fin 4 → ℝ) (nz : l≠0) : ∃ j, ∀ z ∈ Metric.closedBall (center U j) (κ*‖c‖^n),
    δ*‖l‖ < |complexPlaneValue l z (complexSlopeSeries c q U z)|

theorem exists_complexSlopeBlocks {c : ℂ} {q : ℝ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) (hq : 0<q) (h1 : q<1) :
    Nonempty (ComplexSlopeBlocks c q) := by
  obtain ⟨κ,hκ,place,δ,hδ,ev⟩ := complex_direction_children nz hc irr hq h1
  obtain ⟨n,hn,ok⟩ := ((eventually_gt_atTop 0).and ev).exists
  choose d H using ok
  exact ⟨⟨n,hn,κ,hκ,place,δ,hδ,d,fun U j => ((H U).1 j).1,fun U j => ((H U).1 j).2,
    fun U j k ne _ _ hx hy => (H U).2.1 j k ne _ hx _ hy,fun U => (H U).2.2⟩⟩

namespace ComplexSlopeBlocks
variable {c : ℂ} {q : ℝ} (D : ComplexSlopeBlocks c q)

def phaseAt (U : ℕ → ℝ) (v : FourAddress) : ℕ → (ℕ → ℝ)
  | 0 => U
  | i+1 => let V := phaseAt U v i; complexTailPhase c V D.n (D.center V (v i))

def digitCenter (U : ℕ → ℝ) (v : FourAddress) (i : ℕ) :=
  D.center (D.phaseAt U v i) (v i)

/-- The normalized horizontal coordinate of the infinite branch below level k. -/
def tailPoint (U : ℕ → ℝ) (v : FourAddress) (k : ℕ) : ℂ :=
  ∑' i : ℕ, (c^D.n)^i * D.digitCenter U v (k+i)

private lemma centerBound (U : ℕ → ℝ) (j : Fin 4) :
    ‖D.center U j‖ ≤ D.κ*(1-‖c‖^D.n) := by
  let d := D.center U j
  let r := D.κ*‖c‖^D.n
  have hr : 0 ≤ r := mul_nonneg D.radius_pos.le (pow_nonneg (norm_nonneg _) _)
  have one : ∃ u : ℂ, ‖u‖=1 ∧ ‖d+r • u‖=‖d‖+r := by
    by_cases zero : d=0
    · exact ⟨1,by simp,by simp [zero,norm_smul,Real.norm_of_nonneg hr]⟩
    have pos := norm_pos_iff.mpr zero
    refine ⟨‖d‖⁻¹ • d,by simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),pos.ne'],?_⟩
    rw [smul_smul,show d+(r*‖d‖⁻¹) • d=(1+r*‖d‖⁻¹) • d by rw [add_smul,one_smul],norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  obtain ⟨u,hu,eq⟩ := one
  have mem : d+r • u ∈ Metric.closedBall d r := by
    simp [Metric.mem_closedBall,dist_eq_norm,norm_smul,hu,Real.norm_of_nonneg hr]
  have lt := D.inside U j mem
  rw [Metric.mem_ball,dist_zero_right,eq] at lt
  change ‖d‖ ≤ _
  dsimp [r] at lt
  linarith

private lemma termBound (U : ℕ → ℝ) (v : FourAddress) (k i : ℕ) :
    ‖(c^D.n)^i * D.digitCenter U v (k+i)‖ ≤ (‖c‖^D.n)^i*(D.κ*(1-‖c‖^D.n)) := by
  simp only [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (D.centerBound ..) (by positivity)

private lemma sumCenters (hc : ‖c‖ < 1) (U : ℕ → ℝ) (v : FourAddress) (k : ℕ) :
    Summable (fun i : ℕ => (c^D.n)^i * D.digitCenter U v (k+i)) :=
  ((summable_geometric_of_lt_one (pow_nonneg (norm_nonneg c) D.n)
    (pow_lt_one₀ (norm_nonneg c) hc D.depth_pos.ne')).mul_right (D.κ*(1-‖c‖^D.n))).of_norm_bounded
    _ (D.termBound U v k)

theorem tailPoint_bound (hc : ‖c‖ < 1) (U : ℕ → ℝ) (v : FourAddress) (k : ℕ) :
    ‖D.tailPoint U v k‖ ≤ D.κ := by
  have small := pow_lt_one₀ (norm_nonneg c) hc D.depth_pos.ne'
  have geom := (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg c) D.n) small).mul_right
    (D.κ*(1-‖c‖^D.n))
  calc
    _ ≤ _ := tsum_of_norm_bounded geom (D.termBound U v k)
    _ = D.κ := by field_simp [sub_ne_zero.mpr small.ne']

theorem tailPoint_step (hc : ‖c‖ < 1) (U : ℕ → ℝ) (v : FourAddress) (k : ℕ) :
    D.tailPoint U v k = D.digitCenter U v k + c^D.n*D.tailPoint U v (k+1) := by
  unfold tailPoint
  rw [←(D.sumCenters hc U v k).sum_add_tsum_nat_add 1,Finset.sum_range_one]
  simp only [pow_zero,one_mul,Nat.add_zero,←tsum_mul_left]
  congr 1
  apply tsum_congr; intro i
  rw [pow_succ,show k+(i+1)=k+1+i by omega]; ring

theorem tailPoint_mem (hc : ‖c‖ < 1) (U : ℕ → ℝ) (v : FourAddress) (k : ℕ) :
    D.tailPoint U v k ∈ Metric.closedBall (D.digitCenter U v k) (D.κ*‖c‖^D.n) := by
  rw [D.tailPoint_step hc U v k,Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow,mul_comm D.κ]
  exact mul_le_mul_of_nonneg_left (D.tailPoint_bound hc U v (k+1)) (by positivity)

def tailHeight (U : ℕ → ℝ) (v : FourAddress) (k : ℕ) :=
  complexSlopeSeries c q (D.phaseAt U v k) (D.tailPoint U v k)

theorem tailHeight_step (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 ≤ q) (h1 : q < 1)
    (U : ℕ → ℝ) (v : FourAddress) (k : ℕ) :
    D.tailHeight U v k =
      complexSlopePrefix c q (D.phaseAt U v k) D.n (D.digitCenter U v k) + q^D.n*D.tailHeight U v (k+1) := by
  let V := D.phaseAt U v k
  let a := D.digitCenter U v k
  let J := Metric.closedBall a (D.κ*‖c‖^D.n)
  have hw : a ∈ J := Metric.mem_closedBall_self (mul_nonneg D.radius_pos.le (pow_nonneg (norm_nonneg c) _))
  have H := complexSlopeSeries_rescale hc0 hq h1 V D.n (convex_closedBall a _).isPreconnected
    (D.clear V (v k)) hw (D.tailPoint_step hc U v k ▸ D.tailPoint_mem hc U v k)
  change complexSlopeSeries c q V (D.tailPoint U v k) = _
  rw [D.tailPoint_step hc U v k]; exact H

theorem phaseAt_eq (U : ℕ → ℝ) (v w : FourAddress) (k : ℕ) (h : ∀ i<k, v i=w i) :
    D.phaseAt U v k = D.phaseAt U w k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [phaseAt,ih (fun i hi => h i (by omega)),h k (by omega)]

end ComplexSlopeBlocks
end Takagi.Prof