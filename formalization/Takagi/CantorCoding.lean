import Takagi.RealChildren
import Mathlib.Topology.MetricSpace.PiNat

/-! Infinite coding of the three real kink-free children. Both coordinates of
the coded graph use the same infinite word. -/
noncomputable section
namespace Takagi
open Set Filter
open scoped Topology

abbrev TernaryAddress := ℕ → Fin 3

/-- Uniform real children at a single positive depth, for every phase. -/
structure RealSlopeBlocks (c q : ℝ) where
  n : ℕ
  depth_pos : 0 < n
  κ : ℝ
  radius_pos : 0 < κ
  place : ∀ e > 0, ∀ᶠ l : ℕ in atTop, ∀ (U : ℕ → ℝ) (x : ℝ), ∃ y : ℝ,
    Metric.closedBall y (κ*|c|^l) ⊆ Metric.ball x e ∧
    ∀ i<l, Disjoint (Metric.closedBall y (κ*|c|^l)) (kinkLattice c (U i) i)
  gap : ℝ
  gap_pos : 0 < gap
  δ : ℝ
  width_pos : 0 < δ
  center : (ℕ → ℝ) → Fin 3 → ℝ
  inside (U j) : Metric.closedBall (center U j) (κ*|c|^n) ⊆ Ioo (-κ) κ
  clear (U j i) (hi : i < n) :
    Disjoint (Metric.closedBall (center U j) (κ*|c|^n)) (kinkLattice c (U i) i)
  separate (U j k) (ne : j ≠ k) {x y : ℝ}
    (hx : x ∈ Metric.closedBall (center U j) (κ*|c|^n))
    (hy : y ∈ Metric.closedBall (center U k) (κ*|c|^n)) :
    gap < |realSlopeSeries c q U x-realSlopeSeries c q U y|
  escape (U) (A B C : ℝ) (norm : |A|+|B|=1) :
    ∃ j, ∀ t ∈ Metric.closedBall (center U j) (κ*|c|^n), δ < |A*t+B*realSlopeSeries c q U t+C|

theorem exists_realSlopeBlocks {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1) :
    Nonempty (RealSlopeBlocks c q) := by
  classical
  obtain ⟨κ,hκ,place,r,hr,δ,hδ,ev⟩ := real_direction_children_with_placement hc irr hq h1
  obtain ⟨n,hn,ok⟩ := ((eventually_gt_atTop 0).and ev).exists
  choose d H using ok
  refine ⟨⟨n,hn,κ,hκ,place,r,hr,δ,hδ,d,fun U j => ((H U).1 j).1,
    fun U j => ((H U).1 j).2,?_,fun U => (H U).2.2⟩⟩
  intro U j k ne x y hx hy
  let f := Function.update (Function.update (d U) j x) k y
  have inside (i) : f i ∈ Metric.closedBall (d U i) (κ*|c|^n) := by
    by_cases h : i=k
    · simpa [f,h] using hy
    by_cases e : i=j
    · simpa [f, e,ne] using hx
    simpa [f,h,e] using Metric.mem_closedBall_self (x := d U i) (mul_nonneg hκ.le (pow_nonneg (abs_nonneg c) n))
  have tri := (H U).2.1 _ (inside 0) _ (inside 1) _ (inside 2)
  simp only [slopeTriangleMargin,tripleHeights,lt_min_iff] at tri
  have eqj : f j = x := by simp [f,ne]
  have eqk : f k = y := by simp [f]
  rw [←eqj,←eqk]
  have rev (a b : ℝ) (H : r < |a-b|) : r < |b-a| := (abs_sub_comm a b) ▸ H
  fin_cases j <;> fin_cases k <;> first
    | exact (ne rfl).elim
    | exact tri.1
    | exact tri.2.1
    | exact tri.2.2.1
    | exact rev _ _ tri.1
    | exact rev _ _ tri.2.1
    | exact rev _ _ tri.2.2.1

namespace RealSlopeBlocks
variable {c q : ℝ} (D : RealSlopeBlocks c q)

def phaseAt (U : ℕ → ℝ) (v : TernaryAddress) : ℕ → (ℕ → ℝ)
  | 0 => U
  | i+1 => let V := phaseAt U v i; slopeTailPhase c V D.n (D.center V (v i))

def digitCenter (U : ℕ → ℝ) (v : TernaryAddress) (i : ℕ) :=
  D.center (D.phaseAt U v i) (v i)

/-- The normalized horizontal coordinate of the infinite branch below level k. -/
def tailPoint (U : ℕ → ℝ) (v : TernaryAddress) (k : ℕ) : ℝ :=
  ∑' i : ℕ, (c^D.n)^i * D.digitCenter U v (k+i)

private lemma centerBound (U : ℕ → ℝ) (j : Fin 3) :
    |D.center U j| ≤ D.κ*(1-|c|^D.n) := by
  let d := D.center U j
  let a := D.κ*|c|^D.n
  have ha : 0 ≤ a := mul_nonneg D.radius_pos.le (pow_nonneg (abs_nonneg c) _)
  have plus : d+a ∈ Metric.closedBall d a := by simp [Metric.mem_closedBall,Real.dist_eq,abs_of_nonneg ha]
  have minus : d-a ∈ Metric.closedBall d a := by simp [Metric.mem_closedBall,Real.dist_eq,abs_of_nonneg ha]
  have H := (D.inside U j plus).2
  have G := (D.inside U j minus).1
  change d+a < D.κ at H
  change -D.κ < d-a at G
  change |d| ≤ _
  dsimp [a] at H G
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma termBound (U : ℕ → ℝ) (v : TernaryAddress) (k i : ℕ) :
    ‖(c^D.n)^i * D.digitCenter U v (k+i)‖ ≤ (|c|^D.n)^i*(D.κ*(1-|c|^D.n)) := by
  simp only [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (D.centerBound ..) (by positivity)

private lemma sumCenters (hc : |c| < 1) (U : ℕ → ℝ) (v : TernaryAddress) (k : ℕ) :
    Summable (fun i : ℕ => (c^D.n)^i * D.digitCenter U v (k+i)) :=
  ((summable_geometric_of_lt_one (pow_nonneg (abs_nonneg c) D.n)
    (pow_lt_one₀ (abs_nonneg c) hc D.depth_pos.ne')).mul_right (D.κ*(1-|c|^D.n))).of_norm_bounded
    _ (D.termBound U v k)

theorem tailPoint_bound (hc : |c| < 1) (U : ℕ → ℝ) (v : TernaryAddress) (k : ℕ) :
    |D.tailPoint U v k| ≤ D.κ := by
  have small := pow_lt_one₀ (abs_nonneg c) hc D.depth_pos.ne'
  have geom := (hasSum_geometric_of_lt_one (pow_nonneg (abs_nonneg c) D.n) small).mul_right
    (D.κ*(1-|c|^D.n))
  calc
    _ ≤ _ := tsum_of_norm_bounded geom (D.termBound U v k)
    _ = D.κ := by field_simp [sub_ne_zero.mpr small.ne']

theorem tailPoint_step (hc : |c| < 1) (U : ℕ → ℝ) (v : TernaryAddress) (k : ℕ) :
    D.tailPoint U v k = D.digitCenter U v k + c^D.n*D.tailPoint U v (k+1) := by
  unfold tailPoint
  rw [←(D.sumCenters hc U v k).sum_add_tsum_nat_add 1,Finset.sum_range_one]
  simp only [pow_zero,one_mul,Nat.add_zero,←tsum_mul_left]
  congr 1
  apply tsum_congr; intro i
  rw [pow_succ,show k+(i+1)=k+1+i by omega]; ring

theorem tailPoint_mem (hc : |c| < 1) (U : ℕ → ℝ) (v : TernaryAddress) (k : ℕ) :
    D.tailPoint U v k ∈ Metric.closedBall (D.digitCenter U v k) (D.κ*|c|^D.n) := by
  rw [D.tailPoint_step hc U v k,Metric.mem_closedBall,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_pow,mul_comm D.κ]
  exact mul_le_mul_of_nonneg_left (D.tailPoint_bound hc U v (k+1)) (by positivity)

def tailHeight (U : ℕ → ℝ) (v : TernaryAddress) (k : ℕ) :=
  realSlopeSeries c q (D.phaseAt U v k) (D.tailPoint U v k)

theorem tailHeight_step (hc0 : c ≠ 0) (hc : |c| < 1) (hq : 0 ≤ q) (h1 : q < 1)
    (U : ℕ → ℝ) (v : TernaryAddress) (k : ℕ) :
    D.tailHeight U v k =
      slopePrefixValue c q (D.phaseAt U v k) D.n (D.digitCenter U v k) + q^D.n*D.tailHeight U v (k+1) := by
  let V := D.phaseAt U v k
  let a := D.digitCenter U v k
  let J := Metric.closedBall a (D.κ*|c|^D.n)
  have hw : a ∈ J := Metric.mem_closedBall_self (mul_nonneg D.radius_pos.le (pow_nonneg (abs_nonneg c) _))
  have H := realSlopeSeries_rescale hc0 hq h1 V D.n (convex_closedBall a _).isPreconnected
    (D.clear V (v k)) hw (D.tailPoint_step hc U v k ▸ D.tailPoint_mem hc U v k)
  change realSlopeSeries c q V (D.tailPoint U v k) = _
  rw [D.tailPoint_step hc U v k]; exact H

theorem phaseAt_eq (U : ℕ → ℝ) (v w : TernaryAddress) (k : ℕ) (h : ∀ i<k, v i=w i) :
    D.phaseAt U v k = D.phaseAt U w k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [phaseAt,ih (fun i hi => h i (by omega)),h k (by omega)]

end RealSlopeBlocks
end Takagi
