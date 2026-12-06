import Takagi.LineEscape

/-! Exact rescaling on a kink-free parent interval. At equal scales the joint
coordinates undergo a similarity, even when the real conjugate is negative. -/
noncomputable section
namespace Takagi
open Set

def slopeTailPhase (c : ℝ) (U : ℕ → ℝ) (n : ℕ) (w : ℝ) (k : ℕ) : ℝ :=
  U (k+n) + w/c^(k+n)

def slopePrefixValue (c q : ℝ) (U : ℕ → ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, q^i * tentSlope (U i+w/c^i)

/-- The tent slope is constant when a continuous argument on a connected
set avoids the half-integers. -/
theorem tentSlope_eq_on_preconnected {X : Type*} [TopologicalSpace X] {J : Set X}
    (hJ : IsPreconnected J) {f : X → ℝ} (hf : ContinuousOn f J)
    (clear : ∀ w ∈ J, ∀ k : ℤ, 2*f w ≠ (k:ℝ))
    {w z : X} (hw : w ∈ J) (hz : z ∈ J) : tentSlope (f w) = tentSlope (f z) := by
  let g (t : X) := 2*f t
  have noLt {v t : X} (hv : v ∈ J) (ht : t ∈ J) : ¬ ⌊g v⌋ < ⌊g t⌋ := by
    intro lt
    let k := ⌊g v⌋+1
    have low : g v ≤ (k:ℝ) := by simpa [k] using (Int.lt_floor_add_one (g v)).le
    have high : (k : ℝ) ≤ g t := by
      exact le_trans (by exact_mod_cast (show k ≤ ⌊g t⌋ by dsimp [k]; omega)) (Int.floor_le _)
    obtain ⟨s,hs,eq⟩ := hJ.intermediate_value hv ht (continuousOn_const.mul hf) ⟨low,high⟩
    exact clear s hs k eq
  have eq : ⌊g w⌋ = ⌊g z⌋ := le_antisymm (not_lt.mp (noLt hz hw)) (not_lt.mp (noLt hw hz))
  exact congrArg (fun k : ℤ => (-1:ℝ)^k) eq

private lemma kinkFree_slope_eq {c u : ℝ} (hc : c ≠ 0) {i : ℕ}
    {J : Set ℝ} (hJ : IsPreconnected J) (clear : Disjoint J (kinkLattice c u i))
    {w z : ℝ} (hw : w ∈ J) (hz : z ∈ J) : tentSlope (u+w/c^i) = tentSlope (u+z/c^i) :=
  tentSlope_eq_on_preconnected (f := fun t => u+t/c^i) hJ (by fun_prop)
    (fun s hs k eq => Set.disjoint_left.mp clear hs ((mem_kinkLattice_iff hc i).2 ⟨k,eq⟩)) hw hz

/-- On any connected set avoiding the first n kink lattices, the same prefix
constant works at every point and the remainder is an actual slope series with
one explicit shifted phase. -/
theorem realSlopeSeries_rescale {c q : ℝ} (hc : c ≠ 0) (hq : 0 ≤ q) (h1 : q < 1)
    (U : ℕ → ℝ) (n : ℕ) {J : Set ℝ} (hJ : IsPreconnected J)
    (clear : ∀ i<n, Disjoint J (kinkLattice c (U i) i))
    {w : ℝ} (hw : w ∈ J) {v : ℝ} (hv : w+c^n*v ∈ J) :
    realSlopeSeries c q U (w+c^n*v) =
      slopePrefixValue c q U n w + q^n*realSlopeSeries c q (slopeTailPhase c U n w) v := by
  let z := w+c^n*v
  let f (i : ℕ) := q^i*tentSlope (U i+z/c^i)
  have sm : Summable f := (summable_geometric_of_lt_one hq h1).of_norm_bounded _
    (fun i => by simp [f,tentSlope,norm_mul,norm_zpow,abs_of_nonneg hq,Real.norm_of_nonneg])
  have front : ∑ i ∈ Finset.range n, f i = slopePrefixValue c q U n w := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show f i = q^i*tentSlope (U i+z/c^i) from rfl,
      kinkFree_slope_eq hc hJ (clear i (Finset.mem_range.mp hi)) hv hw]
  change (∑' i, f i) = _
  rw [←sm.sum_add_tsum_nat_add n,front]
  congr 1
  unfold realSlopeSeries
  rw [←tsum_mul_left]
  apply tsum_congr; intro k
  have shift : U (k+n)+z/c^(k+n) = slopeTailPhase c U n w k+v/c^k := by
    unfold slopeTailPhase z
    rw [pow_add]; field_simp [pow_ne_zero _ hc]; ring
  dsimp only [f]; rw [shift,pow_add]; ring

/-- At q = |c|, the same parameter rescales the two coordinates. Negative
conjugates may reflect the horizontal coordinate but preserve every distance. -/
theorem equalScale_direction_distance {c : ℝ} (hc : c ≠ 0) (h1 : |c|<1)
    (U : ℕ → ℝ) (n : ℕ) {J : Set ℝ} (hJ : IsPreconnected J)
    (clear : ∀ i<n, Disjoint J (kinkLattice c (U i) i)) {w : ℝ} (hw : w ∈ J)
    {s t : ℝ} (hs : w+c^n*s ∈ J) (ht : w+c^n*t ∈ J) :
    let F := realSlopeSeries c |c| U
    let G := realSlopeSeries c |c| (slopeTailPhase c U n w)
    dist (w+c^n*s,F (w+c^n*s)) (w+c^n*t,F (w+c^n*t)) =
      |c|^n*dist (s,G s) (t,G t) := by
  dsimp only
  rw [realSlopeSeries_rescale hc (abs_nonneg c) h1 U n hJ clear hw hs,
      realSlopeSeries_rescale hc (abs_nonneg c) h1 U n hJ clear hw ht]
  simp only [Prod.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_pow,abs_abs]
  exact (mul_max_of_nonneg _ _ (pow_nonneg (abs_nonneg c) n)).symm

/-- The equal-scale identity also holds for squared Euclidean distance. -/
theorem equalScale_direction_euclidean {c : ℝ} (hc : c ≠ 0) (h1 : |c|<1)
    (U : ℕ → ℝ) (n : ℕ) {J : Set ℝ} (hJ : IsPreconnected J)
    (clear : ∀ i<n, Disjoint J (kinkLattice c (U i) i)) {w : ℝ} (hw : w ∈ J)
    {s t : ℝ} (hs : w+c^n*s ∈ J) (ht : w+c^n*t ∈ J) :
    let F := realSlopeSeries c |c| U
    let G := realSlopeSeries c |c| (slopeTailPhase c U n w)
    ((w+c^n*s)-(w+c^n*t))^2 + (F (w+c^n*s)-F (w+c^n*t))^2 =
      (|c|^n)^2*((s-t)^2+(G s-G t)^2) := by
  dsimp only
  rw [realSlopeSeries_rescale hc (abs_nonneg c) h1 U n hJ clear hw hs,
      realSlopeSeries_rescale hc (abs_nonneg c) h1 U n hJ clear hw ht]
  simp only [add_sub_add_left_eq_sub,←mul_sub,mul_pow]
  have square : (|c|^n)^2 = (c^n)^2 := by rw [←abs_pow c n,sq_abs]
  rw [square]; ring

end Takagi
