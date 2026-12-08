import Takagi.Prof.RealKinks
import Takagi.KinkJump

/-! The normalized slope series on a contracting line, for a piecewise affine
profile, with the uniform tail bound of its prefixes. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
open Set Filter MeasureTheory
open scoped Topology

variable [PLProfile]

/-- The normalized direction function on the real contracting line. -/
def realSlopeSeries (c q : ℝ) (U : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, q^i * tentSlope (U i + x/c^i)

def slopePrefix (c q : ℝ) (U : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, q^i * tentSlope (U i + x/c^i)

theorem tail_bound {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (c : ℝ) (U : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    |realSlopeSeries c q U x - slopePrefix c q U n x| ≤ q^n/(1-q) := by
  let f (i : ℕ) := q^i * tentSlope (U i + x/c^i)
  have size (i : ℕ) : ‖f i‖ ≤ q^i := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
    exact mul_le_of_le_one_right (pow_nonneg hq _) (abs_tentSlope_le _)
  have geo := summable_geometric_of_lt_one hq h1
  have sm : Summable f := geo.of_norm_bounded _ size
  have shift : Summable (fun i : ℕ => q^(i+n)) := by simp_rw [pow_add]; exact geo.mul_right _
  have split := sm.sum_add_tsum_nat_add n
  change |(∑' i, f i) - ∑ i ∈ Finset.range n, f i| ≤ _
  rw [← split,add_sub_cancel_left, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' i : ℕ, q^(i+n) := tsum_of_norm_bounded shift.hasSum (fun i => size (i+n))
    _ = _ := by simp_rw [pow_add]; rw [tsum_mul_right,tsum_geometric_of_lt_one hq h1]; ring

/-- Uniform error after a finite slope prefix, including arbitrary phases. -/
theorem realSlopeSeries_prefix_error {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (c : ℝ) (U : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    |realSlopeSeries c q U x - ∑ i ∈ Finset.range n, q^i*tentSlope (U i+x/c^i)| ≤
      q^n/(1-q) := tail_bound hq h1 c U n x

theorem realSlopeSeries_abs_le {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (c : ℝ) (U : ℕ → ℝ) (x : ℝ) : |realSlopeSeries c q U x| ≤ 1/(1-q) := by
  simpa [slopePrefix] using tail_bound hq h1 c U 0 x

/-- The slope series depends continuously on both phase and position at a
parameter for which the horizontal coordinate avoids all knot levels. -/
theorem realSlopeSeries_continuousAt_family {X : Type*} [TopologicalSpace X]
    {c q : ℝ} (hc : c ≠ 0) (hq : 0 ≤ q) (h1 : q < 1)
    (U : X → ℕ → ℝ) (v : X → ℝ) (x : X)
    (hU : ∀ i, ContinuousAt (fun z => U z i) x) (hv : ContinuousAt v x)
    (regular : ∀ i, v x ∉ kinkLattice c (U x i) i) :
    ContinuousAt (fun z => realSlopeSeries c q (U z) (v z)) x := by
  let f (z : X) (i : ℕ) := q^i * tentSlope (U z i+v z/c^i)
  change Tendsto (fun z => ∑' i, f z i) (𝓝 x) (𝓝 (∑' i, f x i))
  apply tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hq h1)
  · intro i
    let s (z : X) := U z i+v z/c^i
    have H : ContinuousAt s x := (hU i).add (hv.div_const _)
    have reg : ∀ m (k : ℤ), s x ≠ PLProfile.knot m + k := fun m k e => regular i ⟨m, k, e⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [H.eventually (tentSlope_eventually_eq reg)] with w hw
    change q^i*tentSlope (s x) = q^i*tentSlope (s w)
    rw [hw]
  · exact Eventually.of_forall (fun z i => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
      exact mul_le_of_le_one_right (pow_nonneg hq _) (abs_tentSlope_le _))

end Takagi.Prof
