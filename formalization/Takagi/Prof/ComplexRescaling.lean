import Takagi.Prof.PLBasic
import Takagi.ComplexRescaling
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.KinkRescaling

/-! Exact complex recentering on a kink-free disc. At equal scales the joint
change of coordinates rotates the two horizontal coordinates by the same
complex multiplier and scales all three Euclidean directions equally. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set

def complexSlopePrefix (c : ℂ) (q : ℝ) (U : ℕ → ℝ) (n : ℕ) (w : ℂ) : ℝ :=
  ∑ i ∈ Finset.range n, q^i*tentSlope (U i+(w/c^i).re)

theorem complexSlopeSeries_rescale {c : ℂ} (nz : c≠0) {q : ℝ} (hq : 0≤q) (h1 : q<1)
    (U : ℕ → ℝ) (n : ℕ) {J : Set ℂ} (hJ : IsPreconnected J)
    (clear : ∀ i<n, Disjoint J (complexKinkLevel c (U i) i))
    {w v : ℂ} (hw : w ∈ J) (hv : w+c^n*v ∈ J) :
    complexSlopeSeries c q U (w+c^n*v) =
      complexSlopePrefix c q U n w+q^n*complexSlopeSeries c q (complexTailPhase c U n w) v := by
  let z := w+c^n*v
  let f (i : ℕ) := q^i*tentSlope (U i+(z/c^i).re)
  have sm : Summable f := (summable_geometric_of_lt_one hq h1).of_norm_bounded _
    (fun i => norm_mul_tentSlope_le hq i _)
  have front : ∑ i ∈ Finset.range n, f i = complexSlopePrefix c q U n w := by
    apply Finset.sum_congr rfl
    intro i hi
    have eq := tentSlope_eq_on_preconnected (f := fun t : ℂ => U i+(t/c^i).re) hJ (by fun_prop)
      (fun s hs m k eq => Set.disjoint_left.mp (clear i (Finset.mem_range.mp hi)) hs ⟨m,k,eq⟩) hv hw
    exact congrArg (fun t => q^i*t) eq
  change (∑' i, f i) = _
  rw [←sm.sum_add_tsum_nat_add n,front]
  congr 1
  unfold complexSlopeSeries
  rw [←tsum_mul_left]
  apply tsum_congr; intro k
  have id : z/c^(k+n) = w/c^(k+n)+v/c^k := by
    dsimp [z]; rw [pow_add]; field_simp [pow_ne_zero _ nz]; ring
  dsimp only [f,complexTailPhase]; rw [id,Complex.add_re,pow_add,add_assoc]; ring

end Takagi.Prof