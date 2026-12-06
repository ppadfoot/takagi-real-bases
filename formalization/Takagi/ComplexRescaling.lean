import Takagi.ComplexSlope
import Takagi.KinkRescaling

/-! Exact complex recentering on a kink-free disc. At equal scales the joint
change of coordinates rotates the two horizontal coordinates by the same
complex multiplier and scales all three Euclidean directions equally. -/
noncomputable section
namespace Takagi
open Set

def complexTailPhase (c : ℂ) (U : ℕ → ℝ) (n : ℕ) (w : ℂ) (k : ℕ) : ℝ :=
  U (k+n)+(w/c^(k+n)).re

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
    (fun i => by simp [f,tentSlope,norm_mul,norm_zpow,abs_of_nonneg hq,Real.norm_of_nonneg])
  have front : ∑ i ∈ Finset.range n, f i = complexSlopePrefix c q U n w := by
    apply Finset.sum_congr rfl
    intro i hi
    have eq := tentSlope_eq_on_preconnected (f := fun t : ℂ => U i+(t/c^i).re) hJ (by fun_prop)
      (fun s hs k eq => Set.disjoint_left.mp (clear i (Finset.mem_range.mp hi)) hs ⟨k,eq⟩) hv hw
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

/-- Squared Euclidean distance on the joint graph for the rotated child
is exactly ‖c‖^(2n) times that on the recentered graph. -/
theorem complex_equalScale_direction_euclidean {c : ℂ} (nz : c≠0) (h1 : ‖c‖<1)
    (U : ℕ → ℝ) (n : ℕ) {J : Set ℂ} (hJ : IsPreconnected J)
    (clear : ∀ i<n, Disjoint J (complexKinkLevel c (U i) i)) {w : ℂ} (hw : w ∈ J)
    {s t : ℂ} (hs : w+c^n*s ∈ J) (ht : w+c^n*t ∈ J) :
    let F := complexSlopeSeries c ‖c‖ U
    let G := complexSlopeSeries c ‖c‖ (complexTailPhase c U n w)
    ‖(w+c^n*s)-(w+c^n*t)‖^2+(F (w+c^n*s)-F (w+c^n*t))^2 =
      (‖c‖^n)^2*(‖s-t‖^2+(G s-G t)^2) := by
  dsimp only
  rw [complexSlopeSeries_rescale nz (norm_nonneg c) h1 U n hJ clear hw hs,
    complexSlopeSeries_rescale nz (norm_nonneg c) h1 U n hJ clear hw ht]
  simp only [add_sub_add_left_eq_sub,←mul_sub,norm_mul,norm_pow,mul_pow]
  ring

end Takagi
