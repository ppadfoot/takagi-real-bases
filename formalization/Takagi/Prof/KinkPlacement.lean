import Takagi.Prof.KinkJump
import Takagi.KinkPlacement

/-! Obstacles around the knot lattices of a level: their measure is bounded
uniformly in the phases, and every point close to a knot lies in them. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
open Set MeasureTheory Filter
open scoped Topology

variable [PLProfile]

namespace RealKinkPlacement

private def latticeIndices (T K : ℝ) := Finset.Icc ⌈T-K⌉ ⌊T+K⌋

private lemma indices_size (T : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ((latticeIndices T K).card : ℝ) ≤ 2*K+1 := by
  by_cases order : ⌈T-K⌉ ≤ ⌊T+K⌋ + 1
  · have eq := Int.card_Icc_of_le _ _ order
    have H : ((latticeIndices T K).card:ℝ) = (⌊T+K⌋:ℝ)+1-⌈T-K⌉ := by
      exact_mod_cast eq
    linarith [Int.floor_le (T+K),Int.le_ceil (T-K)]
  · have emp : latticeIndices T K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [emp]; simp; linarith

private def centerAt (c u : ℝ) (i : ℕ) (m : Fin PLProfile.N) (k : ℤ) := c^i*(PLProfile.knot m + k-u)

def obstacles (c u x e d : ℝ) (i : ℕ) : Set ℝ :=
  ⋃ m : Fin PLProfile.N, ⋃ k ∈ latticeIndices (u+x/c^i-PLProfile.knot m) (4*e/|c|^i),
    Metric.closedBall (centerAt c u i m k) d

theorem obstacle_hit {c u x y e d : ℝ} (hc : c ≠ 0) {i : ℕ} (de : d ≤ e)
    (hy : y ∈ Metric.ball x e) {z : ℝ} (hz : z ∈ Metric.closedBall y d)
    (hk : z ∈ kinkLattice c u i) : y ∈ obstacles c u x e d i := by
  obtain ⟨m,k,hk⟩ := hk
  have zc : z = centerAt c u i m k := by
    simp only [centerAt]; rw [← hk]; field_simp [pow_ne_zero i hc]; ring
  have E : |z-x| ≤ 2*e := by
    have H := dist_triangle z y x
    change dist z y ≤ d at hz
    change dist y x < e at hy
    rw [←Real.dist_eq]
    linarith
  have coord : (k:ℝ)-(u+x/c^i-PLProfile.knot m) = (z-x)/c^i := by
    rw [zc]; simp only [centerAt]; field_simp [pow_ne_zero i hc]; ring
  have bound : |(k:ℝ)-(u+x/c^i-PLProfile.knot m)| ≤ 4*e/|c|^i := by
    rw [coord,abs_div,abs_pow]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (abs_nonneg c) i); linarith [abs_nonneg (z-x)]
  apply mem_iUnion.mpr; refine ⟨m, ?_⟩
  apply mem_iUnion₂.mpr
  refine ⟨k,Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,?_⟩
  · linarith [(abs_le.mp bound).1]
  · linarith [(abs_le.mp bound).2]
  · rw [← zc]; change dist y z ≤ d; rw [dist_comm]; exact hz

theorem obstacle_mass {c e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (u x : ℝ) (i : ℕ) : volume (obstacles c u x e d i) ≤
      ENNReal.ofReal ((PLProfile.N:ℝ)*((8*e/|c|^i+1)*(2*d))) := by
  let K := 4*e/|c|^i
  have one (m : Fin PLProfile.N) : volume (⋃ k ∈ latticeIndices (u+x/c^i-PLProfile.knot m) K,
      Metric.closedBall (centerAt c u i m k) d) ≤ ENNReal.ofReal ((8*e/|c|^i+1)*(2*d)) := by
    let S := latticeIndices (u+x/c^i-PLProfile.knot m) K
    calc
      _ ≤ ∑ k ∈ S, volume (Metric.closedBall (centerAt c u i m k) d) := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal ((S.card:ℝ)*(2*d)) := by
        simp only [Real.volume_closedBall,Finset.sum_const,nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have H := indices_size (u+x/c^i-PLProfile.knot m) (show 0 ≤ K by dsimp [K]; positivity)
        exact H.trans_eq (by dsimp [K]; ring)
  calc volume (obstacles c u x e d i) ≤ ∑ m : Fin PLProfile.N, volume (⋃ k ∈ latticeIndices (u+x/c^i-PLProfile.knot m) K,
      Metric.closedBall (centerAt c u i m k) d) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ m : Fin PLProfile.N, ENNReal.ofReal ((8*e/|c|^i+1)*(2*d)) := Finset.sum_le_sum fun m _ => one m
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end RealKinkPlacement

end Takagi.Prof
