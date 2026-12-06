import Takagi.KinkRescaling

/-! A child interval avoiding all earlier real kink lattices can be placed at
a prescribed depth. The bound is uniform in the phases and in the window
center. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Filter
open scoped Topology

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

private def centerAt (c u : ℝ) (i : ℕ) (k : ℤ) := c^i*((k:ℝ)/2-u)

def obstacles (c u x e d : ℝ) (i : ℕ) : Set ℝ :=
  ⋃ k ∈ latticeIndices (2*(u+x/c^i)) (4*e/|c|^i), Metric.closedBall (centerAt c u i k) d

theorem obstacle_hit {c u x y e d : ℝ} (hc : c ≠ 0) {i : ℕ} (de : d ≤ e)
    (hy : y ∈ Metric.ball x e) {z : ℝ} (hz : z ∈ Metric.closedBall y d)
    (hk : z ∈ kinkLattice c u i) : y ∈ obstacles c u x e d i := by
  obtain ⟨k,rfl⟩ := hk
  let z := centerAt c u i k
  have E : |z-x| ≤ 2*e := by
    have H := dist_triangle z y x
    change dist z y ≤ d at hz
    change dist y x < e at hy
    rw [←Real.dist_eq]
    linarith
  have coord : (k:ℝ)-2*(u+x/c^i) = 2*(z-x)/c^i := by
    dsimp [z,centerAt]; field_simp [pow_ne_zero i hc]; ring
  have bound : |(k:ℝ)-2*(u+x/c^i)| ≤ 4*e/|c|^i := by
    rw [coord,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (abs_nonneg c) i); linarith
  apply mem_iUnion₂.mpr
  refine ⟨k,Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,?_⟩
  · linarith [(abs_le.mp bound).1]
  · linarith [(abs_le.mp bound).2]
  · change dist y z ≤ d; rw [dist_comm]; exact hz

theorem obstacle_mass {c e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (u x : ℝ) (i : ℕ) : volume (obstacles c u x e d i) ≤
      ENNReal.ofReal ((8*e/|c|^i+1)*(2*d)) := by
  let T := 2*(u+x/c^i)
  let K := 4*e/|c|^i
  let S := latticeIndices T K
  calc
    _ ≤ ∑ k ∈ S, volume (Metric.closedBall (centerAt c u i k) d) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((S.card:ℝ)*(2*d)) := by
      simp only [Real.volume_closedBall,Finset.sum_const,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have H := indices_size T (show 0 ≤ K by dsimp [K]; positivity)
      change ((latticeIndices T K).card:ℝ) ≤ _
      exact H.trans_eq (by dsimp [K]; ring)

end RealKinkPlacement

theorem older_geometric_weight {ρ : ℝ} (hp : 0 < ρ) (hs : ρ < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ρ^n/ρ^i ≤ 1/(1-ρ) := by
  induction n with
  | zero => simpa using (div_nonneg zero_le_one (sub_pos.mpr hs).le)
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have eq (i : ℕ) : ρ^n*ρ/ρ^i = ρ*(ρ^n/ρ^i) := by ring
    simp_rw [eq]
    rw [←Finset.mul_sum,div_self (pow_ne_zero n hp.ne'),mul_one]
    have H := mul_le_mul_of_nonneg_left ih hp.le
    have id : ρ*(1/(1-ρ))+1 = 1/(1-ρ) := by field_simp [show 1-ρ ≠ 0 from (sub_pos.mpr hs).ne']
    linarith

open RealKinkPlacement

/-- After fixing the contraction, one fitting constant works in every open
window. At every sufficiently fine depth and for every phase and window center,
one closed ball of radius κ|c|^n fits and misses every level below n. -/
theorem real_kink_free_placement {c : ℝ} (hc : c ≠ 0) (hs : |c| < 1) :
    ∃ κ > 0, ∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ (U : ℕ → ℝ) (x : ℝ), ∃ y : ℝ,
      Metric.closedBall y (κ*|c|^n) ⊆ Metric.ball x e ∧
      ∀ i<n, Disjoint (Metric.closedBall y (κ*|c|^n)) (kinkLattice c (U i) i) := by
  classical
  let ρ := |c|
  have hp : 0 < ρ := abs_pos.mpr hc
  let κ := (1-ρ)/64
  have hκ : 0 < κ := div_pos (sub_pos.mpr hs) (by norm_num)
  refine ⟨κ,hκ,?_⟩
  intro e he
  let R := e/2
  have hR : 0 < R := by dsimp [R]; positivity
  have shrink := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hs).const_mul κ
  have count := (tendsto_self_mul_const_pow_of_lt_one hp.le hs).const_mul (2*κ)
  filter_upwards [shrink.eventually (gt_mem_nhds (show κ*0 < R by simpa using hR)),
    count.eventually (gt_mem_nhds (show (2*κ)*0 < R by simpa using hR))] with n small few
  let d := κ*ρ^n
  have hd : 0 < d := mul_pos hκ (pow_pos hp _)
  change d < R at small
  change (2*κ)*((n:ℝ)*ρ^n) < R at few
  intro U x
  let S (i : ℕ) := obstacles c (U i) x R d i
  let total := ⋃ i ∈ Finset.range n, S i
  have total_mass : volume total ≤ ENNReal.ofReal (∑ i ∈ Finset.range n, (8*R/ρ^i+1)*(2*d)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (by intro i hi; positivity)]
    exact Finset.sum_le_sum (fun i _ => obstacle_mass hR.le hd.le (U i) x i)
  have rearrange : (∑ i ∈ Finset.range n, (8*R/ρ^i+1)*(2*d)) =
      (16*R*κ)*(∑ i ∈ Finset.range n, ρ^n/ρ^i) + (2*κ)*((n:ℝ)*ρ^n) := by
    have each (i : ℕ) : (8*R/ρ^i+1)*(2*d) = (16*R*κ)*(ρ^n/ρ^i)+2*d := by dsimp [d]; ring
    simp_rw [each]; rw [Finset.sum_add_distrib,←Finset.mul_sum]
    simp [d]; ring
  have cap := mul_le_mul_of_nonneg_left (older_geometric_weight hp hs n) (show 0 ≤ 16*R*κ by positivity)
  have id : (16*R*κ)*(1/(1-ρ)) = R/4 := by
    change (16*R*((1-ρ)/64))*(1/(1-ρ)) = R/4
    field_simp [show 1-ρ ≠ 0 from (sub_pos.mpr hs).ne']; ring
  rw [id] at cap
  have cost : (∑ i ∈ Finset.range n, (8*R/ρ^i+1)*(2*d)) < 2*R := by rw [rearrange]; linarith
  have fail : ¬ Metric.ball x R ⊆ total := by
    intro sub
    have H := (measure_mono sub).trans total_mass
    rw [Real.volume_ball] at H
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (show 0<2*R by positivity)).mpr cost)) H
  obtain ⟨y,hy,miss⟩ := Set.not_subset.mp fail
  refine ⟨y,?_,?_⟩
  · intro z hz
    have tri := dist_triangle z y x
    change dist z y ≤ d at hz
    change dist y x < R at hy
    change dist z x < e
    dsimp [R] at small hy
    linarith
  · intro i hi
    apply Set.disjoint_left.mpr
    intro z hz hk
    exact miss (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,obstacle_hit hc small.le hy hz hk⟩)

end Takagi
