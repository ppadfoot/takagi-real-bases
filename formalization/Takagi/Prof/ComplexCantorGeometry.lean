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
import Takagi.Prof.ComplexCantorCoding

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof.ComplexSlopeBlocks
variable [PLProfile]
open Set Filter
open scoped Topology
variable {c : ℂ} {q : ℝ} (D : ComplexSlopeBlocks c q)

/-- Every branch limit avoids every kink, including levels beyond the first block. -/
theorem tailPoint_regular (hc0 : c ≠ 0) (hc : ‖c‖ < 1)
    (U : ℕ → ℝ) (v : FourAddress) (i k : ℕ) :
    D.tailPoint U v k ∉ complexKinkLevel c (D.phaseAt U v k i) i := by
  induction i using Nat.strong_induction_on generalizing k with
  | h i ih =>
    by_cases small : i<D.n
    · exact (Set.disjoint_left.mp (D.clear _ (v k) i small)) (D.tailPoint_mem hc U v k)
    · let j := i-D.n
      have idx : j+D.n = i := Nat.sub_add_cancel (by omega)
      have less : j < i := Nat.sub_lt (by have := D.depth_pos; omega) D.depth_pos
      intro hit
      obtain ⟨a,m,hm⟩ := hit
      apply ih j less (k+1)
      refine ⟨a,m,?_⟩
      change complexTailPhase c (D.phaseAt U v k) D.n (D.digitCenter U v k) j
          + (D.tailPoint U v (k+1)/c^j).re = PLProfile.knot a + m
      have rec : D.tailPoint U v k / c^i =
          D.digitCenter U v k / c^i + D.tailPoint U v (k+1)/c^j := by
        rw [D.tailPoint_step hc U v k,←idx,pow_add]; field_simp [hc0]; ring
      rw [←hm,rec,Complex.add_re]; simp only [complexTailPhase,idx]; ring

theorem point_continuousAt (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 ≤ q) (h1 : q < 1)
    (U : ℕ → ℝ) (v : FourAddress) :
    ContinuousAt (complexSlopeSeries c q U) (D.tailPoint U v 0) :=
  complexSlopeSeries_continuousAt_family c hq h1 (fun _ => U) id _
    (fun _ => continuousAt_const) continuousAt_id (fun i => D.tailPoint_regular hc0 hc U v i 0)

/-- Exact differences of coordinates for two branches with a common prefix. -/
theorem prefix_differences (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 ≤ q) (h1 : q < 1)
    (U : ℕ → ℝ) (v w : FourAddress) (k : ℕ) (h : w ∈ PiNat.cylinder v k) :
    D.tailPoint U w 0-D.tailPoint U v 0 = (c^D.n)^k*(D.tailPoint U w k-D.tailPoint U v k) ∧
    D.tailHeight U w 0-D.tailHeight U v 0 = (q^D.n)^k*(D.tailHeight U w k-D.tailHeight U v k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := PiNat.cylinder_anti v (Nat.le_succ k) h
    obtain ⟨X,Y⟩ := ih prev
    have V := D.phaseAt_eq U w v k prev
    have d : D.digitCenter U w k = D.digitCenter U v k := by
      unfold digitCenter; rw [V,h k (by omega)]
    constructor
    · calc
        _ = _ := X
        _ = _ := by
          rw [D.tailPoint_step hc U w k,D.tailPoint_step hc U v k,d,pow_succ]; ring
    · calc
        _ = _ := Y
        _ = _ := by
          rw [D.tailHeight_step hc0 hc hq h1 U w k,D.tailHeight_step hc0 hc hq h1 U v k,V,d,pow_succ]; ring

theorem height_first_difference (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 < q) (h1 : q < 1)
    (U : ℕ → ℝ) {v w : FourAddress} (ne : w ≠ v) :
    (q^D.n)^(PiNat.firstDiff w v)*D.δ < |D.tailHeight U w 0-D.tailHeight U v 0| := by
  let k := PiNat.firstDiff w v
  have cyl : w ∈ PiNat.cylinder v k := PiNat.mem_cylinder_firstDiff w v
  obtain ⟨_,eq⟩ := D.prefix_differences hc0 hc hq.le h1 U v w k cyl
  have ph := D.phaseAt_eq U w v k cyl
  have hw := D.tailPoint_mem hc U w k
  change _ ∈ Metric.closedBall (D.center (D.phaseAt U w k) (w k)) _ at hw
  rw [ph] at hw
  have sep := D.separate (D.phaseAt U v k) (w k) (v k) (PiNat.apply_firstDiff_ne ne)
    hw (D.tailPoint_mem hc U v k)
  rw [eq,abs_mul,abs_of_pos (pow_pos (pow_pos hq _) _)]
  apply mul_lt_mul_of_pos_left _ (pow_pos (pow_pos hq _) _)
  simpa only [tailHeight,ph] using sep

theorem tailPoint_continuous (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 ≤ q) (h1 : q < 1)
    (U : ℕ → ℝ) : Continuous (fun v => D.tailPoint U v 0) := by
  rw [continuous_iff_continuousAt]; intro v
  apply Metric.tendsto_nhds.mpr; intro ε hε
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (norm_nonneg c) D.n)
    (pow_lt_one₀ (norm_nonneg c) hc D.depth_pos.ne')).mul_const (2*D.κ)
  obtain ⟨k,small⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ)*(2*D.κ)<ε by simpa using hε))).exists
  filter_upwards [(PiNat.isOpen_cylinder (fun _ => Fin 4) v k).mem_nhds (PiNat.self_mem_cylinder v k)] with w hw
  have eq := (D.prefix_differences hc0 hc hq h1 U v w k hw).1
  rw [dist_eq_norm,eq,norm_mul,norm_pow,norm_pow]
  apply lt_of_le_of_lt _ small
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [norm_sub_le (D.tailPoint U w k) (D.tailPoint U v k),D.tailPoint_bound hc U w k,D.tailPoint_bound hc U v k]

theorem tailHeight_continuous (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 ≤ q) (h1 : q < 1)
    (U : ℕ → ℝ) : Continuous (fun v => D.tailHeight U v 0) :=
  continuous_iff_continuousAt.mpr fun v => (D.point_continuousAt hc0 hc hq h1 U v).comp
    (f := fun w => D.tailPoint U w 0) (x := v) (D.tailPoint_continuous hc0 hc hq h1 U).continuousAt

theorem tailHeight_injective (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 < q) (h1 : q < 1)
    (U : ℕ → ℝ) : Function.Injective (fun w => D.tailHeight U w 0) := by
  intro w v eq
  by_contra ne
  have sep := D.height_first_difference hc0 hc hq h1 U ne
  change D.tailHeight U w 0 = D.tailHeight U v 0 at eq
  rw [eq,sub_self,abs_zero] at sep
  exact (not_lt_of_ge (mul_nonneg (by positivity) D.width_pos.le)) sep

end Takagi.Prof.ComplexSlopeBlocks