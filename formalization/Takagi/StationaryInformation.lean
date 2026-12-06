import Takagi.BranchInformation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scale information for a stationary branch, allowing the two measures
and the ball center to vary measurably with the state. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

variable {S E : Type*} [MeasurableSpace S] [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [HasBesicovitchCovering E]

omit [HasBesicovitchCovering E] in
theorem measurable_ball_kernel (κ : Kernel S E) [IsSFiniteKernel κ] (r : ℝ) :
    Measurable (fun z : S × E => κ z.1 (closedBall z.2 r)) := by
  let η : Kernel (S × E) E := κ.comap (Prod.fst : S × E → S) measurable_fst
  have B : MeasurableSet {p : (S × E) × E | dist p.2 p.1.2 ≤ r} :=
    measurableSet_le (measurable_snd.dist measurable_fst.snd) measurable_const
  exact Kernel.measurable_kernel_prodMk_left (κ := η) B

private def lightScale (ρ ν : Kernel S E) (r : ℕ → ℝ) (k : ℕ) : Set (S × E) :=
  {z | ∃ n, ρ z.1 (closedBall z.2 (r n)) < (2:ℝ≥0∞)⁻¹^k * ν z.1 (closedBall z.2 (r n))}

private theorem measurable_lightScale (ρ ν : Kernel S E) [IsSFiniteKernel ρ] [IsSFiniteKernel ν]
    (r : ℕ → ℝ) (k : ℕ) : MeasurableSet (lightScale ρ ν r k) := by
  change MeasurableSet {z : S × E | ∃ n : ℕ, _}
  simp only [setOf_exists]
  exact MeasurableSet.iUnion fun n => measurableSet_lt (measurable_ball_kernel ρ (r n))
    (measurable_const.mul (measurable_ball_kernel ν (r n)))

/-- The expected number of dyadic thresholds violated at some observation
radius is finite under the realized branch law. -/
theorem branch_information_envelope (m : Measure S) [IsFiniteMeasure m]
    (ρ ν : Kernel S E) [IsFiniteKernel ρ] [IsMarkovKernel ν]
    {R : ℝ} (r : ℕ → ℝ) (hr : ∀ n, 0<r n ∧ r n≤R) :
    let G := fun z : S × E => ∑' k : ℕ, (lightScale ρ ν r k).indicator (fun _ => (1:ℝ≥0∞)) z
    Measurable G ∧ (∫⁻ z, G z ∂m ⊗ₘ ρ) ≠ ⊤ := by
  intro G
  let A := lightScale ρ ν r
  have meas := measurable_lightScale ρ ν r
  have tests (k : ℕ) : Measurable ((A k).indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator (meas k)
  refine ⟨Measurable.ennreal_tsum tests,?_⟩
  obtain ⟨N,H⟩ := branch_light_centers (E := E)
  have tail (k : ℕ) : (m ⊗ₘ ρ) (A k) ≤ (N:ℝ≥0∞)*(2:ℝ≥0∞)⁻¹^k*m univ := by
    rw [Measure.compProd_apply (meas k)]
    apply (lintegral_mono (g := fun _ => (N:ℝ≥0∞)*(2:ℝ≥0∞)⁻¹^k) (fun s => ?_)).trans_eq (lintegral_const _)
    apply (measure_mono (t := {x : E | ∃ a : ℝ, 0<a ∧ a≤R ∧
        ρ s (closedBall x a)< (2:ℝ≥0∞)⁻¹^k*ν s (closedBall x a)}) ?_).trans
    · simpa only [measure_univ,mul_one] using H (ρ s) (ν s) R ((2:ℝ≥0∞)⁻¹^k)
    · rintro x ⟨n,hn⟩; exact ⟨r n,(hr n).1,(hr n).2,hn⟩
  change (∫⁻ z, ∑' k : ℕ, (A k).indicator (fun _ => (1:ℝ≥0∞)) z ∂m ⊗ₘ ρ) ≠ ⊤
  rw [lintegral_tsum (fun k => (tests k).aemeasurable)]
  have id (k : ℕ) : (∫⁻ z, (A k).indicator (fun _ => (1:ℝ≥0∞)) z ∂m ⊗ₘ ρ)=(m ⊗ₘ ρ) (A k) := by
    rw [lintegral_indicator (meas k)]; simp [A]
  simp_rw [id]
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum tail)
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp only [ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]; norm_num)) (measure_ne_top _ _)

/-- Information in a ball, in nats. Null balls are immaterial under the
realized branch law. -/
def branchBallInfo (ρ ν : Measure E) (x : E) (r : ℝ) : ℝ :=
  -Real.log ((ρ (closedBall x r) / ν (closedBall x r)).toReal)

/-- A single integrable majorant dominates the information at every scale
under the joint state and branch observation law. -/
theorem branchBallInfo_dominated (m : Measure S) [IsFiniteMeasure m]
    (ρ ν : Kernel S E) [IsFiniteKernel ρ] [IsMarkovKernel ν] (le : ∀ s, ρ s≤ν s)
    {R : ℝ} (r : ℕ → ℝ) (hr : ∀ n, 0<r n ∧ r n≤R) :
    ∃ D : S × E → ℝ, Measurable D ∧ Integrable D (m ⊗ₘ ρ) ∧
      ∀ᵐ z ∂m ⊗ₘ ρ, ∀ n, |branchBallInfo (ρ z.1) (ν z.1) z.2 (r n)|≤D z := by
  classical
  let A := lightScale ρ ν r
  let G (z : S × E) := ∑' k : ℕ, (A k).indicator (fun _ => (1:ℝ≥0∞)) z
  obtain ⟨meas,fin⟩ := branch_information_envelope m ρ ν r hr
  change Measurable G at meas
  let D (z : S × E) := (G z).toReal*Real.log 2+Real.log 2
  have intG := integrable_toReal_of_lintegral_ne_top meas.aemeasurable fin
  refine ⟨D,(meas.ennreal_toReal.mul_const _).add_const _,(intG.mul_const _).add (integrable_const _),?_⟩
  filter_upwards [ae_lt_top meas fin] with z gz
  let k := ⌊(G z).toReal⌋₊+1
  have kg : (G z).toReal<(k:ℝ) := by simpa [k] using Nat.lt_floor_add_one (G z).toReal
  have out : z ∉ A k := by
    rintro ⟨n,hn⟩
    have mem (j : ℕ) (hj : j<k) : z ∈ A j := by
      refine ⟨n,hn.trans_le ?_⟩
      exact mul_le_mul_right' (pow_le_pow_of_le_one (zero_le _) (by norm_num : (2:ℝ≥0∞)⁻¹≤1) hj.le) _
    have bound := ENNReal.sum_le_tsum (f := fun j => (A j).indicator (fun _ => (1:ℝ≥0∞)) z) (Finset.range k)
    have eq : ∑ j ∈ Finset.range k, (A j).indicator (fun _ => (1:ℝ≥0∞)) z = k := by
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞)) (fun j hj => indicator_of_mem (mem j (Finset.mem_range.mp hj)) _)]
      simp
    rw [eq] at bound
    exact (not_le_of_gt kg) (by simpa using ENNReal.toReal_mono gz.ne bound)
  intro n
  let B := closedBall z.2 (r n)
  have lower : (2:ℝ≥0∞)⁻¹^k * ν z.1 B ≤ ρ z.1 B := le_of_not_gt fun h => out ⟨n,h⟩
  have upper : (ρ z.1 B).toReal ≤ (ν z.1 B).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (le _ _)
  let L := ((ρ z.1 B).toReal / (ν z.1 B).toReal)
  have logpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  change |-Real.log ((ρ z.1 B / ν z.1 B).toReal)| ≤ (G z).toReal*Real.log 2+Real.log 2
  rw [ENNReal.toReal_div,abs_neg]
  by_cases zero : (ν z.1 B).toReal=0
  · rw [zero,div_zero,Real.log_zero,abs_zero]; positivity
  have nz := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm zero)
  have lo : ((2:ℝ)⁻¹)^k ≤ L := by
    apply (le_div_iff₀ nz).2
    simpa [ENNReal.toReal_mul,ENNReal.toReal_pow] using ENNReal.toReal_mono (measure_ne_top _ _) lower
  have hi : L≤1 := (div_le_one nz).2 upper
  have p := pow_pos (by norm_num : 0<(2:ℝ)⁻¹) k
  have lg := Real.log_le_log p lo
  change |Real.log L| ≤ _
  rw [abs_of_nonpos (Real.log_nonpos (p.le.trans lo) hi)]
  rw [Real.log_pow,Real.log_inv] at lg
  have kk : (k:ℝ)≤(G z).toReal+1 := by dsimp [k]; push_cast; linarith [Nat.floor_le (ENNReal.toReal_nonneg (a := G z))]
  linarith [mul_le_mul_of_nonneg_right kk logpos.le]

theorem measurable_branchBallInfo (ρ ν : Kernel S E) [IsSFiniteKernel ρ] [IsSFiniteKernel ν] (r : ℝ) :
    Measurable (fun z : S × E => branchBallInfo (ρ z.1) (ν z.1) z.2 r) :=
  (((measurable_ball_kernel ρ r).div (measurable_ball_kernel ν r)).ennreal_toReal.log).neg

theorem branchBallInfo_tendsto {ρ ν : Measure E} [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (ac : ρ ≪ ν) : ∀ᵐ x ∂ρ, Tendsto (branchBallInfo ρ ν x) (𝓝[>] 0)
      (𝓝 (-Real.log (ρ.rnDeriv ν x).toReal)) := by
  filter_upwards [ac.ae_le (Besicovitch.ae_tendsto_rnDeriv ρ ν),
    Measure.rnDeriv_pos ac,ac.ae_le (Measure.rnDeriv_lt_top ρ ν)] with x lim pos fin
  exact ((Real.continuousAt_log (ENNReal.toReal_pos pos.ne' fin.ne).ne').tendsto.comp
    ((ENNReal.continuousAt_toReal fin.ne).tendsto.comp lim)).neg

end Takagi
