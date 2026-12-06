import Takagi.CPInformation
import Takagi.JointGridEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Continuity of the one-step entropy test at the limiting marked
CP-distributions. The closed cube includes the address of its right
face. Entropy is bounded even when some children have zero mass. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private noncomputable def childAddresses (d : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (fun j : Fin d → Fin 3 => fun i => (j i).val)

private theorem child_addresses_mem {d : ℕ} (x : ObservationCube d) : childIndex x ∈ childAddresses d := by
  have nn i : 0 ≤ childIndex x i := Int.floor_nonneg.2 (mul_nonneg (by norm_num) (x i).2.1)
  have lt i : childIndex x i < 3 := Int.floor_lt.2 (by push_cast; linarith [(x i).2.2])
  let j (i : Fin d) : Fin 3 := ⟨(childIndex x i).toNat,by have := lt i; omega⟩
  exact Finset.mem_image.2 ⟨j,Finset.mem_univ _,funext fun i => Int.toNat_of_nonneg (nn i)⟩

private theorem child_meas (d : ℕ) : Measurable (childIndex (d := d)) :=
  measurable_pi_lambda _ fun i => Int.measurable_floor.comp
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)))

private theorem dyadic_one_sum {d : ℕ} (q : ProbabilityMeasure (ObservationCube d)) :
    dyadicEntropy 1 q = ∑ j ∈ childAddresses d, Real.negMulLog (q.val.real (childIndex ⁻¹' {j})) := by
  have eq (x : ObservationCube d) : dyadicWord 1 ⁻¹' {dyadicWord 1 x}= childIndex ⁻¹' {childIndex x} := by
    have scale : cubeAddress (d := d) 1 = childIndex := by funext y i; simp [cubeAddress,childIndex]
    simpa only [zero_add,scale] using dyadicWord_cell_eq_grid 0 x
  change (∫ x, -Real.log (q.val (dyadicWord 1 ⁻¹' {dyadicWord 1 x})).toReal ∂q.val) = _
  simp_rw [eq]
  have H := finite_observation_sum q.val (child_meas d) (childAddresses d) (Eventually.of_forall child_addresses_mem)
    (fun j => -Real.log (q.val.real (childIndex ⁻¹' {j})))
  rw [←show (∑ j ∈ childAddresses d, q.val.real (childIndex ⁻¹' {j}) * (-Real.log (q.val.real (childIndex ⁻¹' {j})))) =
    ∑ j ∈ childAddresses d, Real.negMulLog (q.val.real (childIndex ⁻¹' {j})) by simp [Real.negMulLog]]
  exact H

theorem dyadic_one_entropy_continuousAt {d : ℕ} (q : ProbabilityMeasure (ObservationCube d))
    (avoid : q.val (rationalCubeFaces d)=0) : ContinuousAt (dyadicEntropy 1) q := by
  simp_rw [funext dyadic_one_sum]
  exact tendsto_finset_sum _ (fun j _ => Real.continuous_negMulLog.continuousAt.comp (child_mass_continuousAt q avoid j))

theorem measurable_dyadic_one_entropy (d : ℕ) : Measurable (dyadicEntropy (d := d) 1) := by
  rw [funext dyadic_one_sum]
  exact Finset.measurable_sum _ fun j _ => Real.continuous_negMulLog.measurable.comp
    (resampleLaw.measurable_coe ((child_meas d) (measurableSet_singleton j))).ennreal_toReal

private theorem dyadic_one_range {d : ℕ} (q : ProbabilityMeasure (ObservationCube d)) :
    dyadicEntropy 1 q ∈ Icc 0 (↑(childAddresses d).card : ℝ) := by
  rw [dyadic_one_sum]
  let mass (j : Fin d → ℤ) := q.val.real (childIndex ⁻¹' {j})
  have one j : q.val.real (childIndex ⁻¹' {j}) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one
  refine ⟨Finset.sum_nonneg fun j _ => Real.negMulLog_nonneg measureReal_nonneg (one j),?_⟩
  have each j : Real.negMulLog (mass j)≤1 := by
    have nonneg : 0≤mass j := measureReal_nonneg
    rcases eq_or_lt_of_le nonneg with eq|lt
    · simp [←eq,Real.negMulLog]
    · have h := mul_le_mul_of_nonneg_left (neg_le_neg (Real.neg_inv_le_log lt.le)) lt.le
      simpa only [Real.negMulLog,neg_mul,mul_neg,neg_neg,mul_inv_cancel₀ lt.ne'] using h
  simpa using Finset.sum_le_sum (s := childAddresses d) (fun j _ => each j)

theorem dyadic_one_bounded (d : ℕ) : ∃ M : ℝ, ∀ q : ProbabilityMeasure (ObservationCube d), ‖dyadicEntropy 1 q‖≤M := by
  refine ⟨(childAddresses d).card,fun q => ?_⟩
  have b := dyadic_one_range q
  simpa only [Real.norm_eq_abs,abs_of_nonneg b.1] using b.2

set_option maxHeartbeats 900000 in
/-- A bounded test at a uniformly selected depth averages the same test
over all individual depths of the window. -/
theorem sampled_window_mean_test {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
    {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (length : ℕ → ℕ)
    {s : Ω → S} (ms : Measurable s) {a u : Ω → Fin d → ℝ} (ma : Measurable a) (mu : Measurable u)
    {w : Ω → W} (mw : Measurable w) (n : ℕ)
    (f : ProbabilityMeasure (ObservationCube d) × ObservationCube d → ℝ) (mf : Measurable f)
    (M : ℝ) (bound : ∀ p, ‖f p‖≤M) :
    let P := cellWindowPair μ (fun x => ((s x,a x),w x)) a u
    let Y := sampledWindowPair μ length s a u w n
    (∫ p, f (Y p) ∂(windowDepthLaw length).prod μ) =
      ((length n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (length n+1), ∫ x, f (P (n+j) x) ∂μ := by
  intro P Y
  let g (j : ℕ) (x : Ω) := f (P (n+j) x)
  have mg j : Measurable (g j) := mf.comp (measurable_cell_pair μ ((ms.prodMk ma).prodMk mw) ma mu (n+j))
  have cap j x : ‖g j x‖≤M := bound _
  have repl := (selected_cell_pair μ length ms ma mu mw n).2
  calc
    _ = ∫ p : (ℕ → ℕ) × Ω, g (p.1 n) p.2 ∂(windowDepthLaw length).prod μ := by
      apply integral_congr_ae
      filter_upwards [repl] with p hp
      change f (Y p) = f (P (n+p.1 n) p.2)
      exact congrArg f hp
    _ = _ := integral_uniform_window_depth μ length n g mg M cap

set_option maxHeartbeats 900000 in
/-- Entropy at a uniformly selected depth equals the arithmetic mean
of the individual depth entropies, using the same state and prefix. -/
theorem sampled_window_mean_entropy {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
    {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (length : ℕ → ℕ)
    {s : Ω → S} (ms : Measurable s) {a u : Ω → Fin d → ℝ} (ma : Measurable a) (mu : Measurable u)
    {w : Ω → W} (mw : Measurable w) (n : ℕ) :
    let P := cellWindowPair μ (fun x => ((s x,a x),w x)) a u
    let Y := sampledWindowPair μ length s a u w n
    (∫ p, dyadicEntropy 1 (Y p).1 ∂(windowDepthLaw length).prod μ) =
      ((length n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (length n+1), ∫ x, dyadicEntropy 1 (P (n+j) x).1 ∂μ := by
  apply sampled_window_mean_test μ length ms ma mu mw n _ ((measurable_dyadic_one_entropy d).comp measurable_fst) ((childAddresses d).card:ℝ)
  intro p
  have e := dyadic_one_range p.1
  simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg e.1] using e.2

/-- Passing the actual one-step entropy through a marked weak limit,
on every measurable set of marks. Zero limiting boundary mass suffices. -/
theorem MarkedSampleLimit.one_step_entropy {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Y : ℕ → Ω → ProbabilityMeasure (ObservationCube d) × ObservationCube d} (my : ∀ n, Measurable (Y n))
    {k : ℕ → ℕ} {Q : Kernel Z (ProbabilityMeasure (ObservationCube d) × ObservationCube d)} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Y k Q) (faces : ∀ᵐ a ∂μ.map z, ∀ᵐ p ∂Q a, p.1.val (rationalCubeFaces d)=0)
    {E : Set Z} (me : MeasurableSet E) :
    Tendsto (fun n => ∫ x in z ⁻¹' E, dyadicEntropy 1 (Y (k n) x).1 ∂μ) atTop
      (𝓝 (∫ p in Prod.fst ⁻¹' E, dyadicEntropy 1 p.2.1 ∂(μ.map z ⊗ₘ Q))) := by
  let I := Icc (0:ℝ) (↑(childAddresses d).card : ℝ)
  let T (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d) : I := ⟨_,dyadic_one_range p.1⟩
  have mt : Measurable T := ((measurable_dyadic_one_entropy d).comp measurable_fst).subtype_mk
  have regular : ∀ᵐ a ∂μ.map z, ∀ᵐ p ∂Q a, ContinuousAt T p := faces.mono fun _ ha =>
    ha.mono fun p hp => tendsto_subtype_rng.2 ((dyadic_one_entropy_continuousAt p.1 hp).comp continuousAt_fst)
  let f : I →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨Subtype.val,continuous_subtype_val⟩
  exact lim.map_event μ mz my mt regular me f

/-- The conditional dyadic windows admit a single subsequence on which
the mean one-step entropy converges on every measurable mark event. -/
theorem conditional_dyadic_cp_entropy {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Ω → S} (ms : Measurable s) {u : Ω → Fin d → ℝ} (mu : Measurable u)
    (length : ℕ → ℕ) (grow : Tendsto length atTop atTop)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    {w : (n : ℕ) → Ω × (Fin d → PhaseCircle) → W n} (mw : ∀ n, Measurable (w n)) :
    let μ₀ := μ.prod (gridShiftLaw d)
    let M := (windowDepthLaw length).prod μ₀
    let A (p : Ω × (Fin d → PhaseCircle)) := fun i => unitRep (p.2 i)
    let Z (p : (ℕ → ℕ) × (Ω × (Fin d → PhaseCircle))) := ((s p.2.1,A p.2),u p.2.1)
    let Y n := sampledWindowPair μ₀ length (s ∘ Prod.fst) A (u ∘ Prod.fst) (w n) n
    ∃ (k : ℕ → ℕ) (Q : Kernel _ (ProbabilityMeasure (ObservationCube d) × ObservationCube d)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
      (∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces d ∧ p.1.val (rationalCubeFaces d)=0) ∧
      ∀ E, MeasurableSet E → Tendsto (fun n => ∫ x in Z ⁻¹' E, dyadicEntropy 1 (Y (k n) x).1 ∂M) atTop
        (𝓝 (∫ p in Prod.fst ⁻¹' E, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q))) := by
  intro μ₀ M A Z Y
  obtain ⟨k,Q,mk,mQ,lim,prop⟩ := conditional_dyadic_cp μ ms mu length grow mw
  haveI := mQ
  have ma : Measurable A := measurable_pi_lambda _ fun i =>
    unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have mz : Measurable Z := (((ms.comp measurable_fst).prodMk ma).prodMk (mu.comp measurable_fst)).comp measurable_snd
  have my n : Measurable (Y n) := (selected_cell_pair μ₀ length (ms.comp measurable_fst) ma (mu.comp measurable_fst) (mw n) n).1
  exact ⟨k,Q,mk,mQ,lim,prop,fun _ me => lim.one_step_entropy M mz my
    (prop.mono fun _ h => h.2.mono fun _ p => p.2) me⟩

end Takagi
