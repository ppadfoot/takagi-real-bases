import Takagi.ObservableKernel
import Takagi.ColumnHeightWindows

/-! # Averages over the classes of a countable label

A function of the state and the point that is constant on the classes of a
countable label of the point is recovered, at almost every sample, by its
average over the realized class. This turns quantities that are constant on
pieces into measurable functions of the state and the label. The local
dimension of a conditional law is unchanged by affine maps depending on the
state. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

variable {S : Type*} [MeasurableSpace S]

/-- Average of `f (s, ·)` over the class `lab (s, ·) = n`. -/
def classAverage (κ : Kernel S ℝ) (lab : S × ℝ → ℕ) (f : S × ℝ → ℝ) (p : S × ℕ) : ℝ :=
  (∫ x in {x | lab (p.1, x) = p.2}, f (p.1, x) ∂κ p.1) / (κ p.1 {x | lab (p.1, x) = p.2}).toReal

theorem measurable_classAverage (κ : Kernel S ℝ) [IsFiniteKernel κ] {lab : S × ℝ → ℕ} (mlab : Measurable lab)
    {f : S × ℝ → ℝ} (mf : Measurable f) : Measurable (classAverage κ lab f) := by
  refine measurable_from_prod_countable fun n => ?_
  have mset : MeasurableSet {q : S × ℝ | lab q = n} := mlab (measurableSet_singleton n)
  have num : Measurable (fun s => ∫ x in {x | lab (s, x) = n}, f (s, x) ∂κ s) := by
    have g : Measurable (fun q : S × ℝ => {q : S × ℝ | lab q = n}.indicator f q) := mf.indicator mset
    have := (g.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
    convert this using 2 with s
    have ms : MeasurableSet {x | lab (s, x) = n} := (mlab.comp measurable_prodMk_left) (measurableSet_singleton n)
    rw [← integral_indicator ms]
    rfl
  have den : Measurable (fun s => (κ s {x | lab (s, x) = n}).toReal) :=
    (Kernel.measurable_kernel_prodMk_left mset).ennreal_toReal
  exact num.div den

/-- At a point of a class of positive mass on which `f (s,·)` is constant
almost everywhere, the class average is the value. -/
theorem classAverage_eq (κ : Kernel S ℝ) [IsFiniteKernel κ] {lab : S × ℝ → ℕ} (mlab : Measurable lab)
    {f : S × ℝ → ℝ} {s : S} {x : ℝ} (pos : κ s {y | lab (s, y) = lab (s, x)} ≠ 0)
    (const : ∀ᵐ y ∂κ s, lab (s, y) = lab (s, x) → f (s, y) = f (s, x)) :
    classAverage κ lab f (s, lab (s, x)) = f (s, x) := by
  set C := {y | lab (s, y) = lab (s, x)}
  change (∫ y in C, f (s, y) ∂κ s) / (κ s C).toReal = f (s, x)
  have mC : MeasurableSet C := (mlab.comp measurable_prodMk_left) (measurableSet_singleton _)
  have e : (∫ y in C, f (s, y) ∂κ s) = ∫ y in C, f (s, x) ∂κ s :=
    setIntegral_congr_ae mC (const.mono fun y hy hc => hy hc)
  rw [e, setIntegral_const, smul_eq_mul]
  try simp only [Measure.real, Measure.restrict_apply_univ]
  have : (κ s C).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨pos, measure_ne_top _ _⟩
  field_simp

/-- The realized class has positive mass at almost every sample. -/
theorem ae_class_pos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : Kernel S ℝ) [IsMarkovKernel κ] {s : Ω → S} {X : Ω → ℝ} (ms : Measurable s) (mX : Measurable X)
    (joint : μ.map (fun ω => (s ω, X ω)) = μ.map s ⊗ₘ κ) {lab : S × ℝ → ℕ} (mlab : Measurable lab) :
    ∀ᵐ ω ∂μ, κ (s ω) {y | lab (s ω, y) = lab (s ω, X ω)} ≠ 0 := by
  have mset : MeasurableSet {q : S × ℝ | κ q.1 {y | lab (q.1, y) = lab q} ≠ 0} := by
    have h : Measurable (fun q : S × ℕ => κ q.1 {y | lab (q.1, y) = q.2}) := by
      refine measurable_from_prod_countable fun n => ?_
      exact Kernel.measurable_kernel_prodMk_left (mlab (measurableSet_singleton n))
    exact (h.comp (measurable_fst.prodMk mlab)) (measurableSet_singleton 0).compl
  have H : ∀ᵐ q ∂(μ.map s ⊗ₘ κ), κ q.1 {y | lab (q.1, y) = lab q} ≠ 0 := by
    apply Measure.ae_compProd_of_ae_ae mset
    apply Eventually.of_forall; intro a
    have null : κ a (⋃ n ∈ {n : ℕ | κ a {y | lab (a, y) = n} = 0}, {y | lab (a, y) = n}) = 0 :=
      (measure_biUnion_null_iff (to_countable _)).2 fun n hn => hn
    filter_upwards [measure_zero_iff_ae_nmem.1 null] with y hy h0
    exact hy (mem_biUnion (x := lab (a, y)) h0 rfl)
  rw [← joint, ae_map_iff (ms.prodMk mX).aemeasurable mset] at H
  exact H

/-- Local dimension is unchanged by an affine change of the variable. -/
theorem tendsto_rate_affine {ν : Measure ℝ} {y t K N : ℝ} (hN : 0 < N)
    (rate : Tendsto (fun r : ℝ => Real.log (ν.real (ball y r)) / Real.log r) (𝓝[>] 0) (𝓝 t)) :
    Tendsto (fun r : ℝ => Real.log ((ν.map (fun v => (v - K) / N)).real (ball ((y - K) / N) r)) / Real.log r)
      (𝓝[>] 0) (𝓝 t) := by
  have mφ : Measurable (fun v : ℝ => (v - K) / N) := (measurable_id.sub_const K).div_const N
  have pre (r : ℝ) : (fun v : ℝ => (v - K) / N) ⁻¹' ball ((y - K) / N) r = ball y (r * N) := by
    ext v
    simp only [mem_preimage, mem_ball, Real.dist_eq]
    rw [show (v - K) / N - (y - K) / N = (v - y) / N by ring, abs_div, abs_of_pos hN, div_lt_iff₀ hN]
  have eqm (r : ℝ) : (ν.map (fun v => (v - K) / N)).real (ball ((y - K) / N) r) = ν.real (ball y (r * N)) := by
    rw [Measure.real, Measure.map_apply mφ measurableSet_ball, pre]; rfl
  simp_rw [eqm]
  have scale : Tendsto (fun r : ℝ => r * N) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · have := (continuous_id.mul continuous_const : Continuous (fun r : ℝ => r * N)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact mul_pos hr hN
  have comp := rate.comp scale
  have ratio : Tendsto (fun r : ℝ => Real.log (r * N) / Real.log r) (𝓝[>] 0) (𝓝 1) := by
    have big : Tendsto (fun r : ℝ => Real.log r) (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
    have small : Tendsto (fun r : ℝ => Real.log N / Real.log r) (𝓝[>] 0) (𝓝 0) :=
      big.const_div_atBot _ |>.congr' (Eventually.of_forall fun _ => rfl)
    have e : ∀ᶠ r in 𝓝[>] (0:ℝ), Real.log (r * N) / Real.log r = 1 + Real.log N / Real.log r := by
      filter_upwards [self_mem_nhdsWithin, big.eventually_lt_atBot 0] with r hr hl
      rw [Real.log_mul hr.ne' hN.ne', add_div, div_self hl.ne]
    have := (tendsto_const_nhds (x := (1:ℝ))).add small
    rw [add_zero] at this
    exact this.congr' (e.mono fun r h => h.symm)
  have prod := comp.mul ratio
  rw [mul_one] at prod
  apply prod.congr'
  have big : Tendsto (fun r : ℝ => Real.log r) (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, big.eventually_lt_atBot 0, scale.eventually (big.eventually_lt_atBot 0)]
    with r hr hl hl'
  simp only [Function.comp_apply]
  have := hl.ne; have := hl'.ne
  field_simp

end Takagi
