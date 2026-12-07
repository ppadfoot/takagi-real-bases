import Takagi.ColumnSlices

/-! # Realized slice deficits at individual marks

The column deficit of a mixture of dyadic CP laws gives the deficit of the
realized slice information, and by Jensen's inequality a vanishing realized
deficit forces the slice dimension of almost every ergodic component to be at
least the height dimension. Unlike the column deficit, the realized deficit
passes to almost every mark of a marked CP limit. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Deficit of the realized slice information at depth `l`. -/
def sliceDeficit (t : ℝ) (l : ℕ) (p : PlanarPair) : ℝ :=
  max 0 (t - sliceInfo l p / (l * Real.log 2))

theorem measurable_sliceDeficit (t : ℝ) (l : ℕ) : Measurable (sliceDeficit t l) :=
  measurable_const.max (measurable_const.sub ((measurable_sliceInfo l).div_const _))

theorem sliceDeficit_bounds {t : ℝ} (ht : 0 ≤ t) (l : ℕ) (p : PlanarPair) :
    0 ≤ sliceDeficit t l p ∧ sliceDeficit t l p ≤ t := by
  refine ⟨le_max_left _ _, max_le ht ?_⟩
  have : 0 ≤ sliceInfo l p / (l * Real.log 2) := div_nonneg (sliceInfo_nonneg l p)
    (mul_nonneg (Nat.cast_nonneg l) (Real.log_nonneg (by norm_num)))
  linarith

theorem norm_sliceDeficit_le {t : ℝ} (ht : 0 ≤ t) (l : ℕ) (p : PlanarPair) : ‖sliceDeficit t l p‖ ≤ t := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sliceDeficit_bounds ht l p).1]
  exact (sliceDeficit_bounds ht l p).2

/-- Column deficits on a mixture of dyadic CP laws give realized slice deficits. -/
theorem realized_of_column_deficit {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (C : Kernel E PlanarPair) [IsMarkovKernel C] (good : ∀ᵐ e ∂ν, DyadicCP (C e)) {t : ℝ} (ht : 0 ≤ t)
    (deficit : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ m, ∫ p, columnSliceDeficit t m l p ∂(ν ⊗ₘ C).snd ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∫ p, sliceDeficit t l p ∂(ν ⊗ₘ C).snd ≤ ε := by
  have colb (m l : ℕ) (p : PlanarPair) : ‖columnSliceDeficit t m l p‖ ≤ t := by
    rw [Real.norm_eq_abs, abs_of_nonneg (columnSliceDeficit_bounds ht m l p).1]
    exact (columnSliceDeficit_bounds ht m l p).2
  have mix_lim (l : ℕ) : Tendsto (fun m => ∫ p, columnSliceDeficit t m l p ∂(ν ⊗ₘ C).snd) atTop
      (𝓝 (∫ p, sliceDeficit t l p ∂(ν ⊗ₘ C).snd)) := by
    have mset : MeasurableSet {z : E × PlanarPair |
        Tendsto (fun m => columnSliceDeficit t m l z.2) atTop (𝓝 (sliceDeficit t l z.2))} :=
      measurableSet_tendsto_fun (fun m => (measurable_columnSliceDeficit t m l).comp measurable_snd)
        ((measurable_sliceDeficit t l).comp measurable_snd)
    have pt : ∀ᵐ z ∂ν ⊗ₘ C, Tendsto (fun m => columnSliceDeficit t m l z.2) atTop (𝓝 (sliceDeficit t l z.2)) := by
      apply Measure.ae_compProd_of_ae_ae mset
      filter_upwards [good] with e he
      letI := he.1
      filter_upwards [ae_columnSliceInfo_tendsto he.2.1] with p hp
      exact (tendsto_const_nhds.max (tendsto_const_nhds.sub ((hp l).div_const _)))
    have H := tendsto_integral_of_dominated_convergence (μ := ν ⊗ₘ C) (fun _ => t)
      (fun m => ((measurable_columnSliceDeficit t m l).comp measurable_snd).aestronglyMeasurable)
      (integrable_const _) (fun m => Eventually.of_forall fun z => colb m l z.2) pt
    have e1 (f : PlanarPair → ℝ) (mf : Measurable f) : ∫ p, f p ∂(ν ⊗ₘ C).snd = ∫ z, f z.2 ∂(ν ⊗ₘ C) :=
      integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable
    simp only [e1 _ (measurable_columnSliceDeficit t _ l), e1 _ (measurable_sliceDeficit t l)]
    exact H
  intro ε hε
  filter_upwards [deficit ε hε] with l hl
  exact le_of_tendsto (mix_lim l) (Eventually.of_forall hl)

/-- Jensen's inequality on each component: a realized slice deficit that is
small at some depth forces the slice dimension of almost every component. -/
theorem slices_of_realized_deficit {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (C : Kernel E PlanarPair) [IsMarkovKernel C] (good : ∀ᵐ e ∂ν, DyadicCP (C e)) {t : ℝ} (ht : 0 ≤ t)
    (realized : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, ∫ p, sliceDeficit t (l + 1) p ∂(ν ⊗ₘ C).snd ≤ ε) :
    ∀ᵐ e ∂ν, t ≤ cpSliceDimension (C e) := by
  let D (l : ℕ) := sliceDeficit t l
  have mD (l : ℕ) : Measurable (D l) := measurable_sliceDeficit t l
  have Db (l : ℕ) (p : PlanarPair) : ‖D l p‖ ≤ t := norm_sliceDeficit_le ht l p
  let v (e : E) := cpSliceDimension (C e)
  have mv : Measurable v := by
    have := (measurable_sliceInfo 1).stronglyMeasurable.integral_kernel (κ := C)
    exact this.measurable.div_const _
  let def_e (e : E) := max 0 (t - v e)
  have md : Measurable def_e := measurable_const.max (measurable_const.sub mv)
  have jensen (l : ℕ) : ∀ᵐ e ∂ν, def_e e ≤ ∫ p, D (l + 1) p ∂C e := by
    filter_upwards [good] with e he
    letI := he.1
    have mean := cp_mean_sliceInfo he (l)
    have iD : Integrable (D (l + 1)) (C e) := (integrable_const t).mono' (mD _).aestronglyMeasurable
      (Eventually.of_forall (Db _))
    apply max_le (integral_nonneg fun p => le_max_left _ _)
    have : t - v e = ∫ p, (t - sliceInfo (l + 1) p / (((l + 1 : ℕ) : ℝ) * Real.log 2)) ∂C e := by
      rw [integral_sub (integrable_const t) ((integrable_sliceInfo he.2.1 _).div_const _), integral_div, mean]
      simp only [integral_const, measureReal_univ_eq_one, one_smul, v, cpSliceDimension]
      push_cast
      field_simp
      ring
    rw [this]
    exact integral_mono ((integrable_const t).sub ((integrable_sliceInfo he.2.1 _).div_const _)) iD
      (fun p => le_max_right _ _)
  have idef : Integrable def_e ν := (integrable_const t).mono' md.aestronglyMeasurable (Eventually.of_forall fun e => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    apply max_le ht
    have : 0 ≤ v e := div_nonneg (integral_nonneg (sliceInfo_nonneg 1)) (Real.log_nonneg (by norm_num))
    linarith)
  have zero : ∫ e, def_e e ∂ν = 0 := by
    apply le_antisymm _ (integral_nonneg fun e => le_max_left _ _)
    apply le_of_forall_pos_le_add; intro ε hε
    obtain ⟨l', hl⟩ := realized ε hε
    have iDl : Integrable (fun z : E × PlanarPair => D (l' + 1) z.2) (ν ⊗ₘ C) :=
      (integrable_const t).mono' ((mD _).comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall fun z => Db _ z.2)
    have comp : ∫ p, D (l' + 1) p ∂(ν ⊗ₘ C).snd = ∫ e, ∫ p, D (l' + 1) p ∂C e ∂ν := by
      rw [show (ν ⊗ₘ C).snd = (ν ⊗ₘ C).map Prod.snd from rfl,
        integral_map measurable_snd.aemeasurable (mD _).aestronglyMeasurable, Measure.integral_compProd iDl]
    have ii : Integrable (fun e => ∫ p, D (l' + 1) p ∂C e) ν := by
      apply (integrable_const t).mono' (mD _).stronglyMeasurable.integral_kernel.aestronglyMeasurable
      exact Eventually.of_forall fun e => (norm_integral_le_of_norm_le_const (Eventually.of_forall (Db _))).trans_eq (by simp)
    calc ∫ e, def_e e ∂ν ≤ ∫ e, ∫ p, D (l' + 1) p ∂C e ∂ν := integral_mono_ae idef ii (jensen l')
      _ = ∫ p, D (l' + 1) p ∂(ν ⊗ₘ C).snd := comp.symm
      _ ≤ ε := hl
      _ = 0 + ε := by ring
  have ae0 := (integral_eq_zero_iff_of_nonneg (fun e => le_max_left _ _) idef).1 zero
  filter_upwards [ae0] with e he
  have : max 0 (t - v e) = 0 := he
  have := le_of_max_le_right this.le
  linarith

/-- A realized deficit vanishing on a mixture vanishes along some depths at almost every mark. -/
theorem ae_mark_realized {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (Q : Kernel Z PlanarPair) [IsMarkovKernel Q] {t : ℝ} (ht : 0 ≤ t)
    (realized : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∫ p, sliceDeficit t l p ∂(μ ⊗ₘ Q).snd ≤ ε) :
    ∀ᵐ z ∂μ, ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, ∫ p, sliceDeficit t (l + 1) p ∂Q z ≤ ε := by
  let f (l : ℕ) (z : Z) := ∫ p, sliceDeficit t (l + 1) p ∂Q z
  have mf (l : ℕ) : Measurable (f l) :=
    (measurable_sliceDeficit t (l + 1)).stronglyMeasurable.integral_kernel.measurable
  have fb (l : ℕ) (z : Z) : 0 ≤ f l z ∧ f l z ≤ t :=
    ⟨integral_nonneg fun p => (sliceDeficit_bounds ht _ p).1,
      (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (μ := Q z)
        (Eventually.of_forall (norm_sliceDeficit_le ht (l + 1)))).trans_eq (by simp))⟩
  have fi (l : ℕ) : Integrable (f l) μ := (integrable_const t).mono' (mf l).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (fb l z).1]; exact (fb l z).2)
  have mix (l : ℕ) : ∫ p, sliceDeficit t (l + 1) p ∂(μ ⊗ₘ Q).snd = ∫ z, f l z ∂μ := by
    have iDl : Integrable (fun z : Z × PlanarPair => sliceDeficit t (l + 1) z.2) (μ ⊗ₘ Q) :=
      (integrable_const t).mono' ((measurable_sliceDeficit t _).comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall fun z => norm_sliceDeficit_le ht _ z.2)
    rw [show (μ ⊗ₘ Q).snd = (μ ⊗ₘ Q).map Prod.snd from rfl,
      integral_map measurable_snd.aemeasurable (measurable_sliceDeficit t _).aestronglyMeasurable,
      Measure.integral_compProd iDl]
  let B (k : ℕ) := ⋂ l : ℕ, {z | 1 / ((k:ℝ) + 1) < f l z}
  have mB (k : ℕ) : MeasurableSet (B k) :=
    MeasurableSet.iInter fun l => measurableSet_lt measurable_const (mf l)
  have null (k : ℕ) : μ (B k) = 0 := by
    by_contra hne
    have pos : 0 < μ.real (B k) := ENNReal.toReal_pos hne (measure_ne_top _ _)
    have kp : 0 < 1 / ((k:ℝ) + 1) := by positivity
    have ap : 0 < 1 / ((k:ℝ) + 1) * μ.real (B k) / 2 := by positivity
    obtain ⟨l, hl⟩ := ((realized _ ap).and (eventually_ge_atTop 1)).exists
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' hl.2
    have lower : 1 / ((k:ℝ) + 1) * μ.real (B k) ≤ ∫ z, f l' z ∂μ := by
      calc 1 / ((k:ℝ) + 1) * μ.real (B k) = ∫ z, (B k).indicator (fun _ => 1 / ((k:ℝ) + 1)) z ∂μ := by
            rw [integral_indicator_const _ (mB k), smul_eq_mul, mul_comm]
        _ ≤ ∫ z, f l' z ∂μ := by
            apply integral_mono ((integrable_const _).indicator (mB k)) (fi l')
            intro z
            by_cases hz : z ∈ B k
            · rw [indicator_of_mem hz]; exact (mem_iInter.1 hz l').le
            · rw [indicator_of_not_mem hz]; exact (fb l' z).1
    have upper := hl.1
    rw [mix] at upper
    linarith
  have all : ∀ᵐ z ∂μ, ∀ k, z ∉ B k := ae_all_iff.2 fun k => measure_zero_iff_ae_nmem.1 (null k)
  filter_upwards [all] with z hz ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have := hz k
  simp only [B, mem_iInter, mem_setOf_eq, not_forall, not_lt] at this
  obtain ⟨l, hl⟩ := this
  exact ⟨l, hl.trans hk.le⟩

end Takagi
