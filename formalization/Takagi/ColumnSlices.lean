import Takagi.DyadicMartingale
import Takagi.CPSliceDimension

/-! # Slices seen through dyadic columns

The information of the realized vertical cell, conditioned on the realized
column of depth `m`, converges to the realized slice information as the
columns shrink. Consequently a vanishing column deficit forces the slice
dimension of almost every ergodic component to be at least the height
dimension. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Column of depth `m` of the square containing the point. -/
def cubeColumn (m : ℕ) (v : ObservationCube 2) : Set (ObservationCube 2) := cubeX ⁻¹' dyadicCell m (cubeX v)

/-- Row of depth `l` of the square containing the point. -/
def cubeRow (l : ℕ) (v : ObservationCube 2) : Set (ObservationCube 2) := cubeY ⁻¹' dyadicCell l (cubeY v)

/-- Information of the realized row given the realized column. -/
def columnSliceInfo (m l : ℕ) (p : PlanarPair) : ℝ :=
  -Real.log (p.1.val.real (cubeColumn m p.2 ∩ cubeRow l p.2) / p.1.val.real (cubeColumn m p.2))

/-- Deficit of the column-conditioned row information below `t` bits per level. -/
def columnSliceDeficit (t : ℝ) (m l : ℕ) (p : PlanarPair) : ℝ :=
  max 0 (t - columnSliceInfo m l p / (l * Real.log 2))

theorem measurable_label_mass (m l : ℕ) :
    Measurable (fun p : PlanarPair => p.1.val.real (cubeColumn m p.2 ∩ cubeRow l p.2)) ∧
    Measurable (fun p : PlanarPair => p.1.val.real (cubeColumn m p.2)) := by
  have lx : Measurable (fun v : ObservationCube 2 => dyadicLabel m (cubeX v)) := (measurable_dyadicLabel m).comp measurable_cubeX
  have ly : Measurable (fun v : ObservationCube 2 => dyadicLabel l (cubeY v)) := (measurable_dyadicLabel l).comp measurable_cubeY
  constructor
  · let g (q : PlanarLaw × (ℤ × ℤ)) : ℝ := q.1.val.real ({w | dyadicLabel m (cubeX w) = q.2.1} ∩ {w | dyadicLabel l (cubeY w) = q.2.2})
    have mg : Measurable g := measurable_from_prod_countable fun j =>
      (resampleLaw.measurable_coe (show MeasurableSet ({w | dyadicLabel m (cubeX w) = j.1} ∩
        {w | dyadicLabel l (cubeY w) = j.2}) from
        (lx (measurableSet_singleton j.1)).inter (ly (measurableSet_singleton j.2)))).ennreal_toReal
    exact mg.comp (measurable_fst.prodMk ((lx.comp measurable_snd).prodMk (ly.comp measurable_snd)))
  · let g (q : PlanarLaw × ℤ) : ℝ := q.1.val.real {w | dyadicLabel m (cubeX w) = q.2}
    have mg : Measurable g := measurable_from_prod_countable fun j =>
      (resampleLaw.measurable_coe (lx (measurableSet_singleton _))).ennreal_toReal
    exact mg.comp (measurable_fst.prodMk (lx.comp measurable_snd))

theorem measurable_columnSliceInfo (m l : ℕ) : Measurable (columnSliceInfo m l) :=
  (Real.measurable_log.comp ((measurable_label_mass m l).1.div (measurable_label_mass m l).2)).neg

theorem measurable_columnSliceDeficit (t : ℝ) (m l : ℕ) : Measurable (columnSliceDeficit t m l) :=
  measurable_const.max (measurable_const.sub ((measurable_columnSliceInfo m l).div_const _))

theorem columnSliceDeficit_bounds {t : ℝ} (ht : 0 ≤ t) (m l : ℕ) (p : PlanarPair) :
    0 ≤ columnSliceDeficit t m l p ∧ columnSliceDeficit t m l p ≤ t := by
  refine ⟨le_max_left _ _, max_le ht ?_⟩
  have : 0 ≤ columnSliceInfo m l p := by
    apply neg_nonneg.2
    apply Real.log_nonpos (div_nonneg measureReal_nonneg measureReal_nonneg)
    rcases (measureReal_nonneg : 0 ≤ p.1.val.real (cubeColumn m p.2)).eq_or_lt with h | h
    · rw [← h, div_zero]; exact zero_le_one
    · exact (div_le_one h).2 (measureReal_mono inter_subset_left)
  have : 0 ≤ columnSliceInfo m l p / (l * Real.log 2) := div_nonneg this (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by norm_num)))
  linarith

/-- Column averages of the slice masses are the column-conditioned row masses. -/
theorem cellAverage_slice (η : PlanarLaw) (m l : ℕ) (j : ℤ) (v : ObservationCube 2) :
    cellAverage (horizKernel η) (fun x => (sliceKernel (η, x) (dyadicLabel l ⁻¹' {j})).toReal) m (cubeX v) =
      η.val.real (cubeColumn m v ∩ cubeY ⁻¹' (dyadicLabel l ⁻¹' {j})) / η.val.real (cubeColumn m v) := by
  have mC := measurableSet_dyadicCell m (cubeX v)
  have mD : MeasurableSet (dyadicLabel l ⁻¹' {j}) := measurable_dyadicLabel l (measurableSet_singleton j)
  have mk : Measurable (fun x => sliceKernel (η, x) (dyadicLabel l ⁻¹' {j})) :=
    (sliceKernel.measurable_coe mD).comp measurable_prodMk_left
  unfold cellAverage
  congr 1
  · rw [integral_toReal mk.aemeasurable.restrict (Eventually.of_forall fun x => measure_lt_top _ _)]
    have : ∫⁻ x in dyadicCell m (cubeX v), sliceKernel (η, x) (dyadicLabel l ⁻¹' {j}) ∂horizKernel η =
        (η.val.map cubePair) (dyadicCell m (cubeX v) ×ˢ (dyadicLabel l ⁻¹' {j})) := by
      rw [planar_disintegration, Measure.compProd_apply_prod mC mD]; rfl
    rw [this, Measure.map_apply measurable_cubePair (mC.prod mD), measureReal_def]
    rfl
  · rw [horizKernel_apply, measureReal_def, measureReal_def, Measure.map_apply measurable_cubeX mC]
    rfl

/-- Column-conditioned row information converges to the realized slice information. -/
theorem ae_columnSliceInfo_tendsto {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    ∀ᵐ p ∂P, ∀ l, Tendsto (fun m => columnSliceInfo m l p) atTop (𝓝 (sliceInfo l p)) := by
  let R (m l : ℕ) (p : PlanarPair) := p.1.val.real (cubeColumn m p.2 ∩ cubeRow l p.2) / p.1.val.real (cubeColumn m p.2)
  let G (l : ℕ) (p : PlanarPair) := (sliceKernel (sliceState p) (dyadicCell l (cubeY p.2))).toReal
  have mR (m l : ℕ) : Measurable (R m l) := (measurable_label_mass m l).1.div (measurable_label_mass m l).2
  have mG (l : ℕ) : Measurable (G l) :=
    ((measurable_slice_cell l).comp (measurable_sliceState.prodMk (measurable_cubeY.comp measurable_snd))).ennreal_toReal
  have mset : MeasurableSet {p | ∀ l, Tendsto (fun m => R m l p) atTop (𝓝 (G l p))} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun l => measurableSet_tendsto_fun (fun m => mR m l) (mG l)
  have conv : ∀ᵐ p ∂P, ∀ l, Tendsto (fun m => R m l p) atTop (𝓝 (G l p)) := by
    rw [ad.disintegrate]
    apply Measure.ae_compProd_of_ae_ae mset
    apply Eventually.of_forall; intro η
    have each : ∀ᵐ x ∂horizKernel η, ∀ l j, Tendsto (fun m => cellAverage (horizKernel η)
        (fun x => (sliceKernel (η, x) (dyadicLabel l ⁻¹' {j})).toReal) m x) atTop
        (𝓝 ((sliceKernel (η, x) (dyadicLabel l ⁻¹' {j})).toReal)) := by
      rw [ae_all_iff]; intro l; rw [ae_all_iff]; intro j
      have mD : MeasurableSet (dyadicLabel l ⁻¹' {j}) := measurable_dyadicLabel l (measurableSet_singleton j)
      apply cellAverage_tendsto _ ((sliceKernel.measurable_coe mD).comp measurable_prodMk_left).ennreal_toReal
      intro x
      exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
    have each' : ∀ᵐ x ∂(η.val.map cubeX), ∀ l j, Tendsto (fun m => cellAverage (horizKernel η)
        (fun x => (sliceKernel (η, x) (dyadicLabel l ⁻¹' {j})).toReal) m x) atTop
        (𝓝 ((sliceKernel (η, x) (dyadicLabel l ⁻¹' {j})).toReal)) := by
      rw [← horizKernel_apply]; exact each
    filter_upwards [ae_of_ae_map measurable_cubeX.aemeasurable each'] with v hv l
    have h := hv l (dyadicLabel l (cubeY v))
    simp only [cellAverage_slice] at h
    exact h
  filter_upwards [conv, ae_slice_cell_pos ad] with p hp hpos l
  have pos : G l p ≠ 0 := (ENNReal.toReal_pos (hpos l).ne' (measure_ne_top _ _)).ne'
  exact ((hp l).log pos).neg

/-- Vanishing column deficits force slice dimension at least `t` on almost
every ergodic component. -/
theorem slices_of_column_deficit {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (C : Kernel E PlanarPair) [IsMarkovKernel C] (good : ∀ᵐ e ∂ν, DyadicCP (C e)) {t : ℝ} (ht : 0 ≤ t)
    (deficit : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ m, ∫ p, columnSliceDeficit t m l p ∂(ν ⊗ₘ C).snd ≤ ε) :
    ∀ᵐ e ∂ν, t ≤ cpSliceDimension (C e) := by
  let D (l : ℕ) (p : PlanarPair) := max 0 (t - sliceInfo l p / (l * Real.log 2))
  have mD (l : ℕ) : Measurable (D l) := measurable_const.max (measurable_const.sub ((measurable_sliceInfo l).div_const _))
  have Db (l : ℕ) (p : PlanarPair) : ‖D l p‖ ≤ t := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le ht (by linarith [div_nonneg (sliceInfo_nonneg l p) (mul_nonneg (Nat.cast_nonneg l)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))])
  have colb (m l : ℕ) (p : PlanarPair) : ‖columnSliceDeficit t m l p‖ ≤ t := by
    rw [Real.norm_eq_abs, abs_of_nonneg (columnSliceDeficit_bounds ht m l p).1]
    exact (columnSliceDeficit_bounds ht m l p).2
  -- convergence of the column deficits on the mixture
  have mix_lim (l : ℕ) : Tendsto (fun m => ∫ p, columnSliceDeficit t m l p ∂(ν ⊗ₘ C).snd) atTop
      (𝓝 (∫ p, D l p ∂(ν ⊗ₘ C).snd)) := by
    have mset : MeasurableSet {z : E × PlanarPair | Tendsto (fun m => columnSliceDeficit t m l z.2) atTop (𝓝 (D l z.2))} :=
      measurableSet_tendsto_fun (fun m => (measurable_columnSliceDeficit t m l).comp measurable_snd)
        ((mD l).comp measurable_snd)
    have pt : ∀ᵐ z ∂ν ⊗ₘ C, Tendsto (fun m => columnSliceDeficit t m l z.2) atTop (𝓝 (D l z.2)) := by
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
    simp only [e1 _ (measurable_columnSliceDeficit t _ l), e1 _ (mD l)]
    exact H
  have bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∫ p, D l p ∂(ν ⊗ₘ C).snd ≤ ε := by
    intro ε hε
    filter_upwards [deficit ε hε] with l hl
    exact le_of_tendsto (mix_lim l) (Eventually.of_forall hl)
  -- Jensen on each component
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
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have L : 0 < ((l + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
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
    obtain ⟨l, hl⟩ := ((bound ε hε).and (eventually_ge_atTop 1)).exists
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' hl.2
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
      _ ≤ ε := hl.1
      _ = 0 + ε := by ring
  have ae0 := (integral_eq_zero_iff_of_nonneg (fun e => le_max_left _ _) idef).1 zero
  filter_upwards [ae0] with e he
  have : max 0 (t - v e) = 0 := he
  have := le_of_max_le_right this.le
  linarith

end Takagi
