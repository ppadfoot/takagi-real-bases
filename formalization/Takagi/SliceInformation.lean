import Takagi.PlanarSlices

/-! # Realized information of the vertical slices

For a planar pair the realized slice information at depth `l` is minus the
logarithm of the slice mass of the depth-`l` dyadic interval containing the
height of the point. Along an adapted magnification-invariant law it is an
additive cocycle, so its mean is linear in the depth. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Label of the depth-`l` dyadic interval. -/
def dyadicLabel (l : ℕ) (y : ℝ) : ℤ := ⌊(2:ℝ) ^ l * y⌋

/-- The depth-`l` dyadic interval containing a real number. -/
def dyadicCell (l : ℕ) (y : ℝ) : Set ℝ := dyadicLabel l ⁻¹' {dyadicLabel l y}

theorem measurable_dyadicLabel (l : ℕ) : Measurable (dyadicLabel l) :=
  Int.measurable_floor.comp (measurable_const.mul measurable_id)

theorem measurableSet_dyadicCell (l : ℕ) (y : ℝ) : MeasurableSet (dyadicCell l y) :=
  measurable_dyadicLabel l (measurableSet_singleton _)

theorem mem_dyadicCell (l : ℕ) (y : ℝ) : y ∈ dyadicCell l y := rfl

theorem dyadicCell_one (y : ℝ) : dyadicCell 1 y = halfCell ⌊2 * y⌋ := by
  ext z; simp [dyadicCell, dyadicLabel, halfCell]

private theorem floor_scaled' (x : ℝ) {q : ℤ} (hq : 0 < q) : ⌊x * q⌋ / q = ⌊x⌋ := by
  apply le_antisymm
  · apply Int.le_of_lt_add_one
    rw [Int.ediv_lt_iff_lt_mul hq, Int.floor_lt]
    push_cast
    exact mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) (by exact_mod_cast hq)
  · rw [Int.le_ediv_iff_mul_le hq, Int.le_floor, Int.cast_mul]
    exact mul_le_mul_of_nonneg_right (Int.floor_le _) (by exact_mod_cast hq.le)

/-- A dyadic interval of depth `l+1` is a half interval followed by a rescaled
interval of depth `l`. -/
theorem dyadicCell_succ (l : ℕ) (y : ℝ) :
    dyadicCell (l + 1) y = halfCell ⌊2 * y⌋ ∩
      (fun z : ℝ => 2 * z - (⌊2 * y⌋ : ℤ)) ⁻¹' dyadicCell l (2 * y - ⌊2 * y⌋) := by
  have key (z : ℝ) : ⌊(2:ℝ) ^ l * (2 * z - ⌊2 * y⌋)⌋ = ⌊(2:ℝ) ^ (l + 1) * z⌋ - 2 ^ l * ⌊2 * y⌋ := by
    have e : (2:ℝ) ^ l * (2 * z - ⌊2 * y⌋) = (2:ℝ) ^ (l + 1) * z - ((2 ^ l * ⌊2 * y⌋ : ℤ) : ℝ) := by
      push_cast; ring
    rw [e, Int.floor_sub_intCast]
  have par (z : ℝ) : ⌊(2:ℝ) ^ (l + 1) * z⌋ / 2 ^ l = ⌊2 * z⌋ := by
    have := floor_scaled' (2 * z) (q := 2 ^ l) (by positivity)
    rw [← this]; congr 2; push_cast; ring
  ext z
  simp only [dyadicCell, dyadicLabel, halfCell, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_setOf_eq,
    key]
  constructor
  · intro h
    refine ⟨?_, by rw [h]⟩
    rw [← par z, h, par y]
  · rintro ⟨_, h⟩
    linarith

/-- Realized information of the slice at depth `l`. -/
def sliceInfo (l : ℕ) (p : PlanarPair) : ℝ :=
  -Real.log (sliceKernel (sliceState p) (dyadicCell l (cubeY p.2))).toReal

theorem measurable_slice_cell (l : ℕ) :
    Measurable (fun z : (PlanarLaw × ℝ) × ℝ => sliceKernel z.1 (dyadicCell l z.2)) := by
  have h : Measurable (fun w : (PlanarLaw × ℝ) × ℤ => sliceKernel w.1 (dyadicLabel l ⁻¹' {w.2})) :=
    measurable_from_prod_countable fun n => sliceKernel.measurable_coe (measurable_dyadicLabel l (measurableSet_singleton n))
  exact h.comp (measurable_fst.prodMk ((measurable_dyadicLabel l).comp measurable_snd))

theorem measurable_sliceInfo (l : ℕ) : Measurable (sliceInfo l) := by
  have h : Measurable (fun p : PlanarPair => sliceKernel (sliceState p) (dyadicCell l (cubeY p.2))) :=
    (measurable_slice_cell l).comp (measurable_sliceState.prodMk (measurable_cubeY.comp measurable_snd))
  exact (Real.measurable_log.comp h.ennreal_toReal).neg

theorem sliceInfo_nonneg (l : ℕ) (p : PlanarPair) : 0 ≤ sliceInfo l p :=
  neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using prob_le_one (μ := sliceKernel (sliceState p)))))

/-- The joint law of the slice data and the height of the point. -/
theorem slice_joint {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    P.map (fun p => (sliceState p, cubeY p.2)) = P.map sliceState ⊗ₘ sliceKernel := by
  have mf : Measurable (fun p : PlanarPair => (sliceState p, cubeY p.2)) :=
    measurable_sliceState.prodMk (measurable_cubeY.comp measurable_snd)
  ext S hS
  rw [Measure.map_apply mf hS, Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_sliceState]
  conv_lhs => rw [ad.disintegrate]
  rw [Measure.compProd_apply (mf hS)]
  conv_rhs => rw [ad.disintegrate]
  rw [Measure.lintegral_compProd (show Measurable (fun a : PlanarPair =>
    sliceKernel (sliceState a) (Prod.mk (sliceState a) ⁻¹' S)) from
    (Kernel.measurable_kernel_prodMk_left hS).comp measurable_sliceState)]
  apply lintegral_congr; intro η
  change η.val _ = ∫⁻ v, sliceKernel (η, cubeX v) (Prod.mk (η, cubeX v) ⁻¹' S) ∂η.val
  let f (x : ℝ) := sliceKernel (η, x) (Prod.mk (η, x) ⁻¹' S)
  have mfx : Measurable f := (Kernel.measurable_kernel_prodMk_left hS).comp measurable_prodMk_left
  have mS : MeasurableSet {z : ℝ × ℝ | ((η, z.1), z.2) ∈ S} :=
    (measurable_prodMk_left.prodMap measurable_id) hS
  have R : ∫⁻ v, sliceKernel (η, cubeX v) (Prod.mk (η, cubeX v) ⁻¹' S) ∂η.val = ∫⁻ x, f x ∂horizKernel η := by
    rw [horizKernel_apply, lintegral_map mfx measurable_cubeX]
  have L : η.val (Prod.mk η ⁻¹' ((fun p : PlanarPair => (sliceState p, cubeY p.2)) ⁻¹' S)) =
      ∫⁻ x, f x ∂horizKernel η := by
    have pre : Prod.mk η ⁻¹' ((fun p : PlanarPair => (sliceState p, cubeY p.2)) ⁻¹' S) =
        cubePair ⁻¹' {z : ℝ × ℝ | ((η, z.1), z.2) ∈ S} := rfl
    rw [pre, ← Measure.map_apply measurable_cubePair mS, planar_disintegration, Measure.compProd_apply mS]
    rfl
  rw [L, R]

/-- Positive slice mass of every realized dyadic interval. -/
theorem ae_slice_cell_pos {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    ∀ᵐ p ∂P, ∀ l, 0 < sliceKernel (sliceState p) (dyadicCell l (cubeY p.2)) := by
  have mf : Measurable (fun p : PlanarPair => (sliceState p, cubeY p.2)) :=
    measurable_sliceState.prodMk (measurable_cubeY.comp measurable_snd)
  have mset : MeasurableSet {z : (PlanarLaw × ℝ) × ℝ | ∀ l, 0 < sliceKernel z.1 (dyadicCell l z.2)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const (measurable_slice_cell l)
  have each (q : PlanarLaw × ℝ) : ∀ᵐ y ∂sliceKernel q, ∀ l, 0 < sliceKernel q (dyadicCell l y) := by
    rw [ae_all_iff]; intro l
    have null : sliceKernel q (⋃ n ∈ {n : ℤ | sliceKernel q (dyadicLabel l ⁻¹' {n}) = 0},
        dyadicLabel l ⁻¹' {n}) = 0 :=
      (measure_biUnion_null_iff (to_countable _)).2 fun n hn => hn
    filter_upwards [measure_zero_iff_ae_nmem.1 null] with y hy
    apply pos_iff_ne_zero.2; intro h0
    exact hy (mem_biUnion (x := dyadicLabel l y) h0 rfl)
  have H := Measure.ae_compProd_of_ae_ae (μ := P.map sliceState) mset (Eventually.of_forall each)
  rw [← slice_joint ad, ae_map_iff mf.aemeasurable mset] at H
  exact H

/-- The realized slice information is an additive cocycle for magnification. -/
theorem ae_sliceInfo_succ {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) (l : ℕ) :
    ∀ᵐ p ∂P, sliceInfo (l + 1) p = sliceInfo 1 p + sliceInfo l (dyadicMagnify p) := by
  filter_upwards [ae_magnified_slice ad, ae_slice_cell_pos ad] with p hs hpos
  set γ := sliceKernel (sliceState p)
  set y := cubeY p.2
  have hj : childIndex p.2 1 = ⌊2 * y⌋ := rfl
  have hy : cubeY (dyadicMagnify p).2 = 2 * y - ⌊2 * y⌋ := by
    simp only [dyadicMagnify, cubeY, childPoint, y]; rw [Int.fract]
  have mass : sliceKernel (sliceState (dyadicMagnify p)) (dyadicCell l (cubeY (dyadicMagnify p).2)) =
      (γ (dyadicCell 1 y))⁻¹ * γ (dyadicCell (l + 1) y) := by
    rw [hs, hy, hj, halfSlice_apply _ _ (measurableSet_dyadicCell _ _), dyadicCell_succ l y, dyadicCell_one]
  have p1 := hpos 1
  have pl := hpos (l + 1)
  have t1 : (γ (dyadicCell 1 y)).toReal ≠ 0 := (ENNReal.toReal_pos p1.ne' (measure_ne_top _ _)).ne'
  have tl : (γ (dyadicCell (l + 1) y)).toReal ≠ 0 := (ENNReal.toReal_pos pl.ne' (measure_ne_top _ _)).ne'
  simp only [sliceInfo]
  rw [mass, ENNReal.toReal_mul, ENNReal.toReal_inv, Real.log_mul (inv_ne_zero t1) tl, Real.log_inv]
  ring


private theorem mass_log_le_one (a : ℝ≥0∞) (ha : a ≤ 1) : a * ENNReal.ofReal (-Real.log a.toReal) ≤ 1 := by
  have ht : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  set r := a.toReal
  have ea : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal ht).symm
  rw [ea, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_one.2
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  by_cases h : r = 0
  · simp [h]
  · have := mul_le_mul_of_nonneg_left (neg_le_neg (Real.neg_inv_le_log hr)) hr
    simpa [mul_inv_cancel₀ h] using this

/-- The realized depth-`l` information of a probability on the unit interval
has expectation at most the number of dyadic intervals meeting it. -/
theorem lintegral_cell_info_le (γ : Measure ℝ) [IsProbabilityMeasure γ] (hγ : γ (Icc 0 1)ᶜ = 0) (l : ℕ) :
    ∫⁻ y, ENNReal.ofReal (-Real.log (γ (dyadicCell l y)).toReal) ∂γ ≤ 2 ^ l + 1 := by
  let C (n : ℤ) := dyadicLabel l ⁻¹' {n}
  have mC (n : ℤ) : MeasurableSet (C n) := measurable_dyadicLabel l (measurableSet_singleton n)
  have cover : (⋃ n, C n) = univ := by ext y; simp [C]
  have disj : Pairwise (fun a b => Disjoint (C a) (C b)) := fun a b hab => Disjoint.preimage _ (disjoint_singleton.2 hab)
  have split : ∫⁻ y, ENNReal.ofReal (-Real.log (γ (dyadicCell l y)).toReal) ∂γ =
      ∑' n, γ (C n) * ENNReal.ofReal (-Real.log (γ (C n)).toReal) := by
    rw [← setLIntegral_univ, ← cover, lintegral_iUnion mC disj]
    congr 1; funext n
    rw [setLIntegral_congr_fun (mC n) (Eventually.of_forall fun y (hy : y ∈ C n) => by
      rw [show dyadicCell l y = C n from by simp only [dyadicCell, C]; rw [show dyadicLabel l y = n from hy]]),
      setLIntegral_const, mul_comm]
  have out (n : ℤ) (hn : n ∉ Finset.Icc (0:ℤ) (2 ^ l)) : γ (C n) = 0 := by
    apply measure_mono_null _ hγ
    intro y hy hy01
    have e : ⌊(2:ℝ) ^ l * y⌋ = n := hy
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    have p0 : (0:ℝ) ≤ 2 ^ l * y := mul_nonneg (by positivity) hy01.1
    have p1 : (2:ℝ) ^ l * y ≤ 2 ^ l := by nlinarith [hy01.2, show (0:ℝ) < 2 ^ l by positivity]
    rcases hn with h | h
    · have := Int.floor_nonneg.2 p0; omega
    · have : ⌊(2:ℝ) ^ l * y⌋ ≤ 2 ^ l := Int.floor_le_iff.2 (by push_cast; linarith)
      omega
  rw [split, tsum_eq_sum (s := Finset.Icc (0:ℤ) (2 ^ l)) (fun n hn => by rw [out n hn, zero_mul])]
  calc ∑ n ∈ Finset.Icc (0:ℤ) (2 ^ l), γ (C n) * ENNReal.ofReal (-Real.log (γ (C n)).toReal)
      ≤ ∑ n ∈ Finset.Icc (0:ℤ) (2 ^ l), (1 : ℝ≥0∞) := Finset.sum_le_sum fun n _ => mass_log_le_one _ prob_le_one
    _ = 2 ^ l + 1 := by
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      norm_num
      rw [show (2 ^ l + 1 : ℤ) = ((2 ^ l + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      push_cast; ring

/-- Slices of an adapted law live on the unit interval. -/
theorem ae_slice_unit {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    ∀ᵐ q ∂P.map sliceState, sliceKernel q (Icc 0 1)ᶜ = 0 := by
  have mf : Measurable (fun p : PlanarPair => (sliceState p, cubeY p.2)) :=
    measurable_sliceState.prodMk (measurable_cubeY.comp measurable_snd)
  have mS : MeasurableSet {z : (PlanarLaw × ℝ) × ℝ | z.2 ∈ (Icc (0:ℝ) 1)ᶜ} :=
    measurable_snd measurableSet_Icc.compl
  have zero : (P.map sliceState ⊗ₘ sliceKernel) {z | z.2 ∈ (Icc (0:ℝ) 1)ᶜ} = 0 := by
    rw [← slice_joint ad, Measure.map_apply mf mS]
    convert measure_empty (μ := P)
    ext p
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_not]
    exact (p.2 1).2
  rw [Measure.compProd_apply mS] at zero
  exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left mS)).1 zero

theorem integrable_sliceInfo {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) (l : ℕ) :
    Integrable (sliceInfo l) P := by
  refine ⟨(measurable_sliceInfo l).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (sliceInfo_nonneg l))]
  let F (z : (PlanarLaw × ℝ) × ℝ) := ENNReal.ofReal (-Real.log (sliceKernel z.1 (dyadicCell l z.2)).toReal)
  have mF : Measurable F := ENNReal.measurable_ofReal.comp
    ((Real.measurable_log.comp (measurable_slice_cell l).ennreal_toReal).neg)
  have mf : Measurable (fun p : PlanarPair => (sliceState p, cubeY p.2)) :=
    measurable_sliceState.prodMk (measurable_cubeY.comp measurable_snd)
  have eq : ∫⁻ p, ENNReal.ofReal (sliceInfo l p) ∂P = ∫⁻ z, F z ∂(P.map sliceState ⊗ₘ sliceKernel) := by
    rw [← slice_joint ad, lintegral_map mF mf]; rfl
  rw [eq, Measure.lintegral_compProd mF]
  calc ∫⁻ q, ∫⁻ y, F (q, y) ∂sliceKernel q ∂P.map sliceState ≤ ∫⁻ _, (2 ^ l + 1 : ℝ≥0∞) ∂P.map sliceState := by
        apply lintegral_mono_ae
        filter_upwards [ae_slice_unit ad] with q hq
        exact lintegral_cell_info_le _ hq l
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

/-- Mean realized slice information is linear in the depth. -/
theorem cp_mean_sliceInfo {P : Measure PlanarPair} (cp : DyadicCP P) (l : ℕ) :
    ∫ p, sliceInfo (l + 1) p ∂P = (l + 1) * ∫ p, sliceInfo 1 p ∂P := by
  letI := cp.1
  induction l with
  | zero => simp
  | succ l ih =>
    have pres := cp.2.2
    have ig : Integrable (fun p => sliceInfo (l + 1) (dyadicMagnify p)) P :=
      (pres.integrable_comp (measurable_sliceInfo (l + 1)).aestronglyMeasurable).2 (integrable_sliceInfo cp.2.1 (l + 1))
    rw [integral_congr_ae (ae_sliceInfo_succ cp.2.1 (l + 1)), integral_add (integrable_sliceInfo cp.2.1 1) ig]
    have inv : ∫ p, sliceInfo (l + 1) (dyadicMagnify p) ∂P = ∫ p, sliceInfo (l + 1) p ∂P := by
      rw [← integral_map pres.measurable.aemeasurable (measurable_sliceInfo (l + 1)).aestronglyMeasurable, pres.map_eq]
    rw [inv, ih]; push_cast; ring

end Takagi
