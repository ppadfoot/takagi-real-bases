import Takagi.HSlices
import Takagi.CPSliceDimension

/-! # Exact dimensions of horizontal marginals and slices in higher dimension

For an ergodic dyadic CP-distribution on the cube of dimension `a+1`, the
horizontal marginal in `ℝ^a` and the vertical slices of almost every
displayed measure are exact dimensional. Both rates come from the stationary
similarity formula, applied to the horizontal point with the displayed
measure as state, and to the height with the displayed measure and the
horizontal point as state. The two rates add up to the CP dimension. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem childIndex_mem_d {d : ℕ} (v : ObservationCube d) :
    ∃ k : Fin d → Fin 3, (fun i => tripleLabel (k i)) = childIndex v := by
  choose k hk using fun i : Fin d => floor_two_mem (v i).2.1 (v i).2.2
  exact ⟨k, funext fun i => hk i⟩

theorem cellInformation_one_eq_d {d : ℕ} (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d) :
    cellInformation (dyadicWord 1) p = -Real.log (p.1.val (childIndex ⁻¹' {childIndex p.2})).toReal := by
  have e : cubeAddress (d := d) 1 = childIndex := by funext v i; simp [cubeAddress, childIndex]
  rw [cellInformation, dyadicWord_cell_eq_grid 0 p.2, e]

/-- Entropy dimension of a CP law in any dimension. -/
def dCpEntropyDimension {d : ℕ} (P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)) : ℝ :=
  (∫ η, dyadicEntropy 1 η ∂P.fst) / Real.log 2

variable {a : ℕ}

/-- Counting measure on the labels of the dyadic children (with boundary labels). -/
def hChildCount (a : ℕ) : Measure (Fin (a+1) → ℤ) :=
  ∑ k : Fin (a+1) → Fin 3, Measure.dirac (fun i => tripleLabel (k i))

instance : IsFiniteMeasure (hChildCount a) :=
  ⟨by simp [hChildCount, Measure.coe_finset_sum]⟩

theorem lintegral_hChildCount (f : (Fin (a+1) → ℤ) → ℝ≥0∞) :
    ∫⁻ j, f j ∂hChildCount a = ∑ k : Fin (a+1) → Fin 3, f (fun i => tripleLabel (k i)) := by
  rw [hChildCount, lintegral_finset_sum_measure]
  simp

/-- A law restricted to the child with a prescribed label. -/
def hChildRestrictKernel : Kernel (HLaw a × (Fin (a+1) → ℤ)) (ObservationCube (a+1)) where
  toFun q := q.1.val.restrict (childIndex ⁻¹' {q.2})
  measurable' := by
    apply Measure.measurable_of_measurable_coe; intro S hS
    simp only [Measure.restrict_apply hS]
    exact measurable_from_prod_countable fun j =>
      resampleLaw.measurable_coe (hS.inter (measurable_childIndex' (measurableSet_singleton j)))

instance : IsFiniteKernel (hChildRestrictKernel (a := a)) :=
  ⟨⟨1, ENNReal.one_lt_top, fun q => by
    change q.1.val.restrict _ univ ≤ 1
    rw [Measure.restrict_apply_univ]; exact prob_le_one⟩⟩

/-- Horizontal branch kernel: the horizontal law on a labelled child. -/
def hHorizBranch : Kernel (HLaw a × (Fin (a+1) → ℤ)) (HSpace a) := hChildRestrictKernel.map cubeH

instance : IsFiniteKernel (hHorizBranch (a := a)) := by unfold hHorizBranch; infer_instance

theorem hHorizBranch_apply (q : HLaw a × (Fin (a+1) → ℤ)) :
    hHorizBranch q = (q.1.val.restrict (childIndex ⁻¹' {q.2})).map cubeH := by
  rw [hHorizBranch, Kernel.map_apply _ measurable_cubeH]; rfl

/-- Horizontal parent kernel, ignoring the label. -/
def hHorizParent : Kernel (HLaw a × (Fin (a+1) → ℤ)) (HSpace a) := hHorizKernel.comap Prod.fst measurable_fst

instance : IsMarkovKernel (hHorizParent (a := a)) := by unfold hHorizParent; infer_instance

theorem hHorizBranch_le (q : HLaw a × (Fin (a+1) → ℤ)) : hHorizBranch q ≤ hHorizParent q := by
  rw [hHorizBranch_apply, hHorizParent, Kernel.comap_apply, hHorizKernel_apply]
  exact Measure.map_mono Measure.restrict_le_self measurable_cubeH

/-- Partition of an observation event according to the realized child. -/
theorem h_sum_child_events (η : HLaw a) (A : ObservationCube (a+1) → (Fin (a+1) → ℤ) → Prop)
    (hA : ∀ j, MeasurableSet {v | A v j}) :
    ∑ k : Fin (a+1) → Fin 3, η.val (childIndex ⁻¹' {fun i => tripleLabel (k i)} ∩
        {v | A v (fun i => tripleLabel (k i))}) =
      η.val {v | A v (childIndex v)} := by
  let ι (k : Fin (a+1) → Fin 3) : Fin (a+1) → ℤ := fun i => tripleLabel (k i)
  have inj : Function.Injective ι := fun k₁ k₂ h => funext fun i => tripleLabel_injective (congrFun h i)
  have meas (k : Fin (a+1) → Fin 3) : MeasurableSet (childIndex ⁻¹' {ι k} ∩ {v | A v (ι k)}) :=
    (measurable_childIndex' (measurableSet_singleton _)).inter (hA _)
  have disj : Pairwise (fun k₁ k₂ : Fin (a+1) → Fin 3 =>
      Disjoint (childIndex ⁻¹' {ι k₁} ∩ {v | A v (ι k₁)}) (childIndex ⁻¹' {ι k₂} ∩ {v | A v (ι k₂)})) :=
    fun k₁ k₂ hab => (Disjoint.preimage _ (disjoint_singleton.2 (inj.ne hab))).mono inter_subset_left inter_subset_left
  rw [← tsum_fintype, ← measure_iUnion disj meas]
  congr 1; ext v
  simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_setOf_eq]
  constructor
  · rintro ⟨k, hk, h⟩; rw [hk]; exact h
  · intro h
    obtain ⟨k, hk⟩ := childIndex_mem_d v
    refine ⟨k, hk.symm, ?_⟩
    change A v (fun i => tripleLabel (k i)); rw [hk]; exact h

/-- Joint law of the labelled state and the horizontal point. -/
theorem h_horiz_joint {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    P.map (fun p => ((p.1, childIndex p.2), cubeH p.2)) = (P.fst.prod (hChildCount a)) ⊗ₘ hHorizBranch := by
  have mf : Measurable (fun p : HPair a => ((p.1, childIndex p.2), cubeH p.2)) :=
    (measurable_fst.prodMk (measurable_childIndex'.comp measurable_snd)).prodMk (measurable_cubeH.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply mf hA, Measure.compProd_apply hA,
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hA).aemeasurable]
  conv_lhs => rw [ad.disintegrate]
  rw [Measure.compProd_apply (mf hA)]
  apply lintegral_congr; intro η
  rw [lintegral_hChildCount]
  simp only [hHorizBranch_apply]
  have each (k : Fin (a+1) → Fin 3) :
      ((η.val.restrict (childIndex ⁻¹' {fun i => tripleLabel (k i)})).map cubeH)
        (Prod.mk (η, fun i => tripleLabel (k i)) ⁻¹' A) =
      η.val (childIndex ⁻¹' {fun i => tripleLabel (k i)} ∩
        {v | ((η, fun i => tripleLabel (k i)), cubeH v) ∈ A}) := by
    rw [Measure.map_apply measurable_cubeH (measurable_prodMk_left hA),
      Measure.restrict_apply (measurable_cubeH (measurable_prodMk_left hA)), inter_comm]
    rfl
  simp only [each]
  rw [h_sum_child_events η (fun v j => ((η, j), cubeH v) ∈ A)
    (fun j => (measurable_prodMk_left.comp measurable_cubeH) hA)]
  rfl

/-- The horizontal process is a stationary similarity process with ratio one half. -/
theorem h_horiz_similarity {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    SimilarityBranch (μ := P) dyadicMagnify (fun p => (p.1, childIndex p.2)) (fun p => cubeH p.2)
      hHorizBranch hHorizParent (1/2) := by
  filter_upwards [observed_cell_ne_zero _ measurable_childIndex' ad] with p hp
  set η := p.1
  set v := p.2
  set j := childIndex v
  have mD : MeasurableSet (childIndex ⁻¹' {j}) := measurable_childIndex' (measurableSet_singleton j)
  refine ⟨hAffineInv (hLabels j), dist_hAffineInv (hLabels j), hAffineInv_childPoint v, ?_⟩
  have e : (dyadicMagnify p).1.val = (η.val (childIndex ⁻¹' {j}))⁻¹ •
      (η.val.restrict (childIndex ⁻¹' {j})).map childPoint := by
    simp only [dyadicMagnify]; rw [dif_neg hp]
  change hHorizBranch (η, j) = hHorizBranch (η, j) univ • (hHorizKernel (dyadicMagnify p).1).map _
  rw [hHorizKernel_apply, e, hHorizBranch_apply, Measure.map_apply measurable_cubeH MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.map_smul, Measure.map_smul,
    Measure.map_map measurable_cubeH measurable_childPoint',
    Measure.map_map (measurable_hAffineInv (hLabels j)) (measurable_cubeH.comp measurable_childPoint'),
    smul_smul, ENNReal.mul_inv_cancel hp (measure_ne_top _ _), one_smul]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem mD] with w hw
  have hw' : childIndex w = j := hw
  simp only [Function.comp_apply]
  rw [← hw', hAffineInv_childPoint]

theorem h_adapted_horiz_joint {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    P.map (fun p => (p.1, cubeH p.2)) = P.fst ⊗ₘ hHorizKernel := by
  have mf : Measurable (fun p : HPair a => (p.1, cubeH p.2)) := measurable_fst.prodMk (measurable_cubeH.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply mf hA, Measure.compProd_apply hA]
  conv_lhs => rw [ad.disintegrate]
  rw [Measure.compProd_apply (mf hA)]
  apply lintegral_congr; intro η
  rw [hHorizKernel_apply, Measure.map_apply measurable_cubeH (measurable_prodMk_left hA)]
  rfl

/-- The labelled horizontal law is the horizontal marginal with density the
slice mass of the vertical half. -/
theorem hHorizBranch_eq_withDensity (q : HLaw a × (Fin (a+1) → ℤ)) :
    hHorizBranch q = (hHorizKernel q.1).withDensity
      ((hHalfCell (hLabels q.2)).indicator fun x => hSliceKernel (q.1, x) (halfCell (q.2 (Fin.last a)))) := by
  ext T hT
  have mH0 := measurableSet_hHalfCell (hLabels q.2)
  have mH1 := measurableSet_halfCell (q.2 (Fin.last a))
  rw [hHorizBranch_apply, Measure.map_apply measurable_cubeH hT, Measure.restrict_apply (measurable_cubeH hT),
    withDensity_apply _ hT, ← lintegral_indicator hT, childIndex_preimage_h]
  have eq : cubeH ⁻¹' T ∩ cubeHV ⁻¹' (hHalfCell (hLabels q.2) ×ˢ halfCell (q.2 (Fin.last a))) =
      cubeHV ⁻¹' ((T ∩ hHalfCell (hLabels q.2)) ×ˢ halfCell (q.2 (Fin.last a))) := by
    ext v; simp only [mem_inter_iff, mem_preimage, mem_prod, cubeHV]; tauto
  rw [eq, ← Measure.map_apply measurable_cubeHV ((hT.inter mH0).prod mH1), h_disintegration,
    Measure.compProd_apply_prod (hT.inter mH0) mH1, ← lintegral_indicator (hT.inter mH0)]
  apply lintegral_congr; intro x
  by_cases hx : x ∈ T <;> by_cases h0 : x ∈ hHalfCell (hLabels q.2) <;>
    simp [hx, h0, indicator, Kernel.sectR_apply]

theorem hHorizBranch_posterior (q : HLaw a × (Fin (a+1) → ℤ)) :
    ∀ᵐ x ∂hHorizBranch q, -Real.log ((hHorizBranch q).rnDeriv (hHorizParent q) x).toReal =
      -Real.log (hSliceKernel (q.1, x) (halfCell (q.2 (Fin.last a)))).toReal := by
  have mf : Measurable ((hHalfCell (hLabels q.2)).indicator fun x =>
      hSliceKernel (q.1, x) (halfCell (q.2 (Fin.last a)))) :=
    ((hSliceKernel.measurable_coe (measurableSet_halfCell _)).comp measurable_prodMk_left).indicator
      (measurableSet_hHalfCell _)
  have hp : hHorizParent q = hHorizKernel q.1 := rfl
  have rn := Measure.rnDeriv_withDensity (hHorizKernel q.1) mf
  rw [← hHorizBranch_eq_withDensity] at rn
  have ac : hHorizBranch q ≪ hHorizKernel q.1 := by
    rw [hHorizBranch_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  have supp : ∀ᵐ x ∂hHorizBranch q, x ∈ hHalfCell (hLabels q.2) := by
    rw [hHorizBranch_eq_withDensity, ae_withDensity_iff mf]
    exact Eventually.of_forall fun x hx => by
      by_contra h; exact hx (indicator_of_not_mem h _)
  filter_upwards [ac.ae_le rn, supp] with x h1 h2
  rw [hp, h1, indicator_of_mem h2]

/-- Slice restricted to a labelled vertical half. -/
def hSliceBranch : Kernel ((HLaw a × HSpace a) × ℤ) ℝ where
  toFun z := (hSliceKernel z.1).restrict (halfCell z.2)
  measurable' := by
    apply Measure.measurable_of_measurable_coe; intro S hS
    simp only [Measure.restrict_apply hS]
    exact measurable_from_prod_countable fun j => hSliceKernel.measurable_coe (hS.inter (measurableSet_halfCell j))

instance : IsFiniteKernel (hSliceBranch (a := a)) :=
  ⟨⟨1, ENNReal.one_lt_top, fun z => by
    change (hSliceKernel z.1).restrict _ univ ≤ 1
    rw [Measure.restrict_apply_univ]; exact prob_le_one⟩⟩

theorem hSliceBranch_apply (z : (HLaw a × HSpace a) × ℤ) :
    hSliceBranch z = (hSliceKernel z.1).restrict (halfCell z.2) := rfl

/-- Slice parent kernel, ignoring the label. -/
def hSliceParent : Kernel ((HLaw a × HSpace a) × ℤ) ℝ := hSliceKernel.comap Prod.fst measurable_fst

instance : IsMarkovKernel (hSliceParent (a := a)) := by unfold hSliceParent; infer_instance

theorem hSliceBranch_le (z : (HLaw a × HSpace a) × ℤ) : hSliceBranch z ≤ hSliceParent z :=
  Measure.restrict_le_self

/-- Joint law of the labelled slice state and the height. -/
theorem h_slice_label_joint {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    P.map (fun p => ((hSliceState p, childIndex p.2 (Fin.last a)), cubeV p.2)) =
      ((P.map hSliceState).prod labelCount) ⊗ₘ hSliceBranch := by
  have mf : Measurable (fun p : HPair a => ((hSliceState p, childIndex p.2 (Fin.last a)), cubeV p.2)) :=
    (measurable_hSliceState.prodMk ((measurable_childLabel_h _).comp measurable_snd)).prodMk
      (measurable_cubeV.comp measurable_snd)
  have mg : Measurable (fun p : HPair a => (hSliceState p, cubeV p.2)) :=
    measurable_hSliceState.prodMk (measurable_cubeV.comp measurable_snd)
  have mlab : Measurable (fun z : (HLaw a × HSpace a) × ℝ => ((z.1, ⌊2 * z.2⌋), z.2)) :=
    (measurable_fst.prodMk (Int.measurable_floor.comp (measurable_const.mul measurable_snd))).prodMk measurable_snd
  ext A hA
  have comp : (fun p : HPair a => ((hSliceState p, childIndex p.2 (Fin.last a)), cubeV p.2)) =
      (fun z : (HLaw a × HSpace a) × ℝ => ((z.1, ⌊2 * z.2⌋), z.2)) ∘ (fun p => (hSliceState p, cubeV p.2)) := rfl
  rw [comp, ← Measure.map_map mlab mg, h_slice_joint ad, Measure.map_apply mlab hA,
    Measure.compProd_apply (mlab hA), Measure.compProd_apply hA,
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hA).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [h_ae_slice_unit ad] with q hq
  rw [lintegral_labelCount]
  have inj := tripleLabel_injective
  have meas (k : Fin 3) : MeasurableSet (halfCell (tripleLabel k) ∩ Prod.mk (q, tripleLabel k) ⁻¹' A) :=
    (measurableSet_halfCell _).inter (measurable_prodMk_left hA)
  have disj : Pairwise (fun a b : Fin 3 =>
      Disjoint (halfCell (tripleLabel a) ∩ Prod.mk (q, tripleLabel a) ⁻¹' A)
        (halfCell (tripleLabel b) ∩ Prod.mk (q, tripleLabel b) ⁻¹' A)) :=
    fun a b hab => (Disjoint.preimage _ (disjoint_singleton.2 (inj.ne hab))).mono inter_subset_left inter_subset_left
  have each (k : Fin 3) : hSliceBranch (q, tripleLabel k) (Prod.mk (q, tripleLabel k) ⁻¹' A) =
      hSliceKernel q (halfCell (tripleLabel k) ∩ Prod.mk (q, tripleLabel k) ⁻¹' A) := by
    rw [hSliceBranch_apply, Measure.restrict_apply (measurable_prodMk_left hA), inter_comm]
  simp only [each]
  rw [← tsum_fintype, ← measure_iUnion disj meas]
  have sub : (Icc (0:ℝ) 1 : Set ℝ) ∩
      (Prod.mk q ⁻¹' ((fun z : (HLaw a × HSpace a) × ℝ => ((z.1, ⌊2 * z.2⌋), z.2)) ⁻¹' A)) =
      (Icc (0:ℝ) 1) ∩ ⋃ k, halfCell (tripleLabel k) ∩ Prod.mk (q, tripleLabel k) ⁻¹' A := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, halfCell, mem_setOf_eq]
    constructor
    · rintro ⟨hy, h⟩
      obtain ⟨k, hk⟩ := floor_two_mem hy.1 hy.2
      exact ⟨hy, k, hk.symm, by rw [hk]; exact h⟩
    · rintro ⟨hy, k, hk, h⟩
      exact ⟨hy, by rw [hk]; exact h⟩
  rw [← measure_inter_conull hq, inter_comm, sub, inter_comm, measure_inter_conull hq]

/-- The height process with the slice state is a stationary similarity
process with ratio one half. -/
theorem h_slice_similarity {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    SimilarityBranch (μ := P) dyadicMagnify (fun p => (hSliceState p, childIndex p.2 (Fin.last a)))
      (fun p => cubeV p.2) hSliceBranch hSliceParent (1/2) := by
  filter_upwards [h_ae_magnified_slice ad, h_ae_slice_cell_pos ad] with p hs hpos
  set y := cubeV p.2
  set j := childIndex p.2 (Fin.last a)
  have hj : j = ⌊2 * y⌋ := rfl
  have pos : hSliceKernel (hSliceState p) (halfCell j) ≠ 0 := by
    rw [hj, ← dyadicCell_one]; exact (hpos 1).ne'
  have hy : cubeV (dyadicMagnify p).2 = 2 * y - j := by
    simp only [dyadicMagnify, cubeV, childPoint, y, j, childIndex]; rw [Int.fract]
  refine ⟨fun a => (a + j) / 2, halving_dist j, by rw [hy]; ring, ?_⟩
  change hSliceBranch (hSliceState p, j) = hSliceBranch (hSliceState p, j) univ •
    (hSliceKernel (hSliceState (dyadicMagnify p))).map _
  rw [hs, hSliceBranch_apply, halfSlice, Measure.map_smul, Measure.map_map (by fun_prop) (measurable_affine j),
    Measure.restrict_apply_univ, smul_smul, ENNReal.mul_inv_cancel pos (measure_ne_top _ _), one_smul]
  have id : ((fun a : ℝ => (a + j) / 2) ∘ fun y : ℝ => 2 * y - j) = id := by funext a; simp
  rw [id, Measure.map_id]

theorem hSliceBranch_posterior (z : (HLaw a × HSpace a) × ℤ) :
    ∀ᵐ y ∂hSliceBranch z, -Real.log ((hSliceBranch z).rnDeriv (hSliceParent z) y).toReal = 0 := by
  have hp : hSliceParent z = hSliceKernel z.1 := rfl
  have rn := Measure.rnDeriv_restrict_self (hSliceKernel z.1) (measurableSet_halfCell z.2)
  have ac : hSliceBranch z ≪ hSliceKernel z.1 := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  filter_upwards [ac.ae_le rn, ae_restrict_mem (measurableSet_halfCell z.2)] with y h1 h2
  rw [hp, hSliceBranch_apply, h1, indicator_of_mem h2]
  simp

theorem hSliceInfo_one_eq (p : HPair a) :
    hSliceInfo 1 p = -Real.log (hSliceKernel (hSliceState p) (halfCell (childIndex p.2 (Fin.last a)))).toReal := by
  rw [hSliceInfo, dyadicCell_one]; rfl

/-- Slice dimension of a CP-distribution: mean one-step slice information in bits. -/
def hCpSliceDimension (P : Measure (HPair a)) : ℝ := (∫ p, hSliceInfo 1 p ∂P) / Real.log 2

theorem dist_cube_le (x y : HSpace a) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) :
    dist x y ≤ a + 1 := by
  rw [EuclideanSpace.dist_eq]
  have each (i : Fin a) : dist (x i) (y i) ^ 2 ≤ 1 := by
    rw [Real.dist_eq, sq_abs]
    have h1 := hx i; have h2 := hy i
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have sum : ∑ i, dist (x i) (y i) ^ 2 ≤ a := by
    calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin a, (1:ℝ) := Finset.sum_le_sum fun i _ => each i
      _ = a := by simp
  calc Real.sqrt (∑ i, dist (x i) (y i) ^ 2) ≤ Real.sqrt a := Real.sqrt_le_sqrt sum
    _ ≤ a + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]

theorem cubeH_mem (v : ObservationCube (a+1)) (i : Fin a) : cubeH v i ∈ Icc (0:ℝ) 1 := (v i.castSucc).2

/-- Horizontal marginals and slices of an ergodic dyadic CP-distribution are
exact dimensional. The two dimensions add up to the CP dimension. -/
theorem h_ergodic_cp_slice_dimensions {P : Measure (HPair a)} (cp : DyadicCP P) (erg : Ergodic dyadicMagnify P) :
    (∀ᵐ η ∂P.fst, ∀ᵐ x ∂hHorizKernel η, Tendsto (fun r : ℝ => Real.log (hHorizKernel η (ball x r)).toReal /
      Real.log r) (𝓝[>] 0) (𝓝 (dCpEntropyDimension P - hCpSliceDimension P))) ∧
    (∀ᵐ q ∂P.map hSliceState, ∀ᵐ y ∂hSliceKernel q, Tendsto (fun r : ℝ =>
      Real.log (hSliceKernel q (ball y r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 (hCpSliceDimension P))) := by
  letI := cp.1
  have ad := cp.2.1
  have q0 : (0:ℝ) < 1/2 := by norm_num
  have q1 : (1/2 : ℝ) < 1 := by norm_num
  have lq : -Real.log (1/2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
  have unit_ball (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : Icc (0:ℝ) 1 ⊆ closedBall x 1 := by
    intro y hy; rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  constructor
  · -- horizontal marginal
    let R : ℝ := a + 1
    have hR : 0 < R := by positivity
    have small : Tendsto (fun n : ℕ => R * (1/2) ^ n) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).const_mul R,
        Eventually.of_forall fun n => ?_⟩
      change (0:ℝ) < R * (1/2) ^ n
      positivity
    let s (p : HPair a) := (p.1, childIndex p.2)
    let Z (p : HPair a) := cubeH p.2
    have ms : Measurable s := measurable_fst.prodMk (measurable_childIndex'.comp measurable_snd)
    have mz : Measurable Z := measurable_cubeH.comp measurable_snd
    have full : ∀ᵐ p ∂P, hHorizParent (s p) (closedBall (Z p) R) = 1 := by
      apply Eventually.of_forall; intro p
      change hHorizKernel p.1 _ = 1
      rw [hHorizKernel_apply, Measure.map_apply measurable_cubeH measurableSet_closedBall]
      convert measure_univ (μ := p.1.val)
      apply eq_univ_of_forall; intro v
      rw [mem_preimage, mem_closedBall]
      exact dist_cube_le _ _ (cubeH_mem v) (cubeH_mem p.2)
    obtain ⟨iW, ig, rate⟩ := stationary_similarity_mass_rate erg (P.fst.prod (hChildCount a)) hHorizBranch
      hHorizParent hHorizBranch_le s Z ms mz (h_horiz_joint ad) hR q0 q1 full (h_horiz_similarity ad)
    have W_eq (p : HPair a) : -Real.log (hHorizBranch (s p) univ).toReal = cellInformation (dyadicWord 1) p := by
      rw [cellInformation_one_eq_d, hHorizBranch_apply, Measure.map_apply measurable_cubeH MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]
    have IW : ∫ p, -Real.log (hHorizBranch (s p) univ).toReal ∂P = ∫ η, dyadicEntropy 1 η ∂P.fst := by
      simp_rw [W_eq]; exact (adapted_one_step_information ad).2.2
    have G_eq (p : HPair a) : -Real.log (hSliceKernel ((s p).1, Z p) (halfCell ((s p).2 (Fin.last a)))).toReal =
        hSliceInfo 1 p := by
      rw [hSliceInfo_one_eq]; rfl
    have mG : Measurable (fun z : (HLaw a × (Fin (a+1) → ℤ)) × HSpace a =>
        -Real.log (hSliceKernel (z.1.1, z.2) (halfCell (z.1.2 (Fin.last a)))).toReal) := by
      have h : Measurable (fun w : (HLaw a × HSpace a) × ℤ => hSliceKernel w.1 (halfCell w.2)) :=
        measurable_from_prod_countable fun j => hSliceKernel.measurable_coe (measurableSet_halfCell j)
      exact (Real.measurable_log.comp (h.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
        ((measurable_pi_apply _).comp measurable_fst.snd))).ennreal_toReal).neg
    have Ig := integral_limitingInfo (P.fst.prod (hChildCount a)) hHorizBranch hHorizParent hHorizBranch_le ms mz
      (h_horiz_joint ad) small ig _ mG (by simp_rw [G_eq]; exact integrable_hSliceInfo ad 1)
      (fun q => hHorizBranch_posterior q)
    simp_rw [G_eq] at Ig
    have rate' : ∀ᵐ p ∂P, Tendsto (fun n : ℕ =>
        -Real.log (hHorizKernel p.1 (closedBall (cubeH p.2) (R * (1/2) ^ n))).toReal / n)
        atTop (𝓝 ((∫ η, dyadicEntropy 1 η ∂P.fst) - ∫ p, hSliceInfo 1 p ∂P)) := by
      filter_upwards [rate] with p hp
      rw [← IW, ← Ig]; exact hp.2
    have H := conditional_dimension_of_sample_rate P P.fst hHorizKernel (fun p => p.1) (fun p => cubeH p.2)
      measurable_fst mz (h_adapted_horiz_joint ad) hR q0 q1 rate'
    filter_upwards [H] with η hη
    filter_upwards [hη] with x hx
    convert hx using 2
    rw [lq, dCpEntropyDimension, hCpSliceDimension, sub_div]
  · -- slices
    have small : Tendsto (fun n : ℕ => (1:ℝ) * (1/2) ^ n) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1, Eventually.of_forall fun n => ?_⟩
      change (0:ℝ) < 1 * (1/2) ^ n
      positivity
    let s (p : HPair a) := (hSliceState p, childIndex p.2 (Fin.last a))
    let Z (p : HPair a) := cubeV p.2
    have ms : Measurable s := measurable_hSliceState.prodMk ((measurable_childLabel_h _).comp measurable_snd)
    have mz : Measurable Z := measurable_cubeV.comp measurable_snd
    have full : ∀ᵐ p ∂P, hSliceParent (s p) (closedBall (Z p) 1) = 1 := by
      have h := ae_of_ae_map measurable_hSliceState.aemeasurable (h_ae_slice_unit ad)
      filter_upwards [h] with p hp
      change hSliceKernel (hSliceState p) _ = 1
      apply le_antisymm prob_le_one
      have one : hSliceKernel (hSliceState p) (Icc 0 1) = 1 := by
        exact (prob_compl_eq_zero_iff measurableSet_Icc).1 hp
      rw [← one]; exact measure_mono (unit_ball _ (p.2 (Fin.last a)).2)
    obtain ⟨iW, ig, rate⟩ := stationary_similarity_mass_rate erg ((P.map hSliceState).prod labelCount) hSliceBranch
      hSliceParent hSliceBranch_le s Z ms mz (h_slice_label_joint ad) one_pos q0 q1 full (h_slice_similarity ad)
    have W_eq (p : HPair a) : -Real.log (hSliceBranch (s p) univ).toReal = hSliceInfo 1 p := by
      rw [hSliceInfo_one_eq, hSliceBranch_apply, Measure.restrict_apply_univ]
    have Ig := integral_limitingInfo ((P.map hSliceState).prod labelCount) hSliceBranch hSliceParent hSliceBranch_le
      ms mz (h_slice_label_joint ad) small ig (fun _ => 0) measurable_const (integrable_const 0)
      hSliceBranch_posterior
    simp only [integral_zero] at Ig
    have rate' : ∀ᵐ p ∂P, Tendsto (fun n : ℕ =>
        -Real.log (hSliceKernel (hSliceState p) (closedBall (cubeV p.2) (1 * (1/2) ^ n))).toReal / n)
        atTop (𝓝 (∫ p, hSliceInfo 1 p ∂P)) := by
      filter_upwards [rate] with p hp
      have e := hp.2
      simp_rw [W_eq, Ig, sub_zero] at e
      exact e
    have H := conditional_dimension_of_sample_rate P (P.map hSliceState) hSliceKernel hSliceState (fun p => cubeV p.2)
      measurable_hSliceState mz (h_slice_joint ad) one_pos q0 q1 rate'
    filter_upwards [H] with q hq
    filter_upwards [hq] with y hy
    convert hy using 2
    rw [lq, hCpSliceDimension]

end Takagi
