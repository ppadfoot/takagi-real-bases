import Takagi.SliceInformation
import Takagi.SimilarityEntropy

/-! # Exact dimensions of horizontal marginals and slices

For an ergodic dyadic CP-distribution the horizontal marginal and the
vertical slices of almost every displayed measure are exact dimensional.
Both rates come from the stationary similarity formula, applied to the
abscissa with the displayed measure as state, and to the height with the
displayed measure and the abscissa as state. The two rates add up to the
CP dimension. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Integer labels `0,1,2`. -/
def tripleLabel (k : Fin 3) : ℤ := ((k : ℕ) : ℤ)

theorem tripleLabel_injective : Function.Injective tripleLabel := by
  intro a b h; apply Fin.ext; simpa [tripleLabel] using h

/-- Counting measure on the labels `0,1,2`. -/
def labelCount : Measure ℤ := ∑ k : Fin 3, Measure.dirac (tripleLabel k)

instance : IsFiniteMeasure labelCount :=
  ⟨by simp [labelCount, Measure.coe_finset_sum]⟩

theorem lintegral_labelCount (f : ℤ → ℝ≥0∞) :
    ∫⁻ j, f j ∂labelCount = ∑ k : Fin 3, f (tripleLabel k) := by
  rw [labelCount, lintegral_finset_sum_measure]
  simp

/-- Counting measure on the labels of the four (and boundary) dyadic children. -/
def childCount : Measure (Fin 2 → ℤ) := ∑ k : Fin 2 → Fin 3, Measure.dirac (fun i => tripleLabel (k i))

instance : IsFiniteMeasure childCount :=
  ⟨by simp [childCount, Measure.coe_finset_sum]⟩

theorem lintegral_childCount (f : (Fin 2 → ℤ) → ℝ≥0∞) :
    ∫⁻ j, f j ∂childCount = ∑ k : Fin 2 → Fin 3, f (fun i => tripleLabel (k i)) := by
  rw [childCount, lintegral_finset_sum_measure]
  simp

theorem floor_two_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ∃ k : Fin 3, tripleLabel k = ⌊2 * y⌋ := by
  have a : 0 ≤ ⌊2 * y⌋ := Int.floor_nonneg.2 (by linarith)
  have b : ⌊2 * y⌋ ≤ 2 := Int.floor_le_iff.2 (by push_cast; linarith)
  refine ⟨⟨(⌊2 * y⌋).toNat, by omega⟩, ?_⟩
  simp [tripleLabel, Int.toNat_of_nonneg a]

theorem childIndex_mem (v : ObservationCube 2) : ∃ k : Fin 2 → Fin 3, (fun i => tripleLabel (k i)) = childIndex v := by
  choose k hk using fun i : Fin 2 => floor_two_mem (v i).2.1 (v i).2.2
  exact ⟨k, funext fun i => hk i⟩


/-- A planar law restricted to the child with a prescribed label. -/
def childRestrictKernel : Kernel (PlanarLaw × (Fin 2 → ℤ)) (ObservationCube 2) where
  toFun q := q.1.val.restrict (childIndex ⁻¹' {q.2})
  measurable' := by
    apply Measure.measurable_of_measurable_coe; intro S hS
    simp only [Measure.restrict_apply hS]
    exact measurable_from_prod_countable fun j =>
      resampleLaw.measurable_coe (hS.inter (measurable_childIndex' (measurableSet_singleton j)))

instance : IsFiniteKernel childRestrictKernel :=
  ⟨⟨1, ENNReal.one_lt_top, fun q => by
    change q.1.val.restrict _ univ ≤ 1
    rw [Measure.restrict_apply_univ]; exact prob_le_one⟩⟩

/-- Horizontal branch kernel: the abscissa law on a labelled child. -/
def horizBranch : Kernel (PlanarLaw × (Fin 2 → ℤ)) ℝ := childRestrictKernel.map cubeX

instance : IsFiniteKernel horizBranch := by unfold horizBranch; infer_instance

theorem horizBranch_apply (q : PlanarLaw × (Fin 2 → ℤ)) :
    horizBranch q = (q.1.val.restrict (childIndex ⁻¹' {q.2})).map cubeX := by
  rw [horizBranch, Kernel.map_apply _ measurable_cubeX]; rfl

/-- Horizontal parent kernel, ignoring the label. -/
def horizParent : Kernel (PlanarLaw × (Fin 2 → ℤ)) ℝ := horizKernel.comap Prod.fst measurable_fst

instance : IsMarkovKernel horizParent := by unfold horizParent; infer_instance

theorem horizBranch_le (q : PlanarLaw × (Fin 2 → ℤ)) : horizBranch q ≤ horizParent q := by
  rw [horizBranch_apply, horizParent, Kernel.comap_apply, horizKernel_apply]
  exact Measure.map_mono Measure.restrict_le_self measurable_cubeX

/-- Partition of an observation event according to the realized child. -/
theorem sum_child_events (η : PlanarLaw) (A : ObservationCube 2 → (Fin 2 → ℤ) → Prop)
    (hA : ∀ j, MeasurableSet {v | A v j}) :
    ∑ k : Fin 2 → Fin 3, η.val (childIndex ⁻¹' {fun i => tripleLabel (k i)} ∩ {v | A v (fun i => tripleLabel (k i))}) =
      η.val {v | A v (childIndex v)} := by
  let ι (k : Fin 2 → Fin 3) : Fin 2 → ℤ := fun i => tripleLabel (k i)
  have inj : Function.Injective ι := fun a b h => funext fun i => tripleLabel_injective (congrFun h i)
  have meas (k : Fin 2 → Fin 3) : MeasurableSet (childIndex ⁻¹' {ι k} ∩ {v | A v (ι k)}) :=
    (measurable_childIndex' (measurableSet_singleton _)).inter (hA _)
  have disj : Pairwise (fun a b : Fin 2 → Fin 3 =>
      Disjoint (childIndex ⁻¹' {ι a} ∩ {v | A v (ι a)}) (childIndex ⁻¹' {ι b} ∩ {v | A v (ι b)})) :=
    fun a b hab => (Disjoint.preimage _ (disjoint_singleton.2 (inj.ne hab))).mono inter_subset_left inter_subset_left
  rw [← tsum_fintype, ← measure_iUnion disj meas]
  congr 1; ext v
  simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_setOf_eq]
  constructor
  · rintro ⟨k, hk, h⟩; rw [hk]; exact h
  · intro h
    obtain ⟨k, hk⟩ := childIndex_mem v
    refine ⟨k, hk.symm, ?_⟩
    change A v (fun i => tripleLabel (k i)); rw [hk]; exact h

/-- Joint law of the labelled state and the abscissa. -/
theorem horiz_joint {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    P.map (fun p => ((p.1, childIndex p.2), cubeX p.2)) = (P.fst.prod childCount) ⊗ₘ horizBranch := by
  have mf : Measurable (fun p : PlanarPair => ((p.1, childIndex p.2), cubeX p.2)) :=
    (measurable_fst.prodMk (measurable_childIndex'.comp measurable_snd)).prodMk (measurable_cubeX.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply mf hA, Measure.compProd_apply hA,
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hA).aemeasurable]
  conv_lhs => rw [ad.disintegrate]
  rw [Measure.compProd_apply (mf hA)]
  apply lintegral_congr; intro η
  rw [lintegral_childCount]
  simp only [horizBranch_apply]
  have each (k : Fin 2 → Fin 3) :
      ((η.val.restrict (childIndex ⁻¹' {fun i => tripleLabel (k i)})).map cubeX)
        (Prod.mk (η, fun i => tripleLabel (k i)) ⁻¹' A) =
      η.val (childIndex ⁻¹' {fun i => tripleLabel (k i)} ∩
        {v | ((η, fun i => tripleLabel (k i)), cubeX v) ∈ A}) := by
    rw [Measure.map_apply measurable_cubeX (measurable_prodMk_left hA),
      Measure.restrict_apply (measurable_cubeX (measurable_prodMk_left hA)), inter_comm]
    rfl
  simp only [each]
  rw [sum_child_events η (fun v j => ((η, j), cubeX v) ∈ A)
    (fun j => (measurable_prodMk_left.comp measurable_cubeX) hA)]
  rfl


theorem halving_dist (j : ℤ) (a b : ℝ) : dist ((a + j) / 2) ((b + j) / 2) = (1/2 : ℝ) * dist a b := by
  rw [Real.dist_eq, Real.dist_eq, show (a + j) / 2 - (b + j) / 2 = (1/2 : ℝ) * (a - b) by ring, abs_mul]
  norm_num

/-- The abscissa process is a stationary similarity process with ratio one half. -/
theorem horiz_similarity {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    SimilarityBranch (μ := P) dyadicMagnify (fun p => (p.1, childIndex p.2)) (fun p => cubeX p.2)
      horizBranch horizParent (1/2) := by
  filter_upwards [observed_cell_ne_zero _ measurable_childIndex' ad] with p hp
  set η := p.1
  set v := p.2
  set j := childIndex v
  have mD : MeasurableSet (childIndex ⁻¹' {j}) := measurable_childIndex' (measurableSet_singleton j)
  refine ⟨fun a => (a + j 0) / 2, halving_dist (j 0), cubeX_childPoint v, ?_⟩
  have e : (dyadicMagnify p).1.val = (η.val (childIndex ⁻¹' {j}))⁻¹ • (η.val.restrict (childIndex ⁻¹' {j})).map childPoint := by
    simp only [dyadicMagnify]; rw [dif_neg hp]
  change horizBranch (η, j) = horizBranch (η, j) univ • (horizKernel (dyadicMagnify p).1).map _
  rw [horizKernel_apply, e, horizBranch_apply, Measure.map_apply measurable_cubeX MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.map_smul, Measure.map_smul,
    Measure.map_map measurable_cubeX measurable_childPoint',
    Measure.map_map (by fun_prop : Measurable fun a : ℝ => (a + j 0) / 2) (measurable_cubeX.comp measurable_childPoint'),
    smul_smul, ENNReal.mul_inv_cancel hp (measure_ne_top _ _), one_smul]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem mD] with w hw
  have hw' : childIndex w = j := hw
  simp only [Function.comp_apply]
  rw [← hw', cubeX_childPoint]


section Posterior
variable {X S E : Type*} [MeasurableSpace X] [MeasurableSpace S] [MetricSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [HasBesicovitchCovering E]

/-- The mean limiting branch information is the mean of any jointly measurable
version of minus the logarithm of the posterior density. -/
theorem integral_limitingInfo {μ : Measure X} [IsProbabilityMeasure μ] (m : Measure S) [IsFiniteMeasure m]
    (ρ ν : Kernel S E) [IsFiniteKernel ρ] [IsMarkovKernel ν] (dom : ∀ a, ρ a ≤ ν a)
    {s : X → S} {Z : X → E} (ms : Measurable s) (mz : Measurable Z)
    (joint : μ.map (fun x => (s x, Z x)) = m ⊗ₘ ρ) {r : ℕ → ℝ} (small : Tendsto r atTop (𝓝[>] 0))
    (ig : Integrable (limitingInfo ρ ν s Z r) μ) (G : S × E → ℝ) (mG : Measurable G)
    (iG : Integrable (fun x => G (s x, Z x)) μ)
    (post : ∀ a, ∀ᵐ y ∂ρ a, -Real.log ((ρ a).rnDeriv (ν a) y).toReal = G (a, y)) :
    ∫ x, limitingInfo ρ ν s Z r x ∂μ = ∫ x, G (s x, Z x) ∂μ := by
  let g (z : S × E) := liminf (fun n => branchBallInfo (ρ z.1) (ν z.1) z.2 (r n)) atTop
  have mg : Measurable g := Measurable.liminf fun n => measurable_branchBallInfo ρ ν (r n)
  have mo : Measurable (fun x => (s x, Z x)) := ms.prodMk mz
  have eqg : limitingInfo ρ ν s Z r = g ∘ (fun x => (s x, Z x)) := rfl
  have ig' : Integrable g (m ⊗ₘ ρ) := by
    rw [← joint]; exact (integrable_map_measure mg.aestronglyMeasurable mo.aemeasurable).2 (eqg ▸ ig)
  have iG' : Integrable G (m ⊗ₘ ρ) := by
    rw [← joint]; exact (integrable_map_measure mG.aestronglyMeasurable mo.aemeasurable).2 iG
  have L : ∫ x, limitingInfo ρ ν s Z r x ∂μ = ∫ z, g z ∂(m ⊗ₘ ρ) := by
    rw [← joint, integral_map mo.aemeasurable mg.aestronglyMeasurable]; rfl
  have R : ∫ x, G (s x, Z x) ∂μ = ∫ z, G z ∂(m ⊗ₘ ρ) := by
    rw [← joint, integral_map mo.aemeasurable mG.aestronglyMeasurable]
  rw [L, R, Measure.integral_compProd ig', Measure.integral_compProd iG']
  apply integral_congr_ae; apply Eventually.of_forall; intro a
  apply integral_congr_ae
  filter_upwards [limitingInfo_eq_posterior ρ ν dom small a, post a] with y h1 h2
  exact h1.trans h2

end Posterior

theorem adapted_horiz_joint {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    P.map (fun p => (p.1, cubeX p.2)) = P.fst ⊗ₘ horizKernel := by
  have mf : Measurable (fun p : PlanarPair => (p.1, cubeX p.2)) := measurable_fst.prodMk (measurable_cubeX.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply mf hA, Measure.compProd_apply hA]
  conv_lhs => rw [ad.disintegrate]
  rw [Measure.compProd_apply (mf hA)]
  apply lintegral_congr; intro η
  rw [horizKernel_apply, Measure.map_apply measurable_cubeX (measurable_prodMk_left hA)]
  rfl

/-- The labelled abscissa law is the horizontal marginal with density the slice
mass of the vertical half. -/
theorem horizBranch_eq_withDensity (q : PlanarLaw × (Fin 2 → ℤ)) :
    horizBranch q = (horizKernel q.1).withDensity
      ((halfCell (q.2 0)).indicator fun x => sliceKernel (q.1, x) (halfCell (q.2 1))) := by
  ext T hT
  have mH0 := measurableSet_halfCell (q.2 0)
  have mH1 := measurableSet_halfCell (q.2 1)
  rw [horizBranch_apply, Measure.map_apply measurable_cubeX hT, Measure.restrict_apply (measurable_cubeX hT),
    withDensity_apply _ hT, ← lintegral_indicator hT, childIndex_preimage]
  have eq : cubeX ⁻¹' T ∩ cubePair ⁻¹' (halfCell (q.2 0) ×ˢ halfCell (q.2 1)) =
      cubePair ⁻¹' ((T ∩ halfCell (q.2 0)) ×ˢ halfCell (q.2 1)) := by
    ext v; simp only [mem_inter_iff, mem_preimage, mem_prod, cubePair]; tauto
  rw [eq, ← Measure.map_apply measurable_cubePair ((hT.inter mH0).prod mH1), planar_disintegration,
    Measure.compProd_apply_prod (hT.inter mH0) mH1, ← lintegral_indicator (hT.inter mH0)]
  apply lintegral_congr; intro x
  by_cases hx : x ∈ T <;> by_cases h0 : x ∈ halfCell (q.2 0) <;> simp [hx, h0, indicator, Kernel.sectR_apply]

theorem horizBranch_posterior (q : PlanarLaw × (Fin 2 → ℤ)) :
    ∀ᵐ x ∂horizBranch q, -Real.log ((horizBranch q).rnDeriv (horizParent q) x).toReal =
      -Real.log (sliceKernel (q.1, x) (halfCell (q.2 1))).toReal := by
  have mf : Measurable ((halfCell (q.2 0)).indicator fun x => sliceKernel (q.1, x) (halfCell (q.2 1))) :=
    ((sliceKernel.measurable_coe (measurableSet_halfCell _)).comp measurable_prodMk_left).indicator
      (measurableSet_halfCell _)
  have hp : horizParent q = horizKernel q.1 := rfl
  have rn := Measure.rnDeriv_withDensity (horizKernel q.1) mf
  rw [← horizBranch_eq_withDensity] at rn
  have ac : horizBranch q ≪ horizKernel q.1 := by
    rw [horizBranch_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  have supp : ∀ᵐ x ∂horizBranch q, x ∈ halfCell (q.2 0) := by
    rw [horizBranch_eq_withDensity, ae_withDensity_iff mf]
    exact Eventually.of_forall fun x hx => by
      by_contra h; exact hx (indicator_of_not_mem h _)
  filter_upwards [ac.ae_le rn, supp] with x h1 h2
  rw [hp, h1, indicator_of_mem h2]


/-- Slice restricted to a labelled vertical half. -/
def sliceBranch : Kernel ((PlanarLaw × ℝ) × ℤ) ℝ where
  toFun z := (sliceKernel z.1).restrict (halfCell z.2)
  measurable' := by
    apply Measure.measurable_of_measurable_coe; intro S hS
    simp only [Measure.restrict_apply hS]
    exact measurable_from_prod_countable fun j => sliceKernel.measurable_coe (hS.inter (measurableSet_halfCell j))

instance : IsFiniteKernel sliceBranch :=
  ⟨⟨1, ENNReal.one_lt_top, fun z => by
    change (sliceKernel z.1).restrict _ univ ≤ 1
    rw [Measure.restrict_apply_univ]; exact prob_le_one⟩⟩

theorem sliceBranch_apply (z : (PlanarLaw × ℝ) × ℤ) : sliceBranch z = (sliceKernel z.1).restrict (halfCell z.2) := rfl

/-- Slice parent kernel, ignoring the label. -/
def sliceParent : Kernel ((PlanarLaw × ℝ) × ℤ) ℝ := sliceKernel.comap Prod.fst measurable_fst

instance : IsMarkovKernel sliceParent := by unfold sliceParent; infer_instance

theorem sliceBranch_le (z : (PlanarLaw × ℝ) × ℤ) : sliceBranch z ≤ sliceParent z :=
  Measure.restrict_le_self

/-- Joint law of the labelled slice state and the height. -/
theorem slice_label_joint {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    P.map (fun p => ((sliceState p, childIndex p.2 1), cubeY p.2)) =
      ((P.map sliceState).prod labelCount) ⊗ₘ sliceBranch := by
  have mf : Measurable (fun p : PlanarPair => ((sliceState p, childIndex p.2 1), cubeY p.2)) :=
    (measurable_sliceState.prodMk ((measurable_childLabel 1).comp measurable_snd)).prodMk
      (measurable_cubeY.comp measurable_snd)
  have mg : Measurable (fun p : PlanarPair => (sliceState p, cubeY p.2)) :=
    measurable_sliceState.prodMk (measurable_cubeY.comp measurable_snd)
  have mlab : Measurable (fun z : (PlanarLaw × ℝ) × ℝ => ((z.1, ⌊2 * z.2⌋), z.2)) :=
    (measurable_fst.prodMk (Int.measurable_floor.comp (measurable_const.mul measurable_snd))).prodMk measurable_snd
  ext A hA
  have comp : (fun p : PlanarPair => ((sliceState p, childIndex p.2 1), cubeY p.2)) =
      (fun z : (PlanarLaw × ℝ) × ℝ => ((z.1, ⌊2 * z.2⌋), z.2)) ∘ (fun p => (sliceState p, cubeY p.2)) := rfl
  rw [comp, ← Measure.map_map mlab mg, slice_joint ad, Measure.map_apply mlab hA,
    Measure.compProd_apply (mlab hA), Measure.compProd_apply hA,
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hA).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_slice_unit ad] with q hq
  rw [lintegral_labelCount]
  have inj := tripleLabel_injective
  have meas (k : Fin 3) : MeasurableSet (halfCell (tripleLabel k) ∩ Prod.mk (q, tripleLabel k) ⁻¹' A) :=
    (measurableSet_halfCell _).inter (measurable_prodMk_left hA)
  have disj : Pairwise (fun a b : Fin 3 =>
      Disjoint (halfCell (tripleLabel a) ∩ Prod.mk (q, tripleLabel a) ⁻¹' A)
        (halfCell (tripleLabel b) ∩ Prod.mk (q, tripleLabel b) ⁻¹' A)) :=
    fun a b hab => (Disjoint.preimage _ (disjoint_singleton.2 (inj.ne hab))).mono inter_subset_left inter_subset_left
  have each (k : Fin 3) : sliceBranch (q, tripleLabel k) (Prod.mk (q, tripleLabel k) ⁻¹' A) =
      sliceKernel q (halfCell (tripleLabel k) ∩ Prod.mk (q, tripleLabel k) ⁻¹' A) := by
    rw [sliceBranch_apply, Measure.restrict_apply (measurable_prodMk_left hA), inter_comm]
  simp only [each]
  rw [← tsum_fintype, ← measure_iUnion disj meas]
  have sub : (Icc (0:ℝ) 1 : Set ℝ) ∩ (Prod.mk q ⁻¹' ((fun z : (PlanarLaw × ℝ) × ℝ => ((z.1, ⌊2 * z.2⌋), z.2)) ⁻¹' A)) =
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
theorem slice_similarity {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    SimilarityBranch (μ := P) dyadicMagnify (fun p => (sliceState p, childIndex p.2 1)) (fun p => cubeY p.2)
      sliceBranch sliceParent (1/2) := by
  filter_upwards [ae_magnified_slice ad, ae_slice_cell_pos ad] with p hs hpos
  set y := cubeY p.2
  set j := childIndex p.2 1
  have hj : j = ⌊2 * y⌋ := rfl
  have pos : sliceKernel (sliceState p) (halfCell j) ≠ 0 := by
    rw [hj, ← dyadicCell_one]; exact (hpos 1).ne'
  have hy : cubeY (dyadicMagnify p).2 = 2 * y - j := by
    simp only [dyadicMagnify, cubeY, childPoint, y, j, childIndex]; rw [Int.fract]
  refine ⟨fun a => (a + j) / 2, halving_dist j, by rw [hy]; ring, ?_⟩
  change sliceBranch (sliceState p, j) = sliceBranch (sliceState p, j) univ •
    (sliceKernel (sliceState (dyadicMagnify p))).map _
  rw [hs, sliceBranch_apply, halfSlice, Measure.map_smul, Measure.map_map (by fun_prop) (measurable_affine j),
    Measure.restrict_apply_univ, smul_smul, ENNReal.mul_inv_cancel pos (measure_ne_top _ _), one_smul]
  have id : ((fun a : ℝ => (a + j) / 2) ∘ fun y : ℝ => 2 * y - j) = id := by funext a; simp
  rw [id, Measure.map_id]

theorem sliceBranch_posterior (z : (PlanarLaw × ℝ) × ℤ) :
    ∀ᵐ y ∂sliceBranch z, -Real.log ((sliceBranch z).rnDeriv (sliceParent z) y).toReal = 0 := by
  have hp : sliceParent z = sliceKernel z.1 := rfl
  have rn := Measure.rnDeriv_restrict_self (sliceKernel z.1) (measurableSet_halfCell z.2)
  have ac : sliceBranch z ≪ sliceKernel z.1 := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  filter_upwards [ac.ae_le rn, ae_restrict_mem (measurableSet_halfCell z.2)] with y h1 h2
  rw [hp, sliceBranch_apply, h1, indicator_of_mem h2]
  simp


theorem sliceInfo_one_eq (p : PlanarPair) :
    sliceInfo 1 p = -Real.log (sliceKernel (sliceState p) (halfCell (childIndex p.2 1))).toReal := by
  rw [sliceInfo, dyadicCell_one]; rfl

theorem cellInformation_one_eq (p : PlanarPair) :
    cellInformation (dyadicWord 1) p = -Real.log (p.1.val (childIndex ⁻¹' {childIndex p.2})).toReal := by
  have e : cubeAddress (d := 2) 1 = childIndex := by funext v i; simp [cubeAddress, childIndex]
  rw [cellInformation, dyadicWord_cell_eq_grid 0 p.2, e]

/-- Slice dimension of a CP-distribution: mean one-step slice information in bits. -/
def cpSliceDimension (P : Measure PlanarPair) : ℝ := (∫ p, sliceInfo 1 p ∂P) / Real.log 2

/-- Horizontal marginals and slices of an ergodic dyadic CP-distribution are
exact dimensional. The two dimensions add up to the CP dimension. -/
theorem ergodic_cp_slice_dimensions {P : Measure PlanarPair} (cp : DyadicCP P) (erg : Ergodic dyadicMagnify P) :
    (∀ᵐ η ∂P.fst, ∀ᵐ x ∂horizKernel η, Tendsto (fun r : ℝ => Real.log (horizKernel η (ball x r)).toReal / Real.log r)
      (𝓝[>] 0) (𝓝 (cpEntropyDimension P - cpSliceDimension P))) ∧
    (∀ᵐ q ∂P.map sliceState, ∀ᵐ y ∂sliceKernel q, Tendsto (fun r : ℝ => Real.log (sliceKernel q (ball y r)).toReal / Real.log r)
      (𝓝[>] 0) (𝓝 (cpSliceDimension P))) := by
  letI := cp.1
  have ad := cp.2.1
  have q0 : (0:ℝ) < 1/2 := by norm_num
  have q1 : (1/2 : ℝ) < 1 := by norm_num
  have lq : -Real.log (1/2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
  have small : Tendsto (fun n : ℕ => (1:ℝ) * (1/2) ^ n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1, Eventually.of_forall fun n => ?_⟩
    change (0:ℝ) < 1 * (1/2) ^ n
    positivity
  have unit_ball (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : Icc (0:ℝ) 1 ⊆ closedBall x 1 := by
    intro y hy; rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  constructor
  · -- horizontal marginal
    let s (p : PlanarPair) := (p.1, childIndex p.2)
    let Z (p : PlanarPair) := cubeX p.2
    have ms : Measurable s := measurable_fst.prodMk (measurable_childIndex'.comp measurable_snd)
    have mz : Measurable Z := measurable_cubeX.comp measurable_snd
    have full : ∀ᵐ p ∂P, horizParent (s p) (closedBall (Z p) 1) = 1 := by
      apply Eventually.of_forall; intro p
      change horizKernel p.1 _ = 1
      rw [horizKernel_apply, Measure.map_apply measurable_cubeX measurableSet_closedBall]
      convert measure_univ (μ := p.1.val)
      apply eq_univ_of_forall; intro v
      exact unit_ball _ (p.2 0).2 (v 0).2
    obtain ⟨iW, ig, rate⟩ := stationary_similarity_mass_rate erg (P.fst.prod childCount) horizBranch horizParent
      horizBranch_le s Z ms mz (horiz_joint ad) one_pos q0 q1 full (horiz_similarity ad)
    have W_eq (p : PlanarPair) : -Real.log (horizBranch (s p) univ).toReal = cellInformation (dyadicWord 1) p := by
      rw [cellInformation_one_eq, horizBranch_apply, Measure.map_apply measurable_cubeX MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]
    have IW : ∫ p, -Real.log (horizBranch (s p) univ).toReal ∂P = ∫ η, dyadicEntropy 1 η ∂P.fst := by
      simp_rw [W_eq]; exact (adapted_one_step_information ad).2.2
    have G_eq (p : PlanarPair) : -Real.log (sliceKernel ((s p).1, Z p) (halfCell ((s p).2 1))).toReal = sliceInfo 1 p := by
      rw [sliceInfo_one_eq]; rfl
    have mG : Measurable (fun z : (PlanarLaw × (Fin 2 → ℤ)) × ℝ =>
        -Real.log (sliceKernel (z.1.1, z.2) (halfCell (z.1.2 1))).toReal) := by
      have h : Measurable (fun w : (PlanarLaw × ℝ) × ℤ => sliceKernel w.1 (halfCell w.2)) :=
        measurable_from_prod_countable fun j => sliceKernel.measurable_coe (measurableSet_halfCell j)
      exact (Real.measurable_log.comp (h.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
        ((measurable_pi_apply 1).comp measurable_fst.snd))).ennreal_toReal).neg
    have Ig := integral_limitingInfo (P.fst.prod childCount) horizBranch horizParent horizBranch_le ms mz (horiz_joint ad)
      small ig _ mG (by simp_rw [G_eq]; exact integrable_sliceInfo ad 1) (fun a => horizBranch_posterior a)
    simp_rw [G_eq] at Ig
    have rate' : ∀ᵐ p ∂P, Tendsto (fun n : ℕ => -Real.log (horizKernel p.1 (closedBall (cubeX p.2) (1 * (1/2) ^ n))).toReal / n)
        atTop (𝓝 ((∫ η, dyadicEntropy 1 η ∂P.fst) - ∫ p, sliceInfo 1 p ∂P)) := by
      filter_upwards [rate] with p hp
      rw [← IW, ← Ig]; exact hp.2
    have H := conditional_dimension_of_sample_rate P P.fst horizKernel (fun p => p.1) (fun p => cubeX p.2)
      measurable_fst mz (adapted_horiz_joint ad) one_pos q0 q1 rate'
    filter_upwards [H] with η hη
    filter_upwards [hη] with x hx
    convert hx using 2
    rw [lq, cpEntropyDimension, cpSliceDimension, sub_div]
  · -- slices
    let s (p : PlanarPair) := (sliceState p, childIndex p.2 1)
    let Z (p : PlanarPair) := cubeY p.2
    have ms : Measurable s := measurable_sliceState.prodMk ((measurable_childLabel 1).comp measurable_snd)
    have mz : Measurable Z := measurable_cubeY.comp measurable_snd
    have full : ∀ᵐ p ∂P, sliceParent (s p) (closedBall (Z p) 1) = 1 := by
      have h := ae_of_ae_map measurable_sliceState.aemeasurable (ae_slice_unit ad)
      filter_upwards [h] with p hp
      change sliceKernel (sliceState p) _ = 1
      apply le_antisymm prob_le_one
      have one : sliceKernel (sliceState p) (Icc 0 1) = 1 := by
        exact (prob_compl_eq_zero_iff measurableSet_Icc).1 hp
      rw [← one]; exact measure_mono (unit_ball _ (p.2 1).2)
    obtain ⟨iW, ig, rate⟩ := stationary_similarity_mass_rate erg ((P.map sliceState).prod labelCount) sliceBranch sliceParent
      sliceBranch_le s Z ms mz (slice_label_joint ad) one_pos q0 q1 full (slice_similarity ad)
    have W_eq (p : PlanarPair) : -Real.log (sliceBranch (s p) univ).toReal = sliceInfo 1 p := by
      rw [sliceInfo_one_eq, sliceBranch_apply, Measure.restrict_apply_univ]
    have Ig := integral_limitingInfo ((P.map sliceState).prod labelCount) sliceBranch sliceParent sliceBranch_le ms mz
      (slice_label_joint ad) small ig (fun _ => 0) measurable_const (integrable_const 0) sliceBranch_posterior
    simp only [integral_zero] at Ig
    have rate' : ∀ᵐ p ∂P, Tendsto (fun n : ℕ => -Real.log (sliceKernel (sliceState p) (closedBall (cubeY p.2) (1 * (1/2) ^ n))).toReal / n)
        atTop (𝓝 (∫ p, sliceInfo 1 p ∂P)) := by
      filter_upwards [rate] with p hp
      have e := hp.2
      simp_rw [W_eq, Ig, sub_zero] at e
      exact e
    have H := conditional_dimension_of_sample_rate P (P.map sliceState) sliceKernel sliceState (fun p => cubeY p.2)
      measurable_sliceState mz (slice_joint ad) one_pos q0 q1 rate'
    filter_upwards [H] with q hq
    filter_upwards [hq] with y hy
    convert hy using 2
    rw [lq, cpSliceDimension]

end Takagi
