import Takagi.CPErgodicDecomposition
import Takagi.PlanarProjection

/-! # Horizontal marginals and vertical slices of planar laws

A planar probability on the closed unit square is identified with its
image in `ℝ × ℝ`. Its horizontal marginal and a jointly measurable family
of vertical slices (conditional laws of the height given the horizontal
coordinate) are fixed once for all planar laws. One step of dyadic
magnification acts on the slices by restriction to a vertical half
interval followed by an affine rescaling. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Horizontal coordinate of a point of the unit square. -/
def cubeX (x : ObservationCube 2) : ℝ := (x 0 : ℝ)
/-- Vertical coordinate of a point of the unit square. -/
def cubeY (x : ObservationCube 2) : ℝ := (x 1 : ℝ)
/-- Both coordinates of a point of the unit square. -/
def cubePair (x : ObservationCube 2) : ℝ × ℝ := (cubeX x, cubeY x)

theorem measurable_cubeX : Measurable cubeX :=
  measurable_subtype_coe.comp (measurable_pi_apply 0)
theorem measurable_cubeY : Measurable cubeY :=
  measurable_subtype_coe.comp (measurable_pi_apply 1)
theorem measurable_cubePair : Measurable cubePair := measurable_cubeX.prodMk measurable_cubeY

/-- The planar law as a probability on `ℝ × ℝ`. -/
def planarPairKernel : Kernel PlanarLaw (ℝ × ℝ) := resampleLaw.map cubePair

instance : IsMarkovKernel planarPairKernel := Kernel.IsMarkovKernel.map _ measurable_cubePair

theorem planarPairKernel_apply (η : PlanarLaw) : planarPairKernel η = η.val.map cubePair := by
  rw [planarPairKernel, Kernel.map_apply _ measurable_cubePair]; rfl

/-- Horizontal marginal of a planar law. -/
def horizKernel : Kernel PlanarLaw ℝ := planarPairKernel.fst

instance : IsMarkovKernel horizKernel := by unfold horizKernel; infer_instance

theorem horizKernel_apply (η : PlanarLaw) : horizKernel η = η.val.map cubeX := by
  rw [horizKernel, Kernel.fst_apply, planarPairKernel_apply, Measure.map_map measurable_fst measurable_cubePair]
  rfl

/-- Vertical slices, jointly measurable in the planar law and the abscissa. -/
def sliceKernel : Kernel (PlanarLaw × ℝ) ℝ := planarPairKernel.condKernel

instance : IsMarkovKernel sliceKernel := by unfold sliceKernel; infer_instance

/-- Disintegration of each planar law along the horizontal coordinate. -/
theorem planar_disintegration (η : PlanarLaw) :
    η.val.map cubePair = horizKernel η ⊗ₘ Kernel.sectR sliceKernel η := by
  rw [← planarPairKernel_apply, horizKernel, sliceKernel,
    ← Kernel.compProd_apply_eq_compProd_sectR, Kernel.disintegrate]

/-- Half-open dyadic half interval with integer label. -/
def halfCell (j : ℤ) : Set ℝ := {x | ⌊2 * x⌋ = j}

theorem measurableSet_halfCell (j : ℤ) : MeasurableSet (halfCell j) :=
  (Int.measurable_floor.comp (measurable_const.mul measurable_id)) (measurableSet_singleton j)

theorem childIndex_preimage (j : Fin 2 → ℤ) :
    childIndex ⁻¹' {j} = cubePair ⁻¹' (halfCell (j 0) ×ˢ halfCell (j 1)) := by
  ext v
  simp only [mem_preimage, mem_singleton_iff, mem_prod, halfCell, mem_setOf_eq, cubePair, cubeX, cubeY]
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i
    · exact h0
    · exact h1


/-- Rescaled normalized restriction of a slice to a vertical half interval. -/
def halfSlice (γ : Measure ℝ) (j : ℤ) : Measure ℝ :=
  (γ (halfCell j))⁻¹ • (γ.restrict (halfCell j)).map (fun y : ℝ => 2 * y - j)

theorem measurable_affine (j : ℤ) : Measurable (fun y : ℝ => 2 * y - j) := by fun_prop
theorem measurable_affine_inv (j : ℤ) : Measurable (fun y : ℝ => (y + j) / 2) := by fun_prop

theorem halfSlice_apply (γ : Measure ℝ) (j : ℤ) {S : Set ℝ} (hS : MeasurableSet S) :
    halfSlice γ j S = (γ (halfCell j))⁻¹ * γ (halfCell j ∩ (fun y => 2 * y - j) ⁻¹' S) := by
  rw [halfSlice, Measure.smul_apply, Measure.map_apply (measurable_affine j) hS,
    Measure.restrict_apply (measurable_affine j hS), inter_comm, smul_eq_mul]

theorem halfSlice_univ_le (γ : Measure ℝ) [IsFiniteMeasure γ] (j : ℤ) : halfSlice γ j univ ≤ 1 := by
  rw [halfSlice_apply γ j MeasurableSet.univ, preimage_univ, inter_univ]
  by_cases h : γ (halfCell j) = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

/-- The family of rescaled half slices over a horizontal half interval. -/
def halfSliceKernel (γ : Kernel ℝ ℝ) [IsMarkovKernel γ] (j0 j1 : ℤ) : Kernel ℝ ℝ :=
  Kernel.withDensity (((γ.comap (fun x : ℝ => (x + j0) / 2) (measurable_affine_inv j0)).restrict
    (measurableSet_halfCell j1)).map (fun y => 2 * y - j1))
    (fun x _ => (γ ((x + j0) / 2) (halfCell j1))⁻¹)

theorem halfSliceKernel_apply (γ : Kernel ℝ ℝ) [IsMarkovKernel γ] (j0 j1 : ℤ) (x : ℝ) :
    halfSliceKernel γ j0 j1 x = halfSlice (γ ((x + j0) / 2)) j1 := by
  have mf : Measurable (Function.uncurry fun (x : ℝ) (_ : ℝ) => (γ ((x + j0) / 2) (halfCell j1))⁻¹) :=
    ((γ.measurable_coe (measurableSet_halfCell j1)).comp (measurable_affine_inv j0)).inv.comp measurable_fst
  rw [halfSliceKernel, Kernel.withDensity_apply _ mf, Kernel.map_apply _ (measurable_affine j1),
    Kernel.restrict_apply, Kernel.comap_apply, withDensity_const, halfSlice]

instance (γ : Kernel ℝ ℝ) [IsMarkovKernel γ] (j0 j1 : ℤ) : IsFiniteKernel (halfSliceKernel γ j0 j1) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x => by rw [halfSliceKernel_apply]; exact halfSlice_univ_le _ _⟩⟩

/-- Restricting a disintegrated planar law to a product of half intervals and
rescaling both coordinates disintegrates through the rescaled half slices. -/
theorem restrict_map_disintegration (μ : Measure ℝ) [IsFiniteMeasure μ] (γ : Kernel ℝ ℝ)
    [IsMarkovKernel γ] (j0 j1 : ℤ) :
    let R := ((μ ⊗ₘ γ).restrict (halfCell j0 ×ˢ halfCell j1)).map
      (Prod.map (fun x : ℝ => 2 * x - j0) (fun y : ℝ => 2 * y - j1))
    R = R.fst ⊗ₘ halfSliceKernel γ j0 j1 := by
  intro R
  set A := halfCell j0
  set B := halfCell j1
  set a := fun x : ℝ => 2 * x - j0
  set b := fun y : ℝ => 2 * y - j1
  have mA : MeasurableSet A := measurableSet_halfCell j0
  have mB : MeasurableSet B := measurableSet_halfCell j1
  have ma : Measurable a := measurable_affine j0
  have mb : Measurable b := measurable_affine j1
  have mΨ : Measurable (Prod.map a b) := ma.prodMap mb
  have inv (x : ℝ) : (a x + j0) / 2 = x := by simp only [a]; ring
  have fstR : R.fst = ((μ.restrict A).withDensity (fun x => γ x B)).map a := by
    ext T hT
    rw [Measure.fst_apply hT, Measure.map_apply mΨ (measurable_fst hT),
      Measure.restrict_apply (mΨ (measurable_fst hT)), Measure.map_apply ma hT,
      withDensity_apply _ (ma hT), Measure.restrict_restrict (ma hT),
      Measure.compProd_apply ((mΨ (measurable_fst hT)).inter (mA.prod mB))]
    rw [← lintegral_indicator ((ma hT).inter mA)]
    congr 1; funext x
    by_cases hx : x ∈ a ⁻¹' T ∩ A
    · rw [indicator_of_mem hx]
      congr 1; ext y
      simp only [mem_preimage, mem_inter_iff, Prod.map_apply, mem_prod]
      exact ⟨fun h => h.2.2, fun h => ⟨hx.1, hx.2, h⟩⟩
    · rw [indicator_of_not_mem hx]
      convert measure_empty (μ := γ x)
      ext y
      simp only [mem_preimage, mem_inter_iff, Prod.map_apply, mem_prod, mem_empty_iff_false, iff_false]
      exact fun h => hx ⟨h.1, h.2.1⟩
  ext S hS
  have mK := Kernel.measurable_kernel_prodMk_left (κ := halfSliceKernel γ j0 j1) hS
  rw [Measure.compProd_apply hS, fstR, lintegral_map mK ma,
    lintegral_withDensity_eq_lintegral_mul _ (γ.measurable_coe mB)
      (show Measurable (fun x => halfSliceKernel γ j0 j1 (a x) (Prod.mk (a x) ⁻¹' S)) from mK.comp ma),
    Measure.map_apply mΨ hS, Measure.restrict_apply (mΨ hS), Measure.compProd_apply ((mΨ hS).inter (mA.prod mB)),
    ← lintegral_indicator mA]
  apply lintegral_congr; intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [halfSliceKernel_apply, inv, halfSlice_apply _ _ (measurable_prodMk_left hS), ← mul_assoc]
    have sect : Prod.mk x ⁻¹' (Prod.map a b ⁻¹' S ∩ A ×ˢ B) = B ∩ b ⁻¹' (Prod.mk (a x) ⁻¹' S) := by
      ext y; simp only [mem_preimage, mem_inter_iff, Prod.map_apply, mem_prod]
      exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hx, h.1⟩⟩
    rw [sect]
    by_cases h0 : γ x B = 0
    · rw [h0, zero_mul, zero_mul]; exact measure_mono_null inter_subset_left h0
    · rw [ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
  · rw [indicator_of_not_mem hx]
    convert measure_empty (μ := γ x)
    ext y; simp only [mem_preimage, mem_inter_iff, Prod.map_apply, mem_prod, mem_empty_iff_false, iff_false]
    exact fun h => hx h.2.1


/-- Two finite measures on the line agree when their masses of rational
half lines and their total masses agree. -/
theorem measure_eq_of_rat (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ q : ℚ, μ (Iic (q : ℝ)) = ν (Iic (q : ℝ))) (hu : μ univ = ν univ) : μ = ν := by
  apply ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat _ hu
  intro s hs
  simp only [mem_iUnion, mem_singleton_iff] at hs
  obtain ⟨q, rfl⟩ := hs
  exact h q

/-- The affine map sending a dyadic child of the square onto the square. -/
def childAffine (j : Fin 2 → ℤ) : ℝ × ℝ → ℝ × ℝ :=
  Prod.map (fun x : ℝ => 2 * x - j 0) (fun y : ℝ => 2 * y - j 1)

theorem measurable_childAffine (j : Fin 2 → ℤ) : Measurable (childAffine j) :=
  (measurable_affine (j 0)).prodMap (measurable_affine (j 1))

theorem cubePair_childPoint {v : ObservationCube 2} :
    cubePair (childPoint v) = childAffine (childIndex v) (cubePair v) := by
  simp only [cubePair, cubeX, cubeY, childPoint, childAffine, Prod.map_apply, childIndex]
  rw [Int.fract, Int.fract]

/-- The magnified planar law, read in coordinates. -/
theorem magnified_pair (η : PlanarLaw) (y : ObservationCube 2)
    (h : η.val (childIndex ⁻¹' {childIndex y}) ≠ 0) :
    (dyadicMagnify (η, y)).1.val.map cubePair =
      (η.val (childIndex ⁻¹' {childIndex y}))⁻¹ •
        ((η.val.map cubePair).restrict (halfCell (childIndex y 0) ×ˢ halfCell (childIndex y 1))).map
          (childAffine (childIndex y)) := by
  have e : (dyadicMagnify (η, y)).1.val = (η.val (childIndex ⁻¹' {childIndex y}))⁻¹ •
      (η.val.restrict (childIndex ⁻¹' {childIndex y})).map childPoint := by
    simp only [dyadicMagnify]; rw [dif_neg h]
  rw [e]
  set j := childIndex y
  have mD : MeasurableSet (childIndex ⁻¹' {j}) := measurable_childIndex' (measurableSet_singleton j)
  rw [Measure.map_smul, Measure.map_map measurable_cubePair measurable_childPoint']
  congr 1
  have cong : (cubePair ∘ childPoint) =ᵐ[η.val.restrict (childIndex ⁻¹' {j})] (childAffine j ∘ cubePair) := by
    filter_upwards [ae_restrict_mem mD] with v hv
    simp only [Function.comp_apply, cubePair_childPoint]
    rw [show childIndex v = j from hv]
  rw [Measure.map_congr cong, ← Measure.map_map (measurable_childAffine j) measurable_cubePair,
    Measure.restrict_map measurable_cubePair ((measurableSet_halfCell _).prod (measurableSet_halfCell _)),
    ← childIndex_preimage]

/-- Slices of a magnified planar law are the rescaled half slices of the
original law, for almost every abscissa. -/
theorem magnified_slices (η : PlanarLaw) (y : ObservationCube 2)
    (h : η.val (childIndex ⁻¹' {childIndex y}) ≠ 0) :
    ∀ᵐ x ∂horizKernel (dyadicMagnify (η, y)).1,
      sliceKernel ((dyadicMagnify (η, y)).1, x) =
        halfSlice (sliceKernel (η, (x + childIndex y 0) / 2)) (childIndex y 1) := by
  set j := childIndex y
  set η' := (dyadicMagnify (η, y)).1
  set ρ' := η'.val.map cubePair
  set R := ((horizKernel η ⊗ₘ Kernel.sectR sliceKernel η).restrict (halfCell (j 0) ×ˢ halfCell (j 1))).map
      (Prod.map (fun x : ℝ => 2 * x - j 0) (fun y : ℝ => 2 * y - j 1))
  have dis := restrict_map_disintegration (horizKernel η) (Kernel.sectR sliceKernel η) (j 0) (j 1)
  have eq : ρ' = (η.val (childIndex ⁻¹' {j}))⁻¹ • R := by
    rw [show ρ' = _ from magnified_pair η y h, planar_disintegration]; rfl
  have fst : ρ'.fst = horizKernel η' := by
    rw [horizKernel_apply, Measure.fst, Measure.map_map measurable_fst measurable_cubePair]; rfl
  have one : ρ' = ρ'.fst ⊗ₘ halfSliceKernel (Kernel.sectR sliceKernel η) (j 0) (j 1) := by
    rw [eq, Measure.fst, Measure.map_smul, ← Measure.fst, Measure.compProd_smul_left]
    exact congrArg _ dis
  have two : ρ' = ρ'.fst ⊗ₘ Kernel.sectR sliceKernel η' := by
    rw [fst]; exact planar_disintegration η'
  have u1 := eq_condKernel_of_measure_eq_compProd _ one
  have u2 := eq_condKernel_of_measure_eq_compProd _ two
  rw [fst] at u1 u2
  filter_upwards [u1, u2] with x h1 h2
  rw [Kernel.sectR_apply] at h2
  rw [h2, ← h1, halfSliceKernel_apply, Kernel.sectR_apply]


theorem cubeX_childPoint (v : ObservationCube 2) :
    (cubeX (childPoint v) + childIndex v 0) / 2 = cubeX v := by
  simp only [cubeX, childPoint, childIndex]
  rw [Int.fract]; ring

theorem measurable_halfSlice_apply {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun q : (PlanarLaw × ℝ) × ℤ => halfSlice (sliceKernel q.1) q.2 S) := by
  apply measurable_from_prod_countable; intro j
  simp only [halfSlice_apply _ _ hS]
  exact (sliceKernel.measurable_coe (measurableSet_halfCell j)).inv.mul
    (sliceKernel.measurable_coe ((measurableSet_halfCell j).inter (measurable_affine j hS)))

/-- Slice data of a planar pair: the law and the abscissa of the point. -/
def sliceState (p : PlanarPair) : PlanarLaw × ℝ := (p.1, cubeX p.2)

theorem measurable_sliceState : Measurable sliceState :=
  measurable_fst.prodMk (measurable_cubeX.comp measurable_snd)

theorem measurable_childLabel (i : Fin 2) : Measurable (fun v : ObservationCube 2 => childIndex v i) :=
  (measurable_pi_apply i).comp measurable_childIndex'

/-- Along an adapted law, the slice at the magnified point is the rescaled
half slice at the original point. -/
theorem ae_magnified_slice {P : Measure PlanarPair} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    ∀ᵐ p ∂P, sliceKernel (sliceState (dyadicMagnify p)) =
      halfSlice (sliceKernel (sliceState p)) (childIndex p.2 1) := by
  let F (p : PlanarPair) := sliceKernel (sliceState (dyadicMagnify p))
  let G (p : PlanarPair) := halfSlice (sliceKernel (sliceState p)) (childIndex p.2 1)
  have mF {S : Set ℝ} (hS : MeasurableSet S) : Measurable (fun p => F p S) := by
    have h1 : Measurable (fun q : PlanarLaw × ℝ => sliceKernel q S) := sliceKernel.measurable_coe hS
    have h2 : Measurable (fun p : PlanarPair => sliceState (dyadicMagnify p)) :=
      measurable_sliceState.comp (dyadicMagnify_measurable 2)
    exact h1.comp h2
  have mG {S : Set ℝ} (hS : MeasurableSet S) : Measurable (fun p => G p S) := by
    have h1 := measurable_halfSlice_apply hS
    have h2 : Measurable (fun p : PlanarPair => (sliceState p, childIndex p.2 1)) :=
      measurable_sliceState.prodMk ((measurable_childLabel 1).comp measurable_snd)
    have h3 := h1.comp h2
    simp only [Function.comp_def] at h3
    exact h3
  have set_eq : {p | F p = G p} = (⋂ q : ℚ, {p | F p (Iic (q:ℝ)) = G p (Iic (q:ℝ))}) ∩ {p | F p univ = G p univ} := by
    ext p
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨fun q => by rw [h], by rw [h]⟩, fun h => measure_eq_of_rat _ _ h.1 h.2⟩
  have meas : MeasurableSet {p | F p = G p} := by
    rw [set_eq]
    exact (MeasurableSet.iInter fun q => measurableSet_eq_fun' (mF measurableSet_Iic) (mG measurableSet_Iic)).inter
      (measurableSet_eq_fun' (mF MeasurableSet.univ) (mG MeasurableSet.univ))
  show ∀ᵐ p ∂P, F p = G p
  rw [ad.disintegrate]
  apply Measure.ae_compProd_of_ae_ae meas
  apply Eventually.of_forall; intro η
  change ∀ᵐ v ∂η.val, F (η, v) = G (η, v)
  have cover : (⋃ j : Fin 2 → ℤ, childIndex ⁻¹' {j}) = (univ : Set (ObservationCube 2)) := by
    ext v; simp
  rw [← Measure.restrict_univ (μ := η.val), ← cover, ae_restrict_iUnion_iff]
  intro j
  by_cases h : η.val (childIndex ⁻¹' {j}) = 0
  · rw [Measure.restrict_eq_zero.2 h]; simp
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero h
  have hy' : childIndex y = j := hy
  subst hy'
  have mD : MeasurableSet (childIndex ⁻¹' {childIndex y}) := measurable_childIndex' (measurableSet_singleton _)
  have good := magnified_slices η y h
  rw [horizKernel_apply] at good
  have g2 := ae_of_ae_map measurable_cubeX.aemeasurable good
  have e : (dyadicMagnify (η, y)).1.val = (η.val (childIndex ⁻¹' {childIndex y}))⁻¹ •
      (η.val.restrict (childIndex ⁻¹' {childIndex y})).map childPoint := by
    simp only [dyadicMagnify]; rw [dif_neg h]
  rw [e, Measure.ae_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))] at g2
  have g3 := ae_of_ae_map measurable_childPoint'.aemeasurable g2
  filter_upwards [g3, ae_restrict_mem mD] with v hv hD
  have hc : childIndex v = childIndex y := hD
  change sliceKernel (sliceState (dyadicMagnify (η, v))) = halfSlice (sliceKernel (η, cubeX v)) (childIndex v 1)
  rw [dyadicMagnify_eq_of_childIndex hc]
  simp only [sliceState]
  rw [hv, ← hc, cubeX_childPoint]

end Takagi
