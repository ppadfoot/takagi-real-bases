import Takagi.SliceInformation

/-! # Horizontal marginals and vertical slices in higher dimension

A law on the closed unit cube of dimension `a+1` is read through its first
`a` coordinates, a point of the Euclidean space `ℝ^a`, and its last
coordinate. The horizontal marginal and a jointly measurable family of
vertical slices are fixed once for all laws. One step of dyadic
magnification acts on the slices by restriction to a vertical half interval
followed by an affine rescaling, and the realized slice information is an
additive cocycle. For `a = 1` these are the planar constructions. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- The horizontal Euclidean space. -/
abbrev HSpace (a : ℕ) := EuclideanSpace ℝ (Fin a)
/-- Laws on the cube of dimension `a+1`. -/
abbrev HLaw (a : ℕ) := ProbabilityMeasure (ObservationCube (a+1))
/-- Pairs of a law and a point of the cube of dimension `a+1`. -/
abbrev HPair (a : ℕ) := HLaw a × ObservationCube (a+1)

variable {a : ℕ}

/-- Coordinates as a Euclidean vector. -/
def toH (f : Fin a → ℝ) : HSpace a := (WithLp.equiv 2 (Fin a → ℝ)).symm f

@[simp] theorem toH_apply (f : Fin a → ℝ) (i : Fin a) : toH f i = f i := rfl

theorem measurable_toH : Measurable (toH (a := a)) := (EuclideanSpace.measurableEquiv (Fin a)).symm.measurable

theorem measurable_hcoord (i : Fin a) : Measurable (fun x : HSpace a => x i) :=
  (measurable_pi_apply i).comp (EuclideanSpace.measurableEquiv (Fin a)).measurable

/-- Horizontal coordinates of a point of the cube. -/
def cubeH (v : ObservationCube (a+1)) : HSpace a := toH fun i => (v i.castSucc : ℝ)
/-- Vertical coordinate of a point of the cube. -/
def cubeV (v : ObservationCube (a+1)) : ℝ := (v (Fin.last a) : ℝ)
/-- Both groups of coordinates. -/
noncomputable def cubeHV (v : ObservationCube (a+1)) : HSpace a × ℝ := (cubeH v, cubeV v)

theorem measurable_cubeH : Measurable (cubeH (a := a)) :=
  measurable_toH.comp (measurable_pi_lambda _ fun i => measurable_subtype_coe.comp (measurable_pi_apply _))
theorem measurable_cubeV : Measurable (cubeV (a := a)) :=
  measurable_subtype_coe.comp (measurable_pi_apply _)
theorem measurable_cubeHV : Measurable (cubeHV (a := a)) := measurable_cubeH.prodMk measurable_cubeV

/-- The law as a probability on `ℝ^a × ℝ`. -/
def hPairKernel : Kernel (HLaw a) (HSpace a × ℝ) := resampleLaw.map cubeHV

instance : IsMarkovKernel (hPairKernel (a := a)) := Kernel.IsMarkovKernel.map _ measurable_cubeHV

theorem hPairKernel_apply (η : HLaw a) : hPairKernel η = η.val.map cubeHV := by
  rw [hPairKernel, Kernel.map_apply _ measurable_cubeHV]; rfl

/-- Horizontal marginal. -/
def hHorizKernel : Kernel (HLaw a) (HSpace a) := hPairKernel.fst

instance : IsMarkovKernel (hHorizKernel (a := a)) := by unfold hHorizKernel; infer_instance

theorem hHorizKernel_apply (η : HLaw a) : hHorizKernel η = η.val.map cubeH := by
  rw [hHorizKernel, Kernel.fst_apply, hPairKernel_apply, Measure.map_map measurable_fst measurable_cubeHV]
  rfl

/-- Vertical slices, jointly measurable in the law and the horizontal point. -/
def hSliceKernel : Kernel (HLaw a × HSpace a) ℝ := hPairKernel.condKernel

instance : IsMarkovKernel (hSliceKernel (a := a)) := by unfold hSliceKernel; infer_instance

theorem h_disintegration (η : HLaw a) :
    η.val.map cubeHV = hHorizKernel η ⊗ₘ Kernel.sectR hSliceKernel η := by
  rw [← hPairKernel_apply, hHorizKernel, hSliceKernel,
    ← Kernel.compProd_apply_eq_compProd_sectR, Kernel.disintegrate]

/-- Horizontal half cell with integer labels. -/
def hHalfCell (j : Fin a → ℤ) : Set (HSpace a) := {x | ∀ i, ⌊2 * x i⌋ = j i}

theorem measurableSet_hHalfCell (j : Fin a → ℤ) : MeasurableSet (hHalfCell j) := by
  simp only [hHalfCell, setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (Int.measurable_floor.comp (measurable_const.mul (measurable_hcoord i))) (measurableSet_singleton _)

/-- Horizontal part of a child label. -/
def hLabels (j : Fin (a+1) → ℤ) : Fin a → ℤ := fun i => j i.castSucc

theorem childIndex_preimage_h (j : Fin (a+1) → ℤ) :
    childIndex ⁻¹' {j} = cubeHV ⁻¹' (hHalfCell (hLabels j) ×ˢ halfCell (j (Fin.last a))) := by
  ext v
  simp only [mem_preimage, mem_singleton_iff, mem_prod, hHalfCell, halfCell, mem_setOf_eq, cubeHV, cubeH, cubeV,
    hLabels, toH_apply]
  constructor
  · intro h; subst h; exact ⟨fun i => rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i
    induction i using Fin.lastCases with
    | last => exact h1
    | cast i => exact h0 i

/-- The affine map sending a horizontal half cell onto the unit cube. -/
def hAffine (j : Fin a → ℤ) (x : HSpace a) : HSpace a := toH fun i => 2 * x i - j i
/-- Its inverse. -/
def hAffineInv (j : Fin a → ℤ) (x : HSpace a) : HSpace a := toH fun i => (x i + j i) / 2

theorem measurable_hAffine (j : Fin a → ℤ) : Measurable (hAffine j) :=
  measurable_toH.comp (measurable_pi_lambda _ fun i => (measurable_const.mul (measurable_hcoord i)).sub_const _)
theorem measurable_hAffineInv (j : Fin a → ℤ) : Measurable (hAffineInv j) :=
  measurable_toH.comp (measurable_pi_lambda _ fun i => ((measurable_hcoord i).add_const _).div_const _)

@[simp] theorem hAffineInv_hAffine (j : Fin a → ℤ) (x : HSpace a) : hAffineInv j (hAffine j x) = x := by
  ext i; simp [hAffine, hAffineInv]

theorem hAffineInv_eq (j : Fin a → ℤ) (x : HSpace a) :
    hAffineInv j x = (1/2 : ℝ) • (x + toH fun i => (j i : ℝ)) := by
  ext i; simp [hAffineInv]; ring

theorem dist_hAffineInv (j : Fin a → ℤ) (x y : HSpace a) :
    dist (hAffineInv j x) (hAffineInv j y) = (1/2 : ℝ) * dist x y := by
  rw [hAffineInv_eq, hAffineInv_eq, dist_smul₀, dist_add_right]; norm_num

/-- The family of rescaled half slices over a horizontal half cell. -/
def hHalfSliceKernel (γ : Kernel (HSpace a) ℝ) [IsMarkovKernel γ] (j0 : Fin a → ℤ) (j1 : ℤ) :
    Kernel (HSpace a) ℝ :=
  Kernel.withDensity (((γ.comap (hAffineInv j0) (measurable_hAffineInv j0)).restrict
    (measurableSet_halfCell j1)).map (fun y => 2 * y - j1))
    (fun x _ => (γ (hAffineInv j0 x) (halfCell j1))⁻¹)

theorem hHalfSliceKernel_apply (γ : Kernel (HSpace a) ℝ) [IsMarkovKernel γ] (j0 : Fin a → ℤ) (j1 : ℤ)
    (x : HSpace a) : hHalfSliceKernel γ j0 j1 x = halfSlice (γ (hAffineInv j0 x)) j1 := by
  have mf : Measurable (Function.uncurry fun (x : HSpace a) (_ : ℝ) => (γ (hAffineInv j0 x) (halfCell j1))⁻¹) :=
    ((γ.measurable_coe (measurableSet_halfCell j1)).comp (measurable_hAffineInv j0)).inv.comp measurable_fst
  rw [hHalfSliceKernel, Kernel.withDensity_apply _ mf, Kernel.map_apply _ (measurable_affine j1),
    Kernel.restrict_apply, Kernel.comap_apply, withDensity_const, halfSlice]

instance (γ : Kernel (HSpace a) ℝ) [IsMarkovKernel γ] (j0 : Fin a → ℤ) (j1 : ℤ) :
    IsFiniteKernel (hHalfSliceKernel γ j0 j1) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x => by rw [hHalfSliceKernel_apply]; exact halfSlice_univ_le _ _⟩⟩

/-- Restricting a disintegrated law to a product of half cells and rescaling
both groups of coordinates disintegrates through the rescaled half slices. -/
theorem h_restrict_map_disintegration (μ : Measure (HSpace a)) [IsFiniteMeasure μ] (γ : Kernel (HSpace a) ℝ)
    [IsMarkovKernel γ] (j0 : Fin a → ℤ) (j1 : ℤ) :
    let R := ((μ ⊗ₘ γ).restrict (hHalfCell j0 ×ˢ halfCell j1)).map
      (Prod.map (hAffine j0) (fun y : ℝ => 2 * y - j1))
    R = R.fst ⊗ₘ hHalfSliceKernel γ j0 j1 := by
  intro R
  set A := hHalfCell j0
  set B := halfCell j1
  set f := hAffine j0
  set g := fun y : ℝ => 2 * y - j1
  have mA : MeasurableSet A := measurableSet_hHalfCell j0
  have mB : MeasurableSet B := measurableSet_halfCell j1
  have mf : Measurable f := measurable_hAffine j0
  have mg : Measurable g := measurable_affine j1
  have mΨ : Measurable (Prod.map f g) := mf.prodMap mg
  have inv (x : HSpace a) : hAffineInv j0 (f x) = x := hAffineInv_hAffine j0 x
  have fstR : R.fst = ((μ.restrict A).withDensity (fun x => γ x B)).map f := by
    ext T hT
    rw [Measure.fst_apply hT, Measure.map_apply mΨ (measurable_fst hT),
      Measure.restrict_apply (mΨ (measurable_fst hT)), Measure.map_apply mf hT,
      withDensity_apply _ (mf hT), Measure.restrict_restrict (mf hT),
      Measure.compProd_apply ((mΨ (measurable_fst hT)).inter (mA.prod mB))]
    rw [← lintegral_indicator ((mf hT).inter mA)]
    congr 1; funext x
    by_cases hx : x ∈ f ⁻¹' T ∩ A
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
  have mK := Kernel.measurable_kernel_prodMk_left (κ := hHalfSliceKernel γ j0 j1) hS
  rw [Measure.compProd_apply hS, fstR, lintegral_map mK mf,
    lintegral_withDensity_eq_lintegral_mul _ (γ.measurable_coe mB)
      (show Measurable (fun x => hHalfSliceKernel γ j0 j1 (f x) (Prod.mk (f x) ⁻¹' S)) from mK.comp mf),
    Measure.map_apply mΨ hS, Measure.restrict_apply (mΨ hS), Measure.compProd_apply ((mΨ hS).inter (mA.prod mB)),
    ← lintegral_indicator mA]
  apply lintegral_congr; intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [hHalfSliceKernel_apply, inv, halfSlice_apply _ _ (measurable_prodMk_left hS), ← mul_assoc]
    have sect : Prod.mk x ⁻¹' (Prod.map f g ⁻¹' S ∩ A ×ˢ B) = B ∩ g ⁻¹' (Prod.mk (f x) ⁻¹' S) := by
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

/-- The affine map sending a dyadic child of the cube onto the cube. -/
def hChildAffine (j : Fin (a+1) → ℤ) : HSpace a × ℝ → HSpace a × ℝ :=
  Prod.map (hAffine (hLabels j)) (fun y : ℝ => 2 * y - j (Fin.last a))

theorem measurable_hChildAffine (j : Fin (a+1) → ℤ) : Measurable (hChildAffine j) :=
  (measurable_hAffine _).prodMap (measurable_affine _)

theorem cubeHV_childPoint {v : ObservationCube (a+1)} :
    cubeHV (childPoint v) = hChildAffine (childIndex v) (cubeHV v) := by
  simp only [cubeHV, cubeH, cubeV, childPoint, hChildAffine, Prod.map_apply, hAffine, hLabels, childIndex,
    toH_apply, Prod.mk.injEq]
  refine ⟨?_, by rw [Int.fract]⟩
  congr 1

/-- The magnified law, read in coordinates. -/
theorem h_magnified_pair (η : HLaw a) (y : ObservationCube (a+1))
    (h : η.val (childIndex ⁻¹' {childIndex y}) ≠ 0) :
    (dyadicMagnify (η, y)).1.val.map cubeHV =
      (η.val (childIndex ⁻¹' {childIndex y}))⁻¹ •
        ((η.val.map cubeHV).restrict (hHalfCell (hLabels (childIndex y)) ×ˢ halfCell (childIndex y (Fin.last a)))).map
          (hChildAffine (childIndex y)) := by
  have e : (dyadicMagnify (η, y)).1.val = (η.val (childIndex ⁻¹' {childIndex y}))⁻¹ •
      (η.val.restrict (childIndex ⁻¹' {childIndex y})).map childPoint := by
    simp only [dyadicMagnify]; rw [dif_neg h]
  rw [e]
  set j := childIndex y
  have mD : MeasurableSet (childIndex ⁻¹' {j}) := measurable_childIndex' (measurableSet_singleton j)
  rw [Measure.map_smul, Measure.map_map measurable_cubeHV measurable_childPoint']
  congr 1
  have cong : (cubeHV ∘ childPoint) =ᵐ[η.val.restrict (childIndex ⁻¹' {j})] (hChildAffine j ∘ cubeHV) := by
    filter_upwards [ae_restrict_mem mD] with v hv
    simp only [Function.comp_apply, cubeHV_childPoint]
    rw [show childIndex v = j from hv]
  rw [Measure.map_congr cong, ← Measure.map_map (measurable_hChildAffine j) measurable_cubeHV,
    Measure.restrict_map measurable_cubeHV ((measurableSet_hHalfCell _).prod (measurableSet_halfCell _)),
    ← childIndex_preimage_h]

/-- Slices of a magnified law are the rescaled half slices of the original
law, for almost every horizontal point. -/
theorem h_magnified_slices (η : HLaw a) (y : ObservationCube (a+1))
    (h : η.val (childIndex ⁻¹' {childIndex y}) ≠ 0) :
    ∀ᵐ x ∂hHorizKernel (dyadicMagnify (η, y)).1,
      hSliceKernel ((dyadicMagnify (η, y)).1, x) =
        halfSlice (hSliceKernel (η, hAffineInv (hLabels (childIndex y)) x)) (childIndex y (Fin.last a)) := by
  set j := childIndex y
  set η' := (dyadicMagnify (η, y)).1
  set ρ' := η'.val.map cubeHV
  set R := ((hHorizKernel η ⊗ₘ Kernel.sectR hSliceKernel η).restrict
      (hHalfCell (hLabels j) ×ˢ halfCell (j (Fin.last a)))).map
      (Prod.map (hAffine (hLabels j)) (fun y : ℝ => 2 * y - j (Fin.last a)))
  have dis := h_restrict_map_disintegration (hHorizKernel η) (Kernel.sectR hSliceKernel η) (hLabels j) (j (Fin.last a))
  have eq : ρ' = (η.val (childIndex ⁻¹' {j}))⁻¹ • R := by
    rw [show ρ' = _ from h_magnified_pair η y h, h_disintegration]; rfl
  have fst : ρ'.fst = hHorizKernel η' := by
    rw [hHorizKernel_apply, Measure.fst, Measure.map_map measurable_fst measurable_cubeHV]; rfl
  have one : ρ' = ρ'.fst ⊗ₘ hHalfSliceKernel (Kernel.sectR hSliceKernel η) (hLabels j) (j (Fin.last a)) := by
    rw [eq, Measure.fst, Measure.map_smul, ← Measure.fst, Measure.compProd_smul_left]
    exact congrArg _ dis
  have two : ρ' = ρ'.fst ⊗ₘ Kernel.sectR hSliceKernel η' := by
    rw [fst]; exact h_disintegration η'
  have u1 := eq_condKernel_of_measure_eq_compProd _ one
  have u2 := eq_condKernel_of_measure_eq_compProd _ two
  rw [fst] at u1 u2
  filter_upwards [u1, u2] with x h1 h2
  rw [Kernel.sectR_apply] at h2
  rw [h2, ← h1, hHalfSliceKernel_apply, Kernel.sectR_apply]

theorem hAffineInv_childPoint (v : ObservationCube (a+1)) :
    hAffineInv (hLabels (childIndex v)) (cubeH (childPoint v)) = cubeH v := by
  ext i
  simp only [hAffineInv, cubeH, childPoint, hLabels, childIndex, toH_apply]
  rw [Int.fract]; ring

theorem measurable_hHalfSlice_apply {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun q : (HLaw a × HSpace a) × ℤ => halfSlice (hSliceKernel q.1) q.2 S) := by
  apply measurable_from_prod_countable; intro j
  simp only [halfSlice_apply _ _ hS]
  exact (hSliceKernel.measurable_coe (measurableSet_halfCell j)).inv.mul
    (hSliceKernel.measurable_coe ((measurableSet_halfCell j).inter (measurable_affine j hS)))

/-- Slice data of a pair: the law and the horizontal point. -/
noncomputable def hSliceState (p : HPair a) : HLaw a × HSpace a := (p.1, cubeH p.2)

theorem measurable_hSliceState : Measurable (hSliceState (a := a)) :=
  measurable_fst.prodMk (measurable_cubeH.comp measurable_snd)

theorem measurable_childLabel_h (i : Fin (a+1)) :
    Measurable (fun v : ObservationCube (a+1) => childIndex v i) :=
  (measurable_pi_apply i).comp measurable_childIndex'

/-- Along an adapted law, the slice at the magnified point is the rescaled
half slice at the original point. -/
theorem h_ae_magnified_slice {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    ∀ᵐ p ∂P, hSliceKernel (hSliceState (dyadicMagnify p)) =
      halfSlice (hSliceKernel (hSliceState p)) (childIndex p.2 (Fin.last a)) := by
  let F (p : HPair a) := hSliceKernel (hSliceState (dyadicMagnify p))
  let G (p : HPair a) := halfSlice (hSliceKernel (hSliceState p)) (childIndex p.2 (Fin.last a))
  have mF {S : Set ℝ} (hS : MeasurableSet S) : Measurable (fun p => F p S) := by
    have h1 : Measurable (fun q : HLaw a × HSpace a => hSliceKernel q S) := hSliceKernel.measurable_coe hS
    have h2 : Measurable (fun p : HPair a => hSliceState (dyadicMagnify p)) :=
      measurable_hSliceState.comp (dyadicMagnify_measurable (a+1))
    exact h1.comp h2
  have mG {S : Set ℝ} (hS : MeasurableSet S) : Measurable (fun p => G p S) := by
    have h1 := measurable_hHalfSlice_apply (a := a) hS
    have h2 : Measurable (fun p : HPair a => (hSliceState p, childIndex p.2 (Fin.last a))) :=
      measurable_hSliceState.prodMk ((measurable_childLabel_h _).comp measurable_snd)
    have h3 := h1.comp h2
    simp only [Function.comp_def] at h3
    exact h3
  have set_eq : {p | F p = G p} = (⋂ q : ℚ, {p | F p (Iic (q:ℝ)) = G p (Iic (q:ℝ))}) ∩
      {p | F p univ = G p univ} := by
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
  have cover : (⋃ j : Fin (a+1) → ℤ, childIndex ⁻¹' {j}) = (univ : Set (ObservationCube (a+1))) := by
    ext v; simp
  rw [← Measure.restrict_univ (μ := η.val), ← cover, ae_restrict_iUnion_iff]
  intro j
  by_cases h : η.val (childIndex ⁻¹' {j}) = 0
  · rw [Measure.restrict_eq_zero.2 h]; simp
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero h
  have hy' : childIndex y = j := hy
  subst hy'
  have mD : MeasurableSet (childIndex ⁻¹' {childIndex y}) := measurable_childIndex' (measurableSet_singleton _)
  have good := h_magnified_slices η y h
  rw [hHorizKernel_apply] at good
  have g2 := ae_of_ae_map measurable_cubeH.aemeasurable good
  have e : (dyadicMagnify (η, y)).1.val = (η.val (childIndex ⁻¹' {childIndex y}))⁻¹ •
      (η.val.restrict (childIndex ⁻¹' {childIndex y})).map childPoint := by
    simp only [dyadicMagnify]; rw [dif_neg h]
  rw [e, Measure.ae_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))] at g2
  have g3 := ae_of_ae_map measurable_childPoint'.aemeasurable g2
  filter_upwards [g3, ae_restrict_mem mD] with v hv hD
  have hc : childIndex v = childIndex y := hD
  change hSliceKernel (hSliceState (dyadicMagnify (η, v))) =
    halfSlice (hSliceKernel (η, cubeH v)) (childIndex v (Fin.last a))
  rw [dyadicMagnify_eq_of_childIndex hc]
  simp only [hSliceState]
  rw [hv, ← hc, hAffineInv_childPoint]

/-! ### Realized slice information -/

/-- Realized information of the slice at depth `l`. -/
def hSliceInfo (l : ℕ) (p : HPair a) : ℝ :=
  -Real.log (hSliceKernel (hSliceState p) (dyadicCell l (cubeV p.2))).toReal

theorem measurable_h_slice_cell (l : ℕ) :
    Measurable (fun z : (HLaw a × HSpace a) × ℝ => hSliceKernel z.1 (dyadicCell l z.2)) := by
  have h : Measurable (fun w : (HLaw a × HSpace a) × ℤ => hSliceKernel w.1 (dyadicLabel l ⁻¹' {w.2})) :=
    measurable_from_prod_countable fun n =>
      hSliceKernel.measurable_coe (measurable_dyadicLabel l (measurableSet_singleton n))
  exact h.comp (measurable_fst.prodMk ((measurable_dyadicLabel l).comp measurable_snd))

theorem measurable_hSliceInfo (l : ℕ) : Measurable (hSliceInfo (a := a) l) := by
  have h : Measurable (fun p : HPair a => hSliceKernel (hSliceState p) (dyadicCell l (cubeV p.2))) :=
    (measurable_h_slice_cell l).comp (measurable_hSliceState.prodMk (measurable_cubeV.comp measurable_snd))
  exact (Real.measurable_log.comp h.ennreal_toReal).neg

theorem hSliceInfo_nonneg (l : ℕ) (p : HPair a) : 0 ≤ hSliceInfo l p :=
  neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using prob_le_one (μ := hSliceKernel (hSliceState p)))))

/-- The joint law of the slice data and the height of the point. -/
theorem h_slice_joint {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    P.map (fun p => (hSliceState p, cubeV p.2)) = P.map hSliceState ⊗ₘ hSliceKernel := by
  have mf : Measurable (fun p : HPair a => (hSliceState p, cubeV p.2)) :=
    measurable_hSliceState.prodMk (measurable_cubeV.comp measurable_snd)
  ext S hS
  rw [Measure.map_apply mf hS, Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_hSliceState]
  conv_lhs => rw [ad.disintegrate]
  rw [Measure.compProd_apply (mf hS)]
  conv_rhs => rw [ad.disintegrate]
  rw [Measure.lintegral_compProd (show Measurable (fun p : HPair a =>
    hSliceKernel (hSliceState p) (Prod.mk (hSliceState p) ⁻¹' S)) from
    (Kernel.measurable_kernel_prodMk_left hS).comp measurable_hSliceState)]
  apply lintegral_congr; intro η
  change η.val _ = ∫⁻ v, hSliceKernel (η, cubeH v) (Prod.mk (η, cubeH v) ⁻¹' S) ∂η.val
  let f (x : HSpace a) := hSliceKernel (η, x) (Prod.mk (η, x) ⁻¹' S)
  have mfx : Measurable f := (Kernel.measurable_kernel_prodMk_left hS).comp measurable_prodMk_left
  have mS : MeasurableSet {z : HSpace a × ℝ | ((η, z.1), z.2) ∈ S} :=
    (measurable_prodMk_left.prodMap measurable_id) hS
  have R : ∫⁻ v, hSliceKernel (η, cubeH v) (Prod.mk (η, cubeH v) ⁻¹' S) ∂η.val = ∫⁻ x, f x ∂hHorizKernel η := by
    rw [hHorizKernel_apply, lintegral_map mfx measurable_cubeH]
  have L : η.val (Prod.mk η ⁻¹' ((fun p : HPair a => (hSliceState p, cubeV p.2)) ⁻¹' S)) =
      ∫⁻ x, f x ∂hHorizKernel η := by
    have pre : Prod.mk η ⁻¹' ((fun p : HPair a => (hSliceState p, cubeV p.2)) ⁻¹' S) =
        cubeHV ⁻¹' {z : HSpace a × ℝ | ((η, z.1), z.2) ∈ S} := rfl
    rw [pre, ← Measure.map_apply measurable_cubeHV mS, h_disintegration, Measure.compProd_apply mS]
    rfl
  rw [L, R]

/-- Positive slice mass of every realized dyadic interval. -/
theorem h_ae_slice_cell_pos {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    ∀ᵐ p ∂P, ∀ l, 0 < hSliceKernel (hSliceState p) (dyadicCell l (cubeV p.2)) := by
  have mf : Measurable (fun p : HPair a => (hSliceState p, cubeV p.2)) :=
    measurable_hSliceState.prodMk (measurable_cubeV.comp measurable_snd)
  have mset : MeasurableSet {z : (HLaw a × HSpace a) × ℝ | ∀ l, 0 < hSliceKernel z.1 (dyadicCell l z.2)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const (measurable_h_slice_cell l)
  have each (q : HLaw a × HSpace a) : ∀ᵐ y ∂hSliceKernel q, ∀ l, 0 < hSliceKernel q (dyadicCell l y) := by
    rw [ae_all_iff]; intro l
    have null : hSliceKernel q (⋃ n ∈ {n : ℤ | hSliceKernel q (dyadicLabel l ⁻¹' {n}) = 0},
        dyadicLabel l ⁻¹' {n}) = 0 :=
      (measure_biUnion_null_iff (to_countable _)).2 fun n hn => hn
    filter_upwards [measure_zero_iff_ae_nmem.1 null] with y hy
    apply pos_iff_ne_zero.2; intro h0
    exact hy (mem_biUnion (x := dyadicLabel l y) h0 rfl)
  have H := Measure.ae_compProd_of_ae_ae (μ := P.map hSliceState) mset (Eventually.of_forall each)
  rw [← h_slice_joint ad, ae_map_iff mf.aemeasurable mset] at H
  exact H

/-- The realized slice information is an additive cocycle for magnification. -/
theorem h_ae_sliceInfo_succ {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) (l : ℕ) :
    ∀ᵐ p ∂P, hSliceInfo (l + 1) p = hSliceInfo 1 p + hSliceInfo l (dyadicMagnify p) := by
  filter_upwards [h_ae_magnified_slice ad, h_ae_slice_cell_pos ad] with p hs hpos
  set γ := hSliceKernel (hSliceState p)
  set y := cubeV p.2
  have hj : childIndex p.2 (Fin.last a) = ⌊2 * y⌋ := rfl
  have hy : cubeV (dyadicMagnify p).2 = 2 * y - ⌊2 * y⌋ := by
    simp only [dyadicMagnify, cubeV, childPoint, y]; rw [Int.fract]
  have mass : hSliceKernel (hSliceState (dyadicMagnify p)) (dyadicCell l (cubeV (dyadicMagnify p).2)) =
      (γ (dyadicCell 1 y))⁻¹ * γ (dyadicCell (l + 1) y) := by
    rw [hs, hy, hj, halfSlice_apply _ _ (measurableSet_dyadicCell _ _), dyadicCell_succ l y, dyadicCell_one]
  have p1 := hpos 1
  have pl := hpos (l + 1)
  have t1 : (γ (dyadicCell 1 y)).toReal ≠ 0 := (ENNReal.toReal_pos p1.ne' (measure_ne_top _ _)).ne'
  have tl : (γ (dyadicCell (l + 1) y)).toReal ≠ 0 := (ENNReal.toReal_pos pl.ne' (measure_ne_top _ _)).ne'
  simp only [hSliceInfo]
  rw [mass, ENNReal.toReal_mul, ENNReal.toReal_inv, Real.log_mul (inv_ne_zero t1) tl, Real.log_inv]
  ring

/-- Slices of an adapted law live on the unit interval. -/
theorem h_ae_slice_unit {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    ∀ᵐ q ∂P.map hSliceState, hSliceKernel q (Icc 0 1)ᶜ = 0 := by
  have mf : Measurable (fun p : HPair a => (hSliceState p, cubeV p.2)) :=
    measurable_hSliceState.prodMk (measurable_cubeV.comp measurable_snd)
  have mS : MeasurableSet {z : (HLaw a × HSpace a) × ℝ | z.2 ∈ (Icc (0:ℝ) 1)ᶜ} :=
    measurable_snd measurableSet_Icc.compl
  have zero : (P.map hSliceState ⊗ₘ hSliceKernel) {z | z.2 ∈ (Icc (0:ℝ) 1)ᶜ} = 0 := by
    rw [← h_slice_joint ad, Measure.map_apply mf mS]
    convert measure_empty (μ := P)
    ext p
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_not]
    exact (p.2 (Fin.last a)).2
  rw [Measure.compProd_apply mS] at zero
  exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left mS)).1 zero

theorem integrable_hSliceInfo {P : Measure (HPair a)} [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) (l : ℕ) :
    Integrable (hSliceInfo l) P := by
  refine ⟨(measurable_hSliceInfo l).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hSliceInfo_nonneg l))]
  let F (z : (HLaw a × HSpace a) × ℝ) := ENNReal.ofReal (-Real.log (hSliceKernel z.1 (dyadicCell l z.2)).toReal)
  have mF : Measurable F := ENNReal.measurable_ofReal.comp
    ((Real.measurable_log.comp (measurable_h_slice_cell l).ennreal_toReal).neg)
  have mf : Measurable (fun p : HPair a => (hSliceState p, cubeV p.2)) :=
    measurable_hSliceState.prodMk (measurable_cubeV.comp measurable_snd)
  have eq : ∫⁻ p, ENNReal.ofReal (hSliceInfo l p) ∂P = ∫⁻ z, F z ∂(P.map hSliceState ⊗ₘ hSliceKernel) := by
    rw [← h_slice_joint ad, lintegral_map mF mf]; rfl
  rw [eq, Measure.lintegral_compProd mF]
  calc ∫⁻ q, ∫⁻ y, F (q, y) ∂hSliceKernel q ∂P.map hSliceState ≤
        ∫⁻ _, (2 ^ l + 1 : ℝ≥0∞) ∂P.map hSliceState := by
        apply lintegral_mono_ae
        filter_upwards [h_ae_slice_unit ad] with q hq
        exact lintegral_cell_info_le _ hq l
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

/-- Mean realized slice information is linear in the depth. -/
theorem h_cp_mean_sliceInfo {P : Measure (HPair a)} (cp : DyadicCP P) (l : ℕ) :
    ∫ p, hSliceInfo (l + 1) p ∂P = (l + 1) * ∫ p, hSliceInfo 1 p ∂P := by
  letI := cp.1
  induction l with
  | zero => simp
  | succ l ih =>
    have pres := cp.2.2
    have ig : Integrable (fun p => hSliceInfo (l + 1) (dyadicMagnify p)) P :=
      (pres.integrable_comp (measurable_hSliceInfo (l + 1)).aestronglyMeasurable).2
        (integrable_hSliceInfo cp.2.1 (l + 1))
    rw [integral_congr_ae (h_ae_sliceInfo_succ cp.2.1 (l + 1)), integral_add (integrable_hSliceInfo cp.2.1 1) ig]
    have inv : ∫ p, hSliceInfo (l + 1) (dyadicMagnify p) ∂P = ∫ p, hSliceInfo (l + 1) p ∂P := by
      rw [← integral_map pres.measurable.aemeasurable (measurable_hSliceInfo (l + 1)).aestronglyMeasurable,
        pres.map_eq]
    rw [inv, ih]; push_cast; ring

end Takagi
