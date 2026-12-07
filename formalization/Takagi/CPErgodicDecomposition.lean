import Takagi.ErgodicMarkLift
import Takagi.ErgodicDecomposition

/-! # Ergodic decomposition of dyadic CP distributions

This file proves `PlanarCPErgodicDecomposition`, previously an explicit
hypothesis of the planar results. The decomposition is the conditional law
given the invariant σ-algebra of dyadic magnification
(`Takagi.ErgodicDecomposition`). Its components are ergodic in general. The
CP-specific point is that they are again adapted.

For an adapted magnification-invariant law, the slice of a strictly
invariant set over almost every displayed measure has relative mass in
every dyadic cell equal to its total mass. This is proved level by level
from the exact identities of one magnification step, without martingale
convergence. Consequently a strictly invariant set is, up to null sets,
determined by the displayed measure, and resampling the point commutes
with conditioning on invariant sets. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb weakLawNonempty

/-! ### Dyadic label cells -/

section Cells
variable {d : ℕ}

theorem measurable_childIndex' : Measurable (childIndex (d := d)) :=
  measurable_pi_lambda _ fun i => Int.measurable_floor.comp
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)))

theorem measurable_childPoint' : Measurable (childPoint (d := d)) :=
  measurable_pi_lambda _ fun i => (measurable_fract.comp
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)))).subtype_mk

/-- The first `n` dyadic child labels of a point. -/
def childLabels (n : ℕ) (y : ObservationCube d) : Fin n → Fin d → ℤ :=
  fun k => childIndex (childPoint^[k] y)

theorem measurable_childLabels (n : ℕ) : Measurable (childLabels (d := d) n) :=
  measurable_pi_lambda _ fun k => measurable_childIndex'.comp (measurable_childPoint'.iterate k)

/-- Points whose first `n` dyadic child labels are prescribed. -/
def labelCell (n : ℕ) (c : Fin n → Fin d → ℤ) : Set (ObservationCube d) :=
  {y | ∀ k : Fin n, childIndex (childPoint^[k] y) = c k}

theorem labelCell_eq_preimage (n : ℕ) (c : Fin n → Fin d → ℤ) :
    labelCell n c = childLabels n ⁻¹' {c} := by
  ext y
  simp only [labelCell, childLabels, mem_setOf_eq, mem_preimage, mem_singleton_iff, funext_iff]

theorem measurableSet_labelCell (n : ℕ) (c : Fin n → Fin d → ℤ) : MeasurableSet (labelCell n c) := by
  rw [labelCell_eq_preimage]
  exact measurable_childLabels n (measurableSet_singleton c)

theorem labelCell_zero (c : Fin 0 → Fin d → ℤ) : labelCell 0 c = univ := by
  ext y; simp [labelCell]

theorem labelCell_succ (n : ℕ) (c : Fin (n+1) → Fin d → ℤ) :
    labelCell (n+1) c = childIndex ⁻¹' {c 0} ∩ childPoint ⁻¹' labelCell n (Fin.tail c) := by
  ext y
  simp only [labelCell, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
    Fin.forall_fin_succ, Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ,
    Function.iterate_succ_apply, Fin.tail]

theorem isPiSystem_labelCells : IsPiSystem (⋃ n, range (labelCell (d := d) n)) := by
  intro s hs t ht hst
  simp only [mem_iUnion, mem_range] at hs ht ⊢
  obtain ⟨m, c, rfl⟩ := hs
  obtain ⟨n, c', rfl⟩ := ht
  obtain ⟨y, hy, hy'⟩ := hst
  rcases le_total m n with hmn | hnm
  · refine ⟨n, c', ?_⟩
    ext z
    refine ⟨fun hz => ⟨fun k => ?_, hz⟩, fun hz => hz.2⟩
    have e1 : childIndex (childPoint^[k] y) = c k := hy k
    have e2 : childIndex (childPoint^[k] y) = c' ⟨k, lt_of_lt_of_le k.2 hmn⟩ :=
      hy' ⟨k, lt_of_lt_of_le k.2 hmn⟩
    have e3 : childIndex (childPoint^[k] z) = c' ⟨k, lt_of_lt_of_le k.2 hmn⟩ :=
      hz ⟨k, lt_of_lt_of_le k.2 hmn⟩
    rw [e3, ← e2, e1]
  · refine ⟨m, c, ?_⟩
    ext z
    refine ⟨fun hz => ⟨hz, fun k => ?_⟩, fun hz => hz.1⟩
    have e1 : childIndex (childPoint^[k] y) = c' k := hy' k
    have e2 : childIndex (childPoint^[k] y) = c ⟨k, lt_of_lt_of_le k.2 hnm⟩ :=
      hy ⟨k, lt_of_lt_of_le k.2 hnm⟩
    have e3 : childIndex (childPoint^[k] z) = c ⟨k, lt_of_lt_of_le k.2 hnm⟩ :=
      hz ⟨k, lt_of_lt_of_le k.2 hnm⟩
    rw [e3, ← e2, e1]

/-- One digit of the binary expansion: a coordinate is half its child label
plus half its rescaled child coordinate. -/
theorem coord_eq_child (z : ObservationCube d) (i : Fin d) :
    (z i : ℝ) = (childIndex z i : ℝ) / 2 + (childPoint z i : ℝ) / 2 := by
  have := Int.floor_add_fract (2 * (z i : ℝ))
  simp only [childIndex, childPoint]
  linarith

theorem coord_eq_partialSum (y : ObservationCube d) (i : Fin d) (n : ℕ) :
    (y i : ℝ) = ∑ k ∈ Finset.range n, (childIndex (childPoint^[k] y) i : ℝ) / 2^(k+1) +
      (childPoint^[n] y i : ℝ) / 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, Function.iterate_succ_apply',
      coord_eq_child (childPoint^[n] y) i, pow_succ]
    field_simp
    ring

/-- The label cells generate the Borel σ-algebra of the cube. -/
theorem generateFrom_labelCells :
    MeasurableSpace.generateFrom (⋃ n, range (labelCell (d := d) n)) =
      (inferInstance : MeasurableSpace (ObservationCube d)) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    simp only [mem_iUnion, mem_range] at hs
    obtain ⟨n, c, rfl⟩ := hs
    exact measurableSet_labelCell n c
  · set G := MeasurableSpace.generateFrom (⋃ n, range (labelCell (d := d) n)) with hG
    have mlab (n : ℕ) : Measurable[G] (childLabels (d := d) n) := by
      refine @measurable_to_countable' (Fin n → Fin d → ℤ) (ObservationCube d) _ _ G
        (childLabels n) ?_
      intro c
      rw [← labelCell_eq_preimage]
      exact MeasurableSpace.measurableSet_generateFrom (mem_iUnion.2 ⟨n, mem_range_self c⟩)
    have mdig (k : ℕ) (i : Fin d) :
        Measurable[G] (fun y : ObservationCube d => (childIndex (childPoint^[k] y) i : ℝ)) := by
      have e : (fun y : ObservationCube d => (childIndex (childPoint^[k] y) i : ℝ)) =
          (fun c : Fin (k+1) → Fin d → ℤ => (c (Fin.last k) i : ℝ)) ∘ childLabels (k+1) := by
        funext y; simp [childLabels, Fin.val_last]
      rw [e]
      exact (measurable_of_countable _).comp (mlab (k+1))
    have coord (i : Fin d) : Measurable[G] (fun y : ObservationCube d => (y i : ℝ)) := by
      let S (n : ℕ) (y : ObservationCube d) : ℝ :=
        ∑ k ∈ Finset.range n, (childIndex (childPoint^[k] y) i : ℝ) / 2^(k+1)
      have mS (n : ℕ) : Measurable[G] (S n) :=
        Finset.measurable_sum _ fun k _ => (mdig k i).div_const _
      have lim : Tendsto S atTop (𝓝 fun y => (y i : ℝ)) := by
        rw [tendsto_pi_nhds]
        intro y
        have rem : Tendsto (fun n : ℕ => (childPoint^[n] y i : ℝ) / 2^n) atTop (𝓝 0) := by
          have up : Tendsto (fun n : ℕ => (1:ℝ) / 2^n) atTop (𝓝 0) := by
            simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
          refine squeeze_zero (fun n => div_nonneg (childPoint^[n] y i).2.1 (by positivity))
            (fun n => div_le_div_of_nonneg_right (childPoint^[n] y i).2.2 (by positivity)) up
        have := (tendsto_const_nhds (x := (y i : ℝ))).sub rem
        rw [sub_zero] at this
        refine this.congr fun n => ?_
        have e := coord_eq_partialSum y i n
        simp only [S]
        linarith
      exact @measurable_of_tendsto_metrizable (ObservationCube d) ℝ G _ _ _ _ S _ mS lim
    show MeasurableSpace.pi ≤ G
    refine iSup_le fun i => ?_
    show MeasurableSpace.comap (fun b : ObservationCube d => b i)
      (MeasurableSpace.comap Subtype.val Real.measurableSpace) ≤ G
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.1 (coord i)

end Cells

/-! ### One step of dyadic magnification -/

section Magnify
variable {d : ℕ}

theorem dyadicMagnify_fst_congr {η : ProbabilityMeasure (ObservationCube d)}
    {y y' : ObservationCube d} (h : childIndex y = childIndex y') :
    (dyadicMagnify (η, y)).1 = (dyadicMagnify (η, y')).1 := by
  simp only [dyadicMagnify, h]

theorem dyadicMagnify_eq_of_childIndex {η : ProbabilityMeasure (ObservationCube d)}
    {y z : ObservationCube d} (h : childIndex z = childIndex y) :
    dyadicMagnify (η, z) = ((dyadicMagnify (η, y)).1, childPoint z) :=
  Prod.ext (dyadicMagnify_fst_congr h) rfl

/-- Mass of a child cell intersected with a pulled-back set. -/
theorem cell_mass {η : ProbabilityMeasure (ObservationCube d)} {y : ObservationCube d}
    (h : η.val (childIndex ⁻¹' {childIndex y}) ≠ 0) {S : Set (ObservationCube d)}
    (hS : MeasurableSet S) :
    η.val (childIndex ⁻¹' {childIndex y} ∩ childPoint ⁻¹' S) =
      η.val (childIndex ⁻¹' {childIndex y}) * (dyadicMagnify (η, y)).1.val S := by
  have apply : (dyadicMagnify (η, y)).1.val S =
      (η.val (childIndex ⁻¹' {childIndex y}))⁻¹ *
        η.val (childIndex ⁻¹' {childIndex y} ∩ childPoint ⁻¹' S) := by
    simp only [dyadicMagnify, dif_neg h]
    rw [Measure.smul_apply, Measure.map_apply measurable_childPoint' hS,
      Measure.restrict_apply (measurable_childPoint' hS), smul_eq_mul, inter_comm]
  rw [apply, ← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_mul]

variable {A : Set (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}

/-- On a child cell, the slice of a strictly invariant set is the pullback of
the slice over the magnified measure. -/
theorem slice_inter_cell (hTA : dyadicMagnify ⁻¹' A = A) (η : ProbabilityMeasure (ObservationCube d))
    (y : ObservationCube d) :
    Prod.mk η ⁻¹' A ∩ childIndex ⁻¹' {childIndex y} =
      childIndex ⁻¹' {childIndex y} ∩ childPoint ⁻¹' (Prod.mk (dyadicMagnify (η, y)).1 ⁻¹' A) := by
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hz, hc⟩
    refine ⟨hc, ?_⟩
    have : (η, z) ∈ dyadicMagnify ⁻¹' A := by rw [hTA]; exact hz
    rw [mem_preimage, dyadicMagnify_eq_of_childIndex hc] at this
    exact this
  · rintro ⟨hc, hz⟩
    refine ⟨?_, hc⟩
    have : (η, z) ∈ dyadicMagnify ⁻¹' A := by
      rw [mem_preimage, dyadicMagnify_eq_of_childIndex hc]; exact hz
    rw [hTA] at this
    exact this

/-- Mass of the slice of a set over the displayed measure. -/
noncomputable def sliceMass (A : Set (ProbabilityMeasure (ObservationCube d) × ObservationCube d))
    (η : ProbabilityMeasure (ObservationCube d)) : ℝ≥0∞ :=
  η.val (Prod.mk η ⁻¹' A)

theorem measurable_sliceMass (hA : MeasurableSet A) : Measurable (sliceMass A) :=
  Kernel.measurable_kernel_prodMk_left (κ := resampleLaw) hA

theorem sliceMass_le_one (η : ProbabilityMeasure (ObservationCube d)) : sliceMass A η ≤ 1 :=
  prob_le_one

/-- The magnified slice masses average to the slice mass. -/
theorem lintegral_sliceMass_magnify (hA : MeasurableSet A) (hTA : dyadicMagnify ⁻¹' A = A)
    (η : ProbabilityMeasure (ObservationCube d)) :
    ∫⁻ y, sliceMass A (dyadicMagnify (η, y)).1 ∂η.val = sliceMass A η := by
  have cover : (⋃ c : Fin d → ℤ, childIndex ⁻¹' {c}) = (univ : Set (ObservationCube d)) := by
    ext y; simp
  have disj : Pairwise fun a b : Fin d → ℤ =>
      Disjoint (childIndex (d := d) ⁻¹' {a}) (childIndex (d := d) ⁻¹' {b}) :=
    fun a b hab => Disjoint.preimage _ (disjoint_singleton.2 hab)
  have meas (c : Fin d → ℤ) : MeasurableSet (childIndex (d := d) ⁻¹' {c}) :=
    measurable_childIndex' (measurableSet_singleton c)
  have mslice : MeasurableSet (Prod.mk η ⁻¹' A) := measurable_prodMk_left hA
  have rhs : sliceMass A η = ∑' c : Fin d → ℤ, η.val (Prod.mk η ⁻¹' A ∩ childIndex ⁻¹' {c}) := by
    rw [← measure_iUnion (fun a b hab => (disj hab).mono inter_subset_right inter_subset_right)
      (fun c => mslice.inter (meas c)), ← inter_iUnion, cover, inter_univ]
    rfl
  rw [← setLIntegral_univ, ← cover, lintegral_iUnion meas disj, rhs]
  congr 1
  funext c
  by_cases h : η.val (childIndex ⁻¹' {c}) = 0
  · rw [setLIntegral_measure_zero _ _ h, measure_mono_null inter_subset_right h]
  · obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero h
    have hy' : childIndex y = c := hy
    have const : ∫⁻ z in childIndex ⁻¹' {c}, sliceMass A (dyadicMagnify (η, z)).1 ∂η.val =
        ∫⁻ z in childIndex ⁻¹' {c}, sliceMass A (dyadicMagnify (η, y)).1 ∂η.val :=
      setLIntegral_congr_fun (meas c) (Eventually.of_forall fun z hz => by
        rw [dyadicMagnify_fst_congr (η := η) (show childIndex z = childIndex y from
          (show childIndex z = c from hz).trans hy'.symm)])
    rw [const, setLIntegral_const, ← hy', slice_inter_cell hTA η y,
      cell_mass (by rwa [hy']) (measurable_prodMk_left hA), mul_comm]
    rfl

end Magnify

/-! ### Slices of invariant sets under an adapted invariant law -/

section Slices
variable {d : ℕ} {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}
  {A : Set (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}

/-- The slice mass of a strictly invariant set is almost surely unchanged by magnification. -/
theorem ae_sliceMass_magnify (hP : DyadicCP P) (hA : MeasurableSet A)
    (hTA : dyadicMagnify ⁻¹' A = A) :
    ∀ᵐ p ∂P, sliceMass A (dyadicMagnify p).1 = sliceMass A p.1 := by
  letI := hP.1
  have mT := dyadicMagnify_measurable d
  let F (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d) : ℝ :=
    (sliceMass A p.1).toReal
  have mF : Measurable F := (measurable_sliceMass hA).ennreal_toReal.comp measurable_fst
  have F01 (p) : 0 ≤ F p ∧ F p ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using sliceMass_le_one p.1)⟩
  have bdd {g : (ProbabilityMeasure (ObservationCube d) × ObservationCube d) → ℝ}
      (mg : Measurable g) (hg : ∀ p, |g p| ≤ 1) : Integrable g P :=
    (integrable_const (1:ℝ)).mono' mg.aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hg p)
  have absF (p) : |F p| ≤ 1 := abs_le.2 ⟨by linarith [(F01 p).1], (F01 p).2⟩
  -- the second moments agree by invariance
  have second : ∫ p, F (dyadicMagnify p) ^ 2 ∂P = ∫ p, F p ^ 2 ∂P := by
    rw [← integral_map hP.2.2.aemeasurable (mF.pow_const 2).aestronglyMeasurable, hP.2.2.map_eq]
  -- the cross moment equals the second moment by the averaging identity
  have dis := hP.2.1.disintegrate
  have cross : ∫ p, F p * F (dyadicMagnify p) ∂P = ∫ p, F p ^ 2 ∂P := by
    have i1 : Integrable (fun p => F p * F (dyadicMagnify p)) (P.fst ⊗ₘ resampleLaw) := by
      rw [← dis]
      exact bdd (mF.mul (mF.comp mT)) fun p => by
        rw [abs_mul]; exact mul_le_one₀ (absF p) (abs_nonneg _) (absF _)
    have i2 : Integrable (fun p => F p ^ 2) (P.fst ⊗ₘ resampleLaw) := by
      rw [← dis]
      exact bdd (mF.pow_const 2) fun p => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (absF p)
    rw [dis, Measure.integral_compProd i1, Measure.integral_compProd i2]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro η
    simp only [F]
    rw [integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul]
    change (sliceMass A η).toReal * ∫ y, (sliceMass A (dyadicMagnify (η, y)).1).toReal ∂η.val = _
    have mfy : Measurable fun y : ObservationCube d => sliceMass A (dyadicMagnify (η, y)).1 :=
      (measurable_sliceMass hA).comp (measurable_fst.comp (mT.comp measurable_prodMk_left))
    rw [integral_toReal mfy.aemeasurable
      (Eventually.of_forall fun y => (sliceMass_le_one _).trans_lt ENNReal.one_lt_top),
      lintegral_sliceMass_magnify hA hTA η, ← pow_two]
  -- hence the square of the difference integrates to zero
  have iG : Integrable (fun p => F (dyadicMagnify p) ^ 2) P :=
    bdd ((mF.comp mT).pow_const 2) fun p => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (absF _)
  have iF : Integrable (fun p => F p ^ 2) P :=
    bdd (mF.pow_const 2) fun p => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (absF p)
  have iFG : Integrable (fun p => F p * F (dyadicMagnify p)) P :=
    bdd (mF.mul (mF.comp mT)) fun p => by rw [abs_mul]; exact mul_le_one₀ (absF p) (abs_nonneg _) (absF _)
  have iGF : Integrable (fun p => F (dyadicMagnify p) ^ 2 + F p ^ 2) P := iG.add iF
  have iFG2 : Integrable (fun p => 2 * (F p * F (dyadicMagnify p))) P := iFG.const_mul 2
  have zero : ∫ p, (F (dyadicMagnify p) - F p) ^ 2 ∂P = 0 := by
    have expand : (fun p => (F (dyadicMagnify p) - F p) ^ 2) =
        fun p => F (dyadicMagnify p) ^ 2 + F p ^ 2 - 2 * (F p * F (dyadicMagnify p)) := by
      funext p; ring
    rw [expand, integral_sub iGF iFG2, integral_add iG iF, integral_const_mul, second, cross]
    ring
  have iD : Integrable (fun p => (F (dyadicMagnify p) - F p) ^ 2) P := by
    refine (iGF.sub iFG2).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply]
    ring
  have ae0 := (integral_eq_zero_iff_of_nonneg
    (fun p => sq_nonneg (F (dyadicMagnify p) - F p)) iD).1 zero
  filter_upwards [ae0] with p hp
  have : F (dyadicMagnify p) = F p := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hp
    linarith [sub_eq_zero.1 this]
  exact (ENNReal.toReal_eq_toReal_iff' ((sliceMass_le_one _).trans_lt ENNReal.one_lt_top).ne
    ((sliceMass_le_one _).trans_lt ENNReal.one_lt_top).ne).1 this

/-- In every dyadic label cell, the slice of a strictly invariant set has
relative mass equal to its total mass, for almost every displayed measure. -/
theorem ae_sliceMass_cells (hP : DyadicCP P) (hA : MeasurableSet A)
    (hTA : dyadicMagnify ⁻¹' A = A) (n : ℕ) :
    ∀ᵐ η ∂P.fst, ∀ c : Fin n → Fin d → ℤ,
      η.val (Prod.mk η ⁻¹' A ∩ labelCell n c) = sliceMass A η * η.val (labelCell n c) := by
  letI := hP.1
  induction n with
  | zero =>
    apply Eventually.of_forall
    intro η c
    simp [labelCell_zero, sliceMass]
  | succ n ih =>
    have step := ae_sliceMass_magnify hP hA hTA
    have ih' : ∀ᵐ p ∂P, ∀ c : Fin n → Fin d → ℤ,
        (dyadicMagnify p).1.val (Prod.mk (dyadicMagnify p).1 ⁻¹' A ∩ labelCell n c) =
          sliceMass A (dyadicMagnify p).1 * (dyadicMagnify p).1.val (labelCell n c) :=
      hP.2.2.quasiMeasurePreserving.ae (ae_of_ae_map measurable_fst.aemeasurable ih)
    have both : ∀ᵐ p ∂(P.fst ⊗ₘ resampleLaw), (∀ c : Fin n → Fin d → ℤ,
        (dyadicMagnify p).1.val (Prod.mk (dyadicMagnify p).1 ⁻¹' A ∩ labelCell n c) =
          sliceMass A (dyadicMagnify p).1 * (dyadicMagnify p).1.val (labelCell n c)) ∧
        sliceMass A (dyadicMagnify p).1 = sliceMass A p.1 := by
      rw [← hP.2.1.disintegrate]; exact ih'.and step
    filter_upwards [Measure.ae_ae_of_ae_compProd both] with η hη c
    rw [labelCell_succ]
    by_cases h0 : η.val (childIndex ⁻¹' {c 0}) = 0
    · rw [measure_mono_null (inter_subset_right.trans inter_subset_left) h0,
        measure_mono_null inter_subset_left h0, mul_zero]
    · obtain ⟨y, hyD, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h0 (ae_restrict_of_ae hη)
      have hyc : childIndex y = c 0 := hyD
      rw [← hyc] at h0 ⊢
      set ξ := (dyadicMagnify (η, y)).1
      have hy2 : sliceMass A ξ = sliceMass A η := hy.2
      have mcell := measurableSet_labelCell n (Fin.tail c)
      have mslice : MeasurableSet (Prod.mk ξ ⁻¹' A) := measurable_prodMk_left hA
      calc η.val (Prod.mk η ⁻¹' A ∩ (childIndex ⁻¹' {childIndex y} ∩
              childPoint ⁻¹' labelCell n (Fin.tail c)))
          = η.val (childIndex ⁻¹' {childIndex y} ∩
              childPoint ⁻¹' (Prod.mk ξ ⁻¹' A ∩ labelCell n (Fin.tail c))) := by
            rw [← inter_assoc, slice_inter_cell hTA, inter_assoc, preimage_inter]
        _ = η.val (childIndex ⁻¹' {childIndex y}) *
              ξ.val (Prod.mk ξ ⁻¹' A ∩ labelCell n (Fin.tail c)) :=
            cell_mass h0 (mslice.inter mcell)
        _ = η.val (childIndex ⁻¹' {childIndex y}) *
              (sliceMass A ξ * ξ.val (labelCell n (Fin.tail c))) := by
            rw [hy.1 (Fin.tail c)]
        _ = sliceMass A η * (η.val (childIndex ⁻¹' {childIndex y}) *
              ξ.val (labelCell n (Fin.tail c))) := by
            rw [hy2]; ring
        _ = sliceMass A η * η.val (childIndex ⁻¹' {childIndex y} ∩
              childPoint ⁻¹' labelCell n (Fin.tail c)) := by
            rw [cell_mass h0 mcell]

/-- The slice of a strictly invariant set is, for almost every displayed
measure, null or of full measure, and its restriction is proportional. -/
theorem ae_restrict_slice (hP : DyadicCP P) (hA : MeasurableSet A)
    (hTA : dyadicMagnify ⁻¹' A = A) :
    ∀ᵐ η ∂P.fst, η.val.restrict (Prod.mk η ⁻¹' A) = sliceMass A η • η.val := by
  filter_upwards [ae_all_iff.2 (ae_sliceMass_cells hP hA hTA)] with η hη
  apply ext_of_generate_finite _ generateFrom_labelCells.symm isPiSystem_labelCells
  · intro s hs
    simp only [mem_iUnion, mem_range] at hs
    obtain ⟨n, c, rfl⟩ := hs
    rw [Measure.restrict_apply (measurableSet_labelCell n c), Measure.smul_apply, smul_eq_mul,
      inter_comm, hη n c]
  · simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rfl

/-- Resampling the point does not change integrals over strictly invariant sets. -/
theorem setIntegral_resample (hP : DyadicCP P) (hA : MeasurableSet A)
    (hTA : dyadicMagnify ⁻¹' A = A)
    (f : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ)) :
    ∫ p in A, f p ∂P = ∫ p in A, (∫ y, f (p.1, y) ∂p.1.val) ∂P := by
  letI := hP.1
  let R (η : ProbabilityMeasure (ObservationCube d)) : ℝ := ∫ y, f (η, y) ∂η.val
  have mR : Measurable R :=
    f.continuous.stronglyMeasurable.integral_kernel_prod_right'
      (κ := resampleLaw (X := ObservationCube d)) |>.measurable
  have bR (η) : ‖R η‖ ≤ ‖f‖ :=
    (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => f.norm_coe_le_norm (η, y))).trans
      (by simp)
  have restrict := ae_restrict_slice hP hA hTA
  rw [← integral_indicator hA, ← integral_indicator hA, hP.2.1.disintegrate]
  have i1 : Integrable (A.indicator fun p => f p) (P.fst ⊗ₘ resampleLaw) :=
    (cm_integrable f _).indicator hA
  have i2 : Integrable (A.indicator fun p => R p.1) (P.fst ⊗ₘ resampleLaw) :=
    ((integrable_const ‖f‖).mono' (mR.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => bR p.1)).indicator hA
  rw [Measure.integral_compProd i1, Measure.integral_compProd i2]
  apply integral_congr_ae
  filter_upwards [restrict] with η hη
  have slice (g : ProbabilityMeasure (ObservationCube d) × ObservationCube d → ℝ) (y) :
      A.indicator g (η, y) = (Prod.mk η ⁻¹' A).indicator (fun z => g (η, z)) y :=
    (Set.indicator_comp_right (s := A) (Prod.mk η) (g := g) (x := y)).symm
  change ∫ y, A.indicator (fun p => f p) (η, y) ∂η.val = ∫ y, A.indicator (fun p => R p.1) (η, y) ∂η.val
  simp_rw [slice]
  rw [integral_indicator (measurable_prodMk_left hA), integral_indicator (measurable_prodMk_left hA),
    hη, integral_smul_measure, integral_smul_measure, integral_const, measureReal_univ_eq_one,
    one_smul]

end Slices

/-! ### The components are dyadic CP distributions -/

section Components
variable {d : ℕ} {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}

private theorem continuous_resampleIntegral
    (ν : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)) [IsFiniteMeasure ν] :
    Continuous fun f : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ) =>
      ∫ p, (∫ y, f (p.1, y) ∂p.1.val) ∂ν := by
  apply LipschitzWith.continuous (K := (ν.real univ).toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have mR (h : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ)) :
      Measurable fun p : ProbabilityMeasure (ObservationCube d) × ObservationCube d =>
        ∫ y, h (p.1, y) ∂p.1.val :=
    (h.continuous.stronglyMeasurable.integral_kernel_prod_right'
      (κ := resampleLaw (X := ObservationCube d))).measurable.comp measurable_fst
  have bR (h : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ))
      (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d) :
      ‖∫ y, h (p.1, y) ∂p.1.val‖ ≤ ‖h‖ :=
    (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => h.norm_coe_le_norm (p.1, y))).trans
      (by simp)
  have int (h : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ)) :
      Integrable (fun p : ProbabilityMeasure (ObservationCube d) × ObservationCube d =>
        ∫ y, h (p.1, y) ∂p.1.val) ν :=
    (integrable_const ‖h‖).mono' (mR h).aestronglyMeasurable (Eventually.of_forall (bR h))
  rw [dist_eq_norm, ← integral_sub (int f) (int g), Real.coe_toNNReal _ measureReal_nonneg, mul_comm]
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall fun p => ?_
  have ip (h : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ)) :
      Integrable (fun y => h (p.1, y)) p.1.val :=
    (integrable_const ‖h‖).mono'
      (h.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => h.norm_coe_le_norm _)
  rw [← integral_sub (ip f) (ip g)]
  have := norm_integral_le_of_norm_le_const (μ := p.1.val)
    (f := fun y => f (p.1, y) - g (p.1, y)) (C := dist f g)
    (Eventually.of_forall fun y => by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
  simpa using this

/-- Almost every component of the invariant-σ-algebra decomposition of a
dyadic CP distribution is adapted. -/
theorem ae_adapted_ergodicKernel [IsProbabilityMeasure P] (hP : DyadicCP P) :
    ∀ᵐ e ∂P, AdaptedPairLaw (ergodicKernel dyadicMagnify P e) := by
  have hI := MeasurableSpace.invariants_le (dyadicMagnify (d := d))
  let R (f : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ))
      (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d) : ℝ := ∫ y, f (p.1, y) ∂p.1.val
  have mR (f : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ)) : Measurable (R f) :=
    (f.continuous.stronglyMeasurable.integral_kernel_prod_right'
      (κ := resampleLaw (X := ObservationCube d))).measurable.comp measurable_fst
  have iR (f : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ)) : Integrable (R f) P :=
    (integrable_const ‖f‖).mono' (mR f).aestronglyMeasurable (Eventually.of_forall fun p =>
      (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => f.norm_coe_le_norm (p.1, y))).trans
        (by simp))
  obtain ⟨tests, dense⟩ := exists_dense_seq C(ProbabilityMeasure (ObservationCube d) × ObservationCube d, ℝ)
  have each (j : ℕ) : ∀ᵐ e ∂P, ∫ p, tests j p ∂ergodicKernel dyadicMagnify P e =
      ∫ p, R (tests j) p ∂ergodicKernel dyadicMagnify P e := by
    have same : P[R (tests j)|MeasurableSpace.invariants dyadicMagnify] =ᵐ[P]
        P[tests j|MeasurableSpace.invariants dyadicMagnify] := by
      apply ae_eq_condExp_of_forall_setIntegral_eq hI (cm_integrable (tests j) P)
      · exact fun s _ _ => integrable_condExp.integrableOn
      · intro s hs _
        rw [setIntegral_condExp hI (iR (tests j)) hs]
        exact (setIntegral_resample hP (hI _ hs) hs.2 (tests j)).symm
      · exact stronglyMeasurable_condExp.aestronglyMeasurable
    filter_upwards [ergodicKernel_integral_ae_eq (T := dyadicMagnify) (cm_integrable (tests j) P),
      ergodicKernel_integral_ae_eq (T := dyadicMagnify) (iR (tests j)), same] with e h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [ae_all_iff.2 each] with e he
  intro f
  exact dense.induction_on (p := fun f => ∫ p, f p ∂ergodicKernel dyadicMagnify P e =
      ∫ p, R f p ∂ergodicKernel dyadicMagnify P e) f
    (isClosed_eq (continuous_integral_cm _) (continuous_resampleIntegral _)) he

end Components

/-- **Ordinary ergodic decomposition for planar dyadic CP distributions.**
This discharges the hypothesis `PlanarCPErgodicDecomposition`. -/
theorem planarCPErgodicDecomposition : PlanarCPErgodicDecomposition := by
  intro P hP
  letI := hP.1
  refine ⟨⟨P, hP.1⟩, ergodicKernel dyadicMagnify P, inferInstance, ?_, ?_⟩
  · change (P ⊗ₘ ergodicKernel dyadicMagnify P).snd = P
    rw [Measure.snd_compProd]
    exact ergodicKernel_comp
  · change ∀ᵐ e ∂P, _
    filter_upwards [ae_ergodic_condExpKernel (dyadicMagnify_measurable 2) hP.2.2,
      ae_adapted_ergodicKernel hP] with e herg had
    exact ⟨⟨inferInstance, had, herg.toMeasurePreserving⟩, herg⟩

end Takagi
