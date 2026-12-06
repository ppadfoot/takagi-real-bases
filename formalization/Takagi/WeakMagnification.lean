import Takagi.WindowRefinement
import Takagi.RandomGridBoundary
import Mathlib.Topology.Algebra.Order.Floor

/-! Continuity of conditional dyadic magnification away from the zero-mass
cells and boundaries established for the actual limiting law. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Weak convergence persists under a Borel map continuous almost
everywhere for the limiting probability. -/
theorem weak_map_of_ae_continuous {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : ℕ → ProbabilityMeasure X} {q : ProbabilityMeasure X} (lim : Tendsto p atTop (𝓝 q))
    {T : X → Y} (mT : Measurable T) (good : ∀ᵐ x ∂q.val, ContinuousAt T x) :
    Tendsto (fun n => (p n).map mT.aemeasurable) atTop (𝓝 (q.map mT.aemeasurable)) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro U hU
  have eq : q.val (T ⁻¹' U) = q.val (interior (T ⁻¹' U)) := by
    apply measure_congr
    filter_upwards [good] with x hx
    exact propext ⟨fun h => mem_interior_iff_mem_nhds.2 (hx (hU.mem_nhds h)),fun h => (interior_subset (s := T ⁻¹' U)) h⟩
  apply (le_liminf_iff (IsBoundedUnder.isCoboundedUnder_ge ⟨1,by simp⟩) ⟨0,by simp⟩).2
  intro r hr
  have get (ν : ProbabilityMeasure X) : ((ν.map mT.aemeasurable) U : ℝ≥0∞) = ν.val (T ⁻¹' U) := by
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact Measure.map_apply mT hU.measurableSet
  have lower : (r:ℝ≥0∞) < q.val (interior (T ⁻¹' U)) := by
    rw [←eq,←get]; exact_mod_cast hr
  have event := eventually_lt_of_lt_liminf (lower.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim isOpen_interior))
  filter_upwards [event] with n hn
  apply ENNReal.coe_lt_coe.mp
  rw [get]
  exact hn.trans_le (measure_mono interior_subset)

private def childObservation {d : ℕ} (x : ObservationCube d) := (childIndex x,childPoint x)

private theorem childObservation_measurable (d : ℕ) : Measurable (childObservation (d := d)) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ fun i => Int.measurable_floor.comp
      (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)))
  · exact measurable_pi_lambda _ fun i => (measurable_fract.comp
      (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)))).subtype_mk

private lemma childObservation_continuous {d : ℕ} {x : ObservationCube d} (hx : x ∉ rationalCubeFaces d) :
    ContinuousAt childObservation x := by
  have nonint (i : Fin d) : 2*(x i:ℝ) ≠ (⌊2*(x i:ℝ)⌋:ℝ) := by
    intro eq
    apply hx
    refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨(⌊2*(x i:ℝ)⌋:ℚ)/2,?_⟩⟩
    change (x i:ℝ) = ((_:ℚ):ℝ)
    push_cast; linarith
  have scale (i : Fin d) : Continuous (fun v : ObservationCube d => 2*(v i:ℝ)) :=
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.2; intro i
    apply tendsto_const_nhds.congr'
    have low := ((scale i).continuousAt (x := x)).eventually (lt_mem_nhds ((Int.floor_le _).lt_of_ne (nonint i).symm))
    have high := ((scale i).continuousAt (x := x)).eventually (gt_mem_nhds (Int.lt_floor_add_one _))
    filter_upwards [low,high] with y lo hi
    exact (Int.floor_eq_iff.2 ⟨lo.le,hi⟩).symm
  · apply continuousAt_pi.2; intro i
    have ce : ContinuousAt (fun v : ObservationCube d => Int.fract (2*(v i:ℝ))) x :=
      (continuousAt_fract (nonint i)).comp (f := fun v : ObservationCube d => 2*(v i:ℝ)) (scale i).continuousAt
    exact tendsto_subtype_rng.2 ce

private def childTest {d : ℕ} (j : Fin d → ℤ) (f : ObservationCube d →ᵇ ℝ) :
    ((Fin d → ℤ) × ObservationCube d) →ᵇ ℝ where
  toFun p := if p.1=j then f p.2 else 0
  continuous_toFun := by
    apply continuous_if
    · have h : IsClopen {p : (Fin d → ℤ) × ObservationCube d | p.1=j} := (isClopen_discrete ({j} : Set (Fin d → ℤ))).preimage continuous_fst
      rw [h.frontier_eq]; simp
    · exact (f.continuous.comp continuous_snd).continuousOn
    · exact continuousOn_const
  map_bounded' := by
    refine ⟨2*‖f‖,fun p q => ?_⟩
    have cap (v : (Fin d → ℤ) × ObservationCube d) : ‖if v.1=j then f v.2 else 0‖ ≤ ‖f‖ := by
      split
      · exact f.norm_coe_le_norm _
      · simp
    have H := norm_sub_le (if p.1=j then f p.2 else 0) (if q.1=j then f q.2 else 0)
    rw [dist_eq_norm]; linarith [cap p,cap q]

private def cellMoment {d : ℕ} (p : ProbabilityMeasure (ObservationCube d)) (j : Fin d → ℤ)
    (f : ObservationCube d →ᵇ ℝ) :=
  ∫ v in childIndex ⁻¹' {j}, f (childPoint v) ∂p.val

private lemma cellMoment_limit {d : ℕ} {p : ℕ → ProbabilityMeasure (ObservationCube d)}
    {q : ProbabilityMeasure (ObservationCube d)} (lim : Tendsto p atTop (𝓝 q))
    (avoid : q.val (rationalCubeFaces d) = 0) (j : Fin d → ℤ) (f : ObservationCube d →ᵇ ℝ) :
    Tendsto (fun n => cellMoment (p n) j f) atTop (𝓝 (cellMoment q j f)) := by
  have H := weak_map_of_ae_continuous lim (childObservation_measurable d)
    ((measure_zero_iff_ae_nmem.mp avoid).mono fun _ h => childObservation_continuous h)
  have moments := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 H (childTest j f)
  have eq (η : ProbabilityMeasure (ObservationCube d)) :
      (∫ y, childTest j f y ∂((η.map (childObservation_measurable d).aemeasurable).val)) = cellMoment η j f := by
    change (∫ y, childTest j f y ∂η.val.map childObservation) = _
    rw [integral_map (childObservation_measurable d).aemeasurable (childTest j f).continuous.aestronglyMeasurable]
    let D := childIndex ⁻¹' {j}
    have md : MeasurableSet D := (childObservation_measurable d).fst (measurableSet_singleton j)
    change _ = ∫ y in D, f (childPoint y) ∂η.val
    rw [←integral_indicator md]
    apply integral_congr_ae; apply Eventually.of_forall; intro y
    change (if childIndex y = j then f (childPoint y) else 0) = _
    by_cases h : childIndex y = j <;> simp [D,h]
  change Tendsto (fun n => ∫ y, childTest j f y ∂((p n).map (childObservation_measurable d).aemeasurable).val) atTop
    (𝓝 (∫ y, childTest j f y ∂(q.map (childObservation_measurable d).aemeasurable).val)) at moments
  simpa only [eq] using moments

private lemma moment_one {d : ℕ} (p : ProbabilityMeasure (ObservationCube d)) (j : Fin d → ℤ) :
    cellMoment p j 1 = (p.val (childIndex ⁻¹' {j})).toReal := by
  simp [cellMoment,Measure.real]

/-- The probability of each dyadic child is continuous in the measure
at probabilities assigning zero mass to rational coordinate faces. -/
theorem child_mass_continuousAt {d : ℕ} (q : ProbabilityMeasure (ObservationCube d))
    (avoid : q.val (rationalCubeFaces d) = 0) (j : Fin d → ℤ) :
    ContinuousAt (fun p : ProbabilityMeasure (ObservationCube d) => p.val.real (childIndex ⁻¹' {j})) q := by
  apply tendsto_nhds_iff_seq_tendsto.2; intro u hu
  simpa only [moment_one,Measure.real] using cellMoment_limit hu avoid j 1

private lemma normalized_moment {d : ℕ} (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d)
    {j : Fin d → ℤ} (hj : childIndex p.2 = j) (mass : cellMoment p.1 j 1 ≠ 0) (f : ObservationCube d →ᵇ ℝ) :
    (∫ y, f y ∂(dyadicMagnify p).1.val) = cellMoment p.1 j f / cellMoment p.1 j 1 := by
  have nz : p.1.val (childIndex ⁻¹' {j}) ≠ 0 := fun h => mass (by rw [moment_one,h,ENNReal.toReal_zero])
  simp only [dyadicMagnify,hj,dif_neg nz]
  rw [integral_smul_measure,integral_map (φ := childPoint) (childObservation_measurable d).snd.aemeasurable
    f.continuous.aestronglyMeasurable,ENNReal.toReal_inv,moment_one,smul_eq_mul,div_eq_inv_mul]
  rfl

/-- At every pair off the grid faces, if its probability charges no face
and gives positive mass to the observed child, dyadic magnification is
continuous in the weak probability and normalized point jointly. -/
theorem dyadicMagnify_continuousAt {d : ℕ} (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d)
    (point : p.2 ∉ rationalCubeFaces d) (faces : p.1.val (rationalCubeFaces d) = 0)
    (pos : p.1.val (childIndex ⁻¹' {childIndex p.2}) ≠ 0) : ContinuousAt dyadicMagnify p := by
  apply tendsto_nhds_iff_seq_tendsto.2
  intro u lim
  let j := childIndex p.2
  have first := (continuous_fst.tendsto p).comp lim
  have second := (continuous_snd.tendsto p).comp lim
  have plim := Tendsto.comp (childObservation_continuous point).tendsto second
  have jl : ∀ᶠ n in atTop, childIndex (u n).2 = j := by
    exact ((continuous_fst.tendsto _).comp plim) ((isOpen_discrete _).mem_nhds (mem_singleton j))
  refine Tendsto.prodMk_nhds ?_ ((continuous_snd.tendsto _).comp plim)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2; intro f
  have den := cellMoment_limit first faces j 1
  have nz : cellMoment p.1 j 1 ≠ 0 := by
    rw [moment_one]; exact (ENNReal.toReal_pos pos (measure_ne_top _ _)).ne'
  have nz' := den.eventually_ne nz
  have ratio := (cellMoment_limit first faces j f).div den nz
  change Tendsto (fun n => ∫ y, f y ∂(dyadicMagnify (u n)).1.val) atTop (𝓝 (∫ y, f y ∂(dyadicMagnify p).1.val))
  rw [normalized_moment p rfl nz f]
  apply ratio.congr'
  filter_upwards [jl,nz'] with n hn hpos
  exact (normalized_moment (u n) hn hpos f).symm

theorem dyadicMagnify_measurable (d : ℕ) : Measurable (dyadicMagnify (d := d)) := by
  classical
  let L := ProbabilityMeasure (ObservationCube d) × ObservationCube d
  let T (p : L) := (p.1,childIndex p.2)
  have mT : Measurable T := measurable_fst.prodMk ((childObservation_measurable d).fst.comp measurable_snd)
  let R := (cellImageKernel resampleLaw childIndex (childObservation_measurable d).fst
    childPoint (childObservation_measurable d).snd).comap T mT
  let A (p : L) := childIndex ⁻¹' {childIndex p.2}
  have mass (p : L) : R p univ = p.1.val (A p) := by
    change (p.1.val.restrict (A p)).map childPoint univ = _
    rw [Measure.map_apply (f := childPoint) (childObservation_measurable d).snd MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  have mm : Measurable (fun p : L => p.1.val (A p)) := by simpa only [←mass] using R.measurable_coe MeasurableSet.univ
  let K : Kernel L (ObservationCube d) := {
    toFun := fun p => (dyadicMagnify p).1.val
    measurable' := by
      let S := {p : L | p.1.val (A p) = 0}
      have ms : MeasurableSet S := mm (measurableSet_singleton 0)
      have h : Measurable (S.piecewise (fun p : L => resampleLaw p.1) (fun p => normalizedKernel R p)) :=
        (resampleLaw.measurable.comp measurable_fst).piecewise ms (normalizedKernel R).measurable
      convert h using 1
      funext p
      by_cases hp : p ∈ S
      · have hz : p.1.val (A p) = 0 := hp
        dsimp only [A] at hz
        simp only [Set.piecewise,hp,if_true,dyadicMagnify,dif_pos hz]; rfl
      · have hz : p.1.val (A p) ≠ 0 := hp
        dsimp only [A] at hz
        simp only [Set.piecewise,hp,if_false,dyadicMagnify,dif_neg hz]
        change _ = (R p univ)⁻¹ • R p
        rw [mass]; rfl }
  letI : IsMarkovKernel K := ⟨fun p => (dyadicMagnify p).1.2⟩
  exact (kernelLaw_measurable K).prodMk ((childObservation_measurable d).snd.comp measurable_snd)

/-- The map used for the telescope is continuous at almost every pair for
any adapted fiber with the boundary conclusion of the random-grid theorem. -/
theorem adapted_dyadicMagnify_continuous {d : ℕ}
    (P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)) [IsProbabilityMeasure P]
    (adapt : AdaptedPairLaw P) (faces : ∀ᵐ p ∂P, p.2 ∉ rationalCubeFaces d ∧ p.1.val (rationalCubeFaces d) = 0) :
    ∀ᵐ p ∂P, ContinuousAt dyadicMagnify p := by
  have good (j : Fin d → ℤ) := adapt.positive_cells (fun _ : ℕ => childIndex ⁻¹' {j})
    (fun _ => (childObservation_measurable d).fst (measurableSet_singleton j))
  filter_upwards [faces,ae_all_iff.2 good] with p hp hg
  exact dyadicMagnify_continuousAt p hp.1 hp.2 (hg (childIndex p.2) 0 rfl).ne'

end Takagi
