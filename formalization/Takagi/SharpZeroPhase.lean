import Takagi.SharpTransfer
import Takagi.Examples

/-! The fixed zero phase requires a height estimate for just one explicit
law. The two numerical corollaries record this precise remaining input. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

local instance sharpZeroOrbitMeasurable (b : ℝ) : MeasurableSpace (orbitGroup b) := borel _
local instance sharpZeroOrbitBorel (b : ℝ) : BorelSpace (orbitGroup b) := ⟨rfl⟩
local instance sharpZeroAddHaar (b : ℝ) : (orbitHaar b).IsAddHaarMeasure := by unfold orbitHaar; infer_instance
local instance sharpZeroProbability (b : ℝ) : IsProbabilityMeasure (orbitHaar b) := ⟨Measure.addHaarMeasure_self⟩

/-- A probability on the ambient torus concentrated on the physical orbit
closure and invariant under its translations is the physical Haar law. -/
theorem physicalHaar_unique (b : ℝ) (μ : ProbabilityMeasure PhaseSpace)
    (support : ∀ᵐ z ∂(μ : Measure PhaseSpace), z ∈ orbitGroup b)
    (tr : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    μ = physicalHaar b := by
  apply Subtype.ext
  change (μ : Measure PhaseSpace) = (physicalHaar b : Measure PhaseSpace)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F (z : PhaseSpace) (w : orbitGroup b) := f (z+w.val)
  have cont : Continuous (Function.uncurry F) := f.continuous.comp
    (continuous_fst.add (continuous_subtype_val.comp continuous_snd))
  have outer (w : orbitGroup b) : (∫ z, F z w ∂(μ : Measure PhaseSpace))=∫ z, f z ∂(μ : Measure PhaseSpace) := by
    change (∫ z, f (z+w.val) ∂(μ : Measure PhaseSpace))=_
    rw [←integral_map (tr w).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable,(tr w).map_eq]
  have inner : ∀ᵐ z ∂(μ : Measure PhaseSpace), (∫ w, F z w ∂orbitHaar b)=
      ∫ w : orbitGroup b, f w.val ∂orbitHaar b := by
    filter_upwards [support] with z hz
    exact integral_add_left_eq_self (fun w : orbitGroup b => f w.val) (⟨z,hz⟩ : orbitGroup b)
  have H := integral_integral_swap (μ := (μ : Measure PhaseSpace)) (ν := orbitHaar b) (f := F)
    (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [integral_congr_ae inner] at H
  simp_rw [outer] at H
  simpa [physicalHaar,integral_map continuous_subtype_val.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable] using H.symm

/-- Physical Haar controls every phase sequence whose two-sided extension belongs
to the physical orbit closure. The initial phase can be prescribed in this group. -/
theorem physical_phase_sharp_of_haar_height {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (heightOne : HeightOneForLaw b lam (physicalHaar b)) {V : ℤ → ℝ}
    (hV : (fun i => (V i : PhaseCircle)) ∈ orbitGroup b) {I : Set ℝ} (hi : (interior I).Nonempty) :
    let d := 2+Real.log lam/Real.log b
    dimH (graph b lam (fun n => V n) I)=ENNReal.ofReal d ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure b lam (fun n => V n) I) d) := by
  let H := (orbitGroup b : Set PhaseSpace)
  have closed : IsClosed H := (translationOrbit b).range.isClosed_topologicalClosure
  have sh : MapsTo phaseShift H H := fun _ hz => shift_mem_orbitGroup (zero_lt_one.trans hb).ne' hz 1
  have tr (w : orbitGroup b) : MapsTo (fun z : PhaseSpace => z+w.val) H H :=
    fun _ hz => (orbitGroup b).add_mem hz w.property
  have localH : StationaryHeightOne b lam H := by
    intro μ hμ
    rw [physicalHaar_unique b μ (mem_ae_iff.mpr hμ.2) hμ.1.2]
    exact heightOne
  exact ⟨prescribed_phase_graph_dimension hb hs h1 closed sh tr localH hV hi,
    fun hI => (sharp_graph_of_stationary_height hb hs h1 closed sh tr localH hV hi hI).2⟩

/-- Sharp graph dimension and exact dimensionality at zero follow from a
height bound for physical Haar alone, for every real base b>1. -/
theorem zero_phase_sharp_of_haar_height {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (heightOne : HeightOneForLaw b lam (physicalHaar b)) {I : Set ℝ}
    (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    let d := 2+Real.log lam/Real.log b
    dimH (graph b lam 0 I)=ENNReal.ofReal d ∧ ExactDimensional (graphMeasure b lam 0 I) d := by
  have H := physical_phase_sharp_of_haar_height hb hs h1 heightOne (V := 0) (by exact (orbitGroup b).zero_mem) hi
  exact ⟨H.1,H.2 hI⟩

/-- The outstanding input for the unshifted golden-ratio example. -/
theorem golden_sharp_of_haar_height (H : HeightOneForLaw goldenRatio (goldenRatio^(-(3/4:ℝ)))
    (physicalHaar goldenRatio)) {I : Set ℝ} (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    dimH (graph goldenRatio (goldenRatio^(-(3/4:ℝ))) 0 I)=ENNReal.ofReal (5/4) ∧
    ExactDimensional (graphMeasure goldenRatio (goldenRatio^(-(3/4:ℝ))) 0 I) (5/4) := by
  have hs : goldenRatio⁻¹ < goldenRatio^(-(3/4:ℝ)) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_gold (by norm_num)
  have hl := Real.rpow_lt_one_of_one_lt_of_neg one_lt_gold (by norm_num : -(3/4:ℝ)<0)
  have eq : 2+Real.log (goldenRatio^(-(3/4:ℝ)))/Real.log goldenRatio=5/4 := by
    rw [Real.log_rpow (zero_lt_one.trans one_lt_gold),mul_div_cancel_right₀ _ (Real.log_pos one_lt_gold).ne']
    norm_num
  simpa only [eq] using zero_phase_sharp_of_haar_height one_lt_gold hs hl H hi hI

/-- The outstanding input for the unshifted exponential-base example. -/
theorem exp_four_sharp_of_haar_height (H : HeightOneForLaw (Real.exp 4) (Real.exp (-2))
    (physicalHaar (Real.exp 4))) {I : Set ℝ} (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    dimH (graph (Real.exp 4) (Real.exp (-2)) 0 I)=ENNReal.ofReal (3/2) ∧
    ExactDimensional (graphMeasure (Real.exp 4) (Real.exp (-2)) 0 I) (3/2) := by
  have hb : 1<Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hs : (Real.exp 4)⁻¹<Real.exp (-2) := by rw [←Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hl : Real.exp (-2)<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have eq : 2+Real.log (Real.exp (-2))/Real.log (Real.exp 4)=3/2 := by rw [Real.log_exp,Real.log_exp]; norm_num
  simpa only [eq] using zero_phase_sharp_of_haar_height hb hs hl H hi hI

end Takagi
