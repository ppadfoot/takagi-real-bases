import Takagi.ZeroPhaseLaw
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Compactness in the weak topology, applied to the stationary family on the
physical torus. An ultralimit of test integrals is a positive normalized
functional, whose representing measure is a weak limit of the original laws. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory CompactlySupported
open scoped ENNReal Topology BoundedContinuousFunction

theorem compact_probability_laws (X : Type*) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsCompact (univ : Set (ProbabilityMeasure X)) := by
  classical
  apply isCompact_iff_ultrafilter_le_nhds'.2
  intro U _
  let I (f : C_c(X,ℝ)) (μ : ProbabilityMeasure X) := ∫ x, f x ∂(μ : Measure X)
  have moments (f : C_c(X,ℝ)) : ∃ t : ℝ, Tendsto (I f) U (𝓝 t) := by
    let g := BoundedContinuousFunction.mkOfCompact f.toContinuousMap
    have cap (μ : ProbabilityMeasure X) : ‖I f μ‖ ≤ ‖g‖ := by
      exact (norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
        (f := fun x => f x) (Eventually.of_forall g.norm_coe_le_norm)).trans_eq (by simp)
    have hc : Icc (-‖g‖) ‖g‖ ∈ U.map (I f) := by
      change ∀ᶠ μ in (U : Filter _), I f μ ∈ Icc (-‖g‖) ‖g‖
      exact Filter.Eventually.of_forall (fun μ => abs_le.mp (cap μ))
    obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hc
    exact ⟨t,ht⟩
  choose L limit using moments
  let Λ : C_c(X,ℝ) →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (limit (f+g))
      apply ((limit f).add (limit g)).congr
      intro μ
      exact (integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
        (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)).symm
    map_smul' := by
      intro c f
      apply tendsto_nhds_unique (limit (c • f))
      apply ((limit f).const_mul c).congr
      intro μ
      exact (integral_const_mul c (fun x => f x)).symm }
  have pos : ∀ f : C_c(X,ℝ), 0 ≤ f → 0 ≤ Λ f := by
    intro f h
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (limit f) (fun μ => integral_nonneg h)
  let e : C_c(X,ℝ) := ⟨ContinuousMap.const X 1,HasCompactSupport.of_compactSpace _⟩
  have normalized : Λ e = 1 := by
    apply tendsto_nhds_unique (limit e)
    apply tendsto_const_nhds.congr
    intro μ
    change 1 = ∫ _, (1:ℝ) ∂(μ : Measure X)
    simp
  have hi := RealRMK.rieszMeasure_le_of_eq_one pos (f := e)
    (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)
  have lo := RealRMK.le_rieszMeasure_tsupport_subset pos (f := e)
    (fun _ => ⟨zero_le_one,le_rfl⟩) (subset_univ _)
  rw [normalized,ENNReal.ofReal_one] at hi lo
  let ν : ProbabilityMeasure X := ⟨RealRMK.rieszMeasure pos,⟨le_antisymm hi lo⟩⟩
  refine ⟨ν,mem_univ _,?_⟩
  change Tendsto id U (𝓝 ν)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  let g : C_c(X,ℝ) := ⟨f.toContinuousMap,HasCompactSupport.of_compactSpace _⟩
  change Tendsto (I g) U (𝓝 (∫ x, g x ∂RealRMK.rieszMeasure pos))
  rw [RealRMK.integral_rieszMeasure pos g]
  exact limit g

def stationaryLaws (b : ℝ) : Set (ProbabilityMeasure PhaseSpace) :=
  {μ | MeasurePreserving phaseShift (μ : Measure PhaseSpace) μ ∧ ∀ w : orbitGroup b,
    MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ}

private lemma closed_invariant_laws (T : C(PhaseSpace,PhaseSpace)) :
    IsClosed {μ : ProbabilityMeasure PhaseSpace | MeasurePreserving T (μ : Measure PhaseSpace) μ} := by
  have equiv (μ : ProbabilityMeasure PhaseSpace) :
      MeasurePreserving T (μ : Measure PhaseSpace) μ ↔ μ.map T.continuous.measurable.aemeasurable = μ :=
    ⟨fun h => Subtype.ext h.map_eq,fun h => ⟨T.continuous.measurable,congrArg Subtype.val h⟩⟩
  simp_rw [equiv]
  exact isClosed_eq (ProbabilityMeasure.continuous_map T.continuous) continuous_id

theorem compact_stationary_laws (b : ℝ) : IsCompact (stationaryLaws b) := by
  have tr : IsClosed {μ : ProbabilityMeasure PhaseSpace | ∀ w : orbitGroup b,
      MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ} := by
    rw [setOf_forall]
    exact isClosed_iInter (fun w : orbitGroup b =>
      closed_invariant_laws ⟨fun z : PhaseSpace => z+w.val,continuous_id.add continuous_const⟩)
  have closed : IsClosed (stationaryLaws b) := (closed_invariant_laws phaseShift).inter tr
  simpa only [univ_inter] using (compact_probability_laws PhaseSpace).inter_right closed

end Takagi
