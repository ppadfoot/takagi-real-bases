import Takagi.HaarErgodic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Physical invariance passes to almost every member of any decomposition
into shift-invariant probabilities. Components may be singular with respect
to the original phase law. The proof transfers an almost-sure orbit estimate
through the mixture and uses a countable class of joint tests. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

local instance phaseMetric : MetricSpace PhaseSpace := metrizableSpaceMetric PhaseSpace

private def translateDiff {b : ℝ} (f : C(PhaseSpace,ℝ)) (w : orbitGroup b) : PhaseSpace →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => f (z+w.val)-f z,(f.continuous.comp (continuous_id.add continuous_const)).sub f.continuous⟩

private lemma stationary_orbit_difference {b : ℝ} (hb : 1<b) (μ : Measure PhaseSpace) [IsFiniteMeasure μ]
    (tr : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) μ μ)
    (f : C(PhaseSpace,ℝ)) (w : orbitGroup b) :
    ∀ᵐ V ∂μ, Tendsto (fun k => orbitAverage (translateDiff f w) k V) atTop (𝓝 0) := by
  let G := {V | Tendsto (fun k => orbitAverage (translateDiff f w) k V) atTop (𝓝 0)}
  have mg : MeasurableSet G := measurableSet_tendsto _ (fun k => (orbitAverage_cont _ k).measurable)
  apply ae_of_physical_translates μ tr mg
  apply Eventually.of_forall
  intro V
  let l := windowStart 2
  let r := windowStop 1
  obtain ⟨hl,hr,order,_,_,left,right⟩ := physical_window_rates (B := 1) (A := 2) zero_lt_one (by norm_num)
  let F : C(PhaseSpace,ℂ) := ⟨fun z => (f z:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  filter_upwards [prescribed_phase_window_invariance hb V l r hl hr
    (order.mono (fun _ hk => hk.le)) left right 0] with x test
  apply ((Complex.continuous_re.tendsto 0).comp (test F w)).congr
  intro k
  let θ := physicalPhase b V x
  let S := Finset.Ico (l k) (r k)
  change ((((r k-l k:ℕ):ℂ)⁻¹)*(∑ j ∈ S, ((f (θ j+w.val):ℂ)-(f (θ j):ℂ)))).re =
    ((S.card:ℝ)⁻¹)*∑ j ∈ S, (f (phaseShift^[j] (V+translationOrbit b x)+w.val)-
      f (phaseShift^[j] (V+translationOrbit b x)))
  simp only [iterate_physical (zero_lt_one.trans hb).ne',←Complex.ofReal_natCast,←Complex.ofReal_inv,
    Complex.re_ofReal_mul,Complex.re_sum,Complex.sub_re,Complex.ofReal_re,S,Nat.card_Ico]
  rfl

private lemma continuous_translate_test {b : ℝ} (ν : Measure PhaseSpace) [IsFiniteMeasure ν] :
    Continuous (fun t : C(PhaseSpace,ℝ) × orbitGroup b => ∫ z, translateDiff t.1 t.2 z ∂ν) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun _ => 2*(‖t.1‖+1))
  · exact Eventually.of_forall (fun u => (translateDiff u.1 u.2).continuous.aestronglyMeasurable)
  · have near : ∀ᶠ u : C(PhaseSpace,ℝ) × orbitGroup b in 𝓝 t, ‖u.1‖ < ‖t.1‖+1 :=
      (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const (by linarith))
    filter_upwards [near] with u hu
    apply Eventually.of_forall
    intro z
    change ‖u.1 (z+u.2.val)-u.1 z‖ ≤ _
    linarith [norm_sub_le (u.1 (z+u.2.val)) (u.1 z),u.1.norm_coe_le_norm (z+u.2.val),u.1.norm_coe_le_norm z]
  · exact integrable_const _
  · apply Eventually.of_forall
    intro z
    change ContinuousAt (fun u : C(PhaseSpace,ℝ) × orbitGroup b => u.1 (z+u.2.val)-u.1 z) t
    fun_prop

private lemma physical_invariant_of_integrals {b : ℝ} (ν : Measure PhaseSpace) [IsProbabilityMeasure ν]
    (vanish : ∀ (f : C(PhaseSpace,ℝ)) (w : orbitGroup b), (∫ z, translateDiff f w z ∂ν)=0) :
    ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) ν ν := by
  intro w
  have ct : Continuous (fun z : PhaseSpace => z+w.val) := continuous_id.add continuous_const
  refine ⟨ct.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map ct.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have zero := vanish f.toContinuousMap w
  change (∫ z, (f (z+w.val)-f z) ∂ν)=0 at zero
  have intg : Integrable (fun z : PhaseSpace => f (z+w.val)) ν :=
    (f.continuous.comp ct).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub intg (f.integrable _)] at zero
  exact sub_eq_zero.mp zero

/-- Shift-invariant reweightings of a stationary phase law retain physical invariance. -/
theorem stationary_of_invariant_density {b : ℝ} (hb : 1<b)
    (μ ν : ProbabilityMeasure PhaseSpace) (stat : μ ∈ stationaryLaws b)
    (inv : MeasurePreserving phaseShift (ν : Measure PhaseSpace) ν) (ac : (ν : Measure PhaseSpace) ≪ μ) :
    ν ∈ stationaryLaws b := by
  refine ⟨inv,physical_invariant_of_integrals _ fun f w => ?_⟩
  exact integral_of_orbitAverage_limit _ inv _ 0 (ac.ae_le (stationary_orbit_difference hb _ stat.2 f w))

/-- If a stationary law is represented by a mixture of shift-invariant
probabilities, almost every component is invariant under every physical
translation. No absolute continuity of the components is assumed. -/
theorem stationary_decomposition_invariance {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω)
    [IsProbabilityMeasure η] (κ : Kernel Ω PhaseSpace) [IsMarkovKernel κ]
    {b : ℝ} (hb : 1<b)
    (tr : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (κ ∘ₘ η) (κ ∘ₘ η))
    (sh : ∀ᵐ a ∂η, MeasurePreserving phaseShift (κ a) (κ a)) :
    ∀ᵐ a ∂η, ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (κ a) (κ a) := by
  let T := C(PhaseSpace,ℝ) × orbitGroup b
  obtain ⟨tests,dense⟩ := exists_dense_seq T
  have limits (j : ℕ) := Measure.ae_ae_of_ae_comp
    (stationary_orbit_difference hb (κ ∘ₘ η) tr (tests j).1 (tests j).2)
  filter_upwards [ae_all_iff.2 limits,sh] with a H inv
  have vanish (t : T) : (∫ z, translateDiff t.1 t.2 z ∂κ a)=0 := by
    apply dense.induction_on (p := fun u : T => (∫ z, translateDiff u.1 u.2 z ∂κ a)=0)
      t (isClosed_eq (continuous_translate_test _) continuous_const) _
    intro j
    exact integral_of_orbitAverage_limit _ inv _ 0 (H j)
  exact physical_invariant_of_integrals _ (fun f w => vanish (f,w))

/-- The support and both invariances survive disintegration on an admissible
family. In particular this applies to any ergodic decomposition for the shift. -/
theorem stationary_components_on {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω)
    [IsProbabilityMeasure η] (κ : Kernel Ω PhaseSpace) [IsMarkovKernel κ] {b : ℝ} (hb : 1<b)
    (Y : Set PhaseSpace) (law : (⟨κ ∘ₘ η,inferInstance⟩ : ProbabilityMeasure PhaseSpace) ∈ stationaryLawsOn b Y)
    (sh : ∀ᵐ a ∂η, MeasurePreserving phaseShift (κ a) (κ a)) :
    ∀ᵐ a ∂η, (⟨κ a,inferInstance⟩ : ProbabilityMeasure PhaseSpace) ∈ stationaryLawsOn b Y := by
  have mass : ∀ᵐ V ∂(κ ∘ₘ η), V ∈ Y := mem_ae_iff.mpr law.2
  filter_upwards [sh,stationary_decomposition_invariance η κ hb law.1.2 sh,
    Measure.ae_ae_of_ae_comp mass] with a inv tr full
  exact ⟨⟨inv,tr⟩,mem_ae_iff.mp full⟩

end Takagi
