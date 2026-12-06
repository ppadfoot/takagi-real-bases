import Takagi.WeakMagnification
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.GDelta.UniformSpace

/-! Localize a stable weak limit on an arbitrary measurable mark event.
This permits passage of the finite-window telescope through a magnification
that is continuous only almost everywhere under the limiting fibers. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

private lemma indicator_integral {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (μ : Measure A) (z : A → Z) (mz : Measurable z) (E : Set Z) (me : MeasurableSet E) (g : A → ℝ) :
    (∫ x, E.indicator (fun _ => (1:ℝ)) (z x) * g x ∂μ) = ∫ x in z ⁻¹' E, g x ∂μ := by
  classical
  rw [←integral_indicator (mz me)]
  apply integral_congr_ae; apply Eventually.of_forall; intro x
  by_cases hx : z x ∈ E <;> simp [hx]

/-- Restricting to a mark event also permits bounded continuous tests
after mapping the observation by an almost everywhere continuous Borel map. -/
theorem MarkedSampleLimit.map_event {Ω Z Y X : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Yₙ : ℕ → Ω → Y} (my : ∀ n, Measurable (Yₙ n)) {k : ℕ → ℕ} {Q : Kernel Z Y} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Yₙ k Q) {T : Y → X} (mT : Measurable T)
    (cont : ∀ᵐ a ∂μ.map z, ∀ᵐ y ∂Q a, ContinuousAt T y)
    {E : Set Z} (me : MeasurableSet E) (f : X →ᵇ ℝ) :
    Tendsto (fun n => ∫ x in z ⁻¹' E, f (T (Yₙ (k n) x)) ∂μ) atTop
      (𝓝 (∫ p : Z × Y in Prod.fst ⁻¹' E, f (T p.2) ∂(μ.map z ⊗ₘ Q))) := by
  classical
  let m := μ.map z
  letI : IsProbabilityMeasure m := isProbabilityMeasure_map mz.aemeasurable
  let J := m ⊗ₘ Q
  let A := z ⁻¹' E
  let B : Set (Z × Y) := Prod.fst ⁻¹' E
  have mass : J B = μ A := by
    change (m ⊗ₘ Q) (Prod.fst ⁻¹' E)=μ (z ⁻¹' E)
    rw [←Measure.fst_apply me,Measure.fst_compProd,Measure.map_apply mz me]
  by_cases null : μ A = 0
  · have ja := Measure.restrict_eq_zero.2 null
    have jb := Measure.restrict_eq_zero.2 (mass.trans null)
    change Tendsto (fun n => ∫ x in A, _ ∂μ) _ (𝓝 (∫ p in B, _ ∂J))
    simp [ja,jb]
  let α := ProbabilityTheory.cond μ A
  let β := ProbabilityTheory.cond J B
  letI : IsProbabilityMeasure α := cond_isProbabilityMeasure null
  letI : IsProbabilityMeasure β := cond_isProbabilityMeasure (mass ▸ null)
  let P (n : ℕ) : ProbabilityMeasure Y :=
    ⟨α.map (Yₙ (k n)),isProbabilityMeasure_map (my _).aemeasurable⟩
  let R : ProbabilityMeasure Y := ⟨β.map Prod.snd,isProbabilityMeasure_map measurable_snd.aemeasurable⟩
  have base (g : Y →ᵇ ℝ) : Tendsto (fun n => ∫ x in A, g (Yₙ (k n) x) ∂μ) atTop
      (𝓝 (∫ p in B, g p.2 ∂J)) := by
    have H := lim (E.indicator (fun _ => (1:ℝ))) (measurable_const.indicator me)
      ((integrable_const _).indicator me) g
    rw [←indicator_integral J Prod.fst measurable_fst E me]
    simpa only [indicator_integral μ z mz E me] using H
  have unfoldP (n : ℕ) {h : Y → ℝ} (mh : Measurable h) :
      (∫ y, h y ∂(P n).val) = (μ A).toReal⁻¹ * ∫ x in A, h (Yₙ (k n) x) ∂μ := by
    change (∫ y, h y ∂α.map (Yₙ (k n)))=_
    rw [integral_map (my _).aemeasurable mh.aestronglyMeasurable]
    simp only [α,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  have unfoldR {h : Y → ℝ} (mh : Measurable h) :
      (∫ y, h y ∂R.val) = (μ A).toReal⁻¹ * ∫ p in B, h p.2 ∂J := by
    change (∫ y, h y ∂β.map Prod.snd)=_
    rw [integral_map measurable_snd.aemeasurable mh.aestronglyMeasurable]
    simp only [β,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,mass]
  have weak : Tendsto P atTop (𝓝 R) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2; intro g
    change Tendsto (fun n => ∫ y, g y ∂(P n).val) atTop (𝓝 (∫ y, g y ∂R.val))
    simp only [unfoldP _ g.continuous.measurable,unfoldR g.continuous.measurable]
    exact (base g).const_mul _
  have cm : MeasurableSet {y | ContinuousAt T y} := (IsGδ.setOf_continuousAt T).measurableSet
  have joint : ∀ᵐ p ∂J, ContinuousAt T p.2 := Measure.ae_compProd_of_ae_ae (measurable_snd cm) cont
  have dominated : β ≪ J := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have regular : ∀ᵐ y ∂R.val, ContinuousAt T y :=
    (ae_map_iff measurable_snd.aemeasurable cm).2 (dominated.ae_le joint)
  have F := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (weak_map_of_ae_continuous weak mT regular) f
  change Tendsto (fun n => ∫ y, f y ∂(P n).val.map T) atTop (𝓝 (∫ y, f y ∂R.val.map T)) at F
  simp only [integral_map mT.aemeasurable f.continuous.aestronglyMeasurable] at F
  have hme : Measurable (fun y => f (T y)) := f.continuous.measurable.comp mT
  simp only [unfoldP _ hme,unfoldR hme] at F
  have pos := (ENNReal.toReal_pos null (measure_ne_top μ A)).ne'
  simpa only [←mul_assoc,mul_inv_cancel₀ pos,one_mul] using F.const_mul (μ A).toReal

/-- If the finite-window telescope tends to zero on every mark event,
invariance holds for almost every conditional limiting law. The continuity
hypothesis is needed only at its typical points. -/
theorem MarkedSampleLimit.invariant {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Yₙ : ℕ → Ω → Y} (my : ∀ n, Measurable (Yₙ n)) {k : ℕ → ℕ} (mono : StrictMono k)
    {Q : Kernel Z Y} [IsMarkovKernel Q] (lim : MarkedSampleLimit μ z Yₙ k Q)
    {T : Y → Y} (mT : Measurable T) (cont : ∀ᵐ a ∂μ.map z, ∀ᵐ y ∂Q a, ContinuousAt T y)
    (shift : ∀ E : Set Z, MeasurableSet E → ∀ f : Y →ᵇ ℝ,
      Tendsto (fun n => (∫ x in z ⁻¹' E, f (T (Yₙ n x)) ∂μ) - ∫ x in z ⁻¹' E, f (Yₙ n x) ∂μ)
        atTop (𝓝 0)) :
    ∀ᵐ a ∂μ.map z, MeasurePreserving T (Q a) (Q a) := by
  let m := μ.map z
  letI : IsProbabilityMeasure m := isProbabilityMeasure_map mz.aemeasurable
  let J := m ⊗ₘ Q
  have one (f : C(Y,ℝ)) : ∀ᵐ a ∂m, (∫ y, f y ∂(Q a).map T) = ∫ y, f y ∂Q a := by
    let g := BoundedContinuousFunction.mkOfCompact f
    have ig (V : Kernel Z Y) [IsMarkovKernel V] : Integrable (fun a => ∫ y, f y ∂V a) m := by
      apply (integrable_const ‖g‖).mono' f.continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      apply Eventually.of_forall; intro a
      simpa using norm_integral_le_of_norm_le_const (μ := V a) (Eventually.of_forall g.norm_coe_le_norm)
    letI : IsMarkovKernel (Q.map T) := Kernel.IsMarkovKernel.map Q mT
    have igT := ig (Q.map T)
    simp only [Kernel.map_apply _ mT] at igT
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ igT (ig Q)
    intro E me _
    have new := lim.map_event μ mz my mT cont me g
    have old := lim.map_event μ mz my measurable_id (ae_of_all _ fun _ => ae_of_all _ fun _ => continuousAt_id) me g
    have dif := (new.sub old)
    have zero := (shift E me g).comp mono.tendsto_atTop
    have eq := sub_eq_zero.mp (tendsto_nhds_unique dif zero)
    have split (t : Y → Y) (mt : Measurable t) :
        (∫ p : Z × Y in Prod.fst ⁻¹' E, g (t p.2) ∂J) = ∫ a in E, ∫ y, g (t y) ∂Q a ∂m := by
      have i : Integrable (fun p : Z × Y => g (t p.2)) J := (integrable_const ‖g‖).mono'
        (g.continuous.measurable.comp (mt.comp measurable_snd)).aestronglyMeasurable
        (Eventually.of_forall fun _ => g.norm_coe_le_norm _)
      rw [←prod_univ,Measure.setIntegral_compProd me MeasurableSet.univ i.integrableOn]
      simp only [Measure.restrict_univ]
    change (∫ p : Z × Y in Prod.fst ⁻¹' E, g (T p.2) ∂J) =
      (∫ p : Z × Y in Prod.fst ⁻¹' E, g (id p.2) ∂J) at eq
    rw [split T mT,split id measurable_id] at eq
    simp only [integral_map mT.aemeasurable f.continuous.aestronglyMeasurable]
    exact eq
  obtain ⟨u,du⟩ := exists_dense_seq C(Y,ℝ)
  filter_upwards [ae_all_iff.2 (fun n => one (u n))] with a ha
  haveI : IsProbabilityMeasure ((Q a).map T) := isProbabilityMeasure_map mT.aemeasurable
  have all := du.equalizer (test_integral_lipschitz ((Q a).map T)).continuous
    (test_integral_lipschitz (Q a)).continuous (funext ha)
  exact ⟨mT,ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => congrFun all f.toContinuousMap)⟩

end Takagi
