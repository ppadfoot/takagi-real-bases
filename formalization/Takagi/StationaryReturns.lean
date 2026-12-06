import Takagi.PhaseHeightDimension

/-! The return mass in the exact graph square formula, at the distinguished
height zero of a stationary phase. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

def phaseReturnMass (b lam : ℝ) (V : PhaseSpace) (r : ℝ) : ℝ≥0∞ :=
  volume {u : ℝ | |u|≤1 ∧ |torusHeight b lam V u|≤r}

theorem measurable_phaseReturnMass {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (r : ℝ) :
    Measurable (fun V => phaseReturnMass b lam V r) :=
  measurable_of_Iio (fun c => (isOpen_returnPhases hb hs h1 r c).measurableSet)

theorem translated_phase_sampling (b : ℝ) (μ : ProbabilityMeasure PhaseSpace) (hμ : μ∈stationaryLaws b)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : PhaseSpace × ℝ => z.1+translationOrbit b z.2)
      ((μ : Measure PhaseSpace).prod ρ) (μ : Measure PhaseSpace) := by
  let T (z : ℝ × PhaseSpace) := z.2+translationOrbit b z.1
  have ct : Continuous (translationOrbit b) := continuous_pi fun j =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  have mT : Measurable T := (continuous_snd.add (ct.comp continuous_fst)).measurable
  have pr : MeasurePreserving T (ρ.prod (μ : Measure PhaseSpace)) (μ : Measure PhaseSpace) := by
    refine ⟨mT,?_⟩
    ext E he
    rw [Measure.map_apply mT he,Measure.prod_apply (mT he)]
    have inside (x : ℝ) : (μ : Measure PhaseSpace) (Prod.mk x ⁻¹' (T ⁻¹' E))=μ.val E :=
      (hμ.2 ⟨translationOrbit b x,(translationOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩).measure_preimage he.nullMeasurableSet
    simp only [inside,lintegral_const,measure_univ,mul_one]; rfl
  exact pr.comp Measure.measurePreserving_swap

private theorem centered_return_mass {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (V : PhaseSpace) (x r : ℝ) :
    phaseReturnMass b lam (V+translationOrbit b x) r =
      ((volume.restrict (Icc (x-1) (x+1))).map (torusHeight b lam V)) (closedBall (torusHeight b lam V x) r) := by
  let U (j : ℤ) := phaseLift (V j)
  have lifts : (fun j => (U j : PhaseCircle))=V := funext (fun j => (phaseLift_spec _).2)
  have tv : (fun j => (physical U b x j : PhaseCircle))=V+translationOrbit b x := by
    funext j; change ((U j+b^j*x:ℝ):PhaseCircle)=V j+_
    rw [AddCircle.coe_add,(phaseLift_spec _).2]; rfl
  have mf : Measurable (torusHeight b lam V) := measurable_fixed_height hb hs h1 V
  rw [Measure.map_apply mf measurableSet_closedBall,Measure.restrict_apply (mf measurableSet_closedBall)]
  rw [←tv,phaseReturnMass]
  simp only [torusHeight_of_real]
  change volume (returnSet tent b lam (physical U b x) r)=_
  rw [translated_return_length hb hs h1,←lifts]
  simp only [torusHeight_of_real]
  congr 1; ext y
  simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,mem_closedBall,mem_Icc,torusHeight_of_real]
  change (|y-x|≤1 ∧ _) ↔ (dist (height tent b lam U y) (height tent b lam U x)≤r ∧ x-1≤y ∧ y≤x+1)
  rw [Real.dist_eq,abs_le]
  constructor <;> rintro ⟨ha,hb'⟩
  · exact ⟨hb',by linarith [ha.1],by linarith [ha.2]⟩
  · exact ⟨⟨by linarith [hb'.1],by linarith [hb'.2]⟩,ha⟩

private theorem component_return_rate {b lam q t : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (hq : 0<q) (hq1 : q<1) (tp : 0<t) (V : PhaseSpace) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (pos : ∀ r>0, 0<unitHeightKernel hb hs h1 V (ball (torusHeight b lam V x) r))
    (lim : Tendsto (fun r : ℝ => Real.log (unitHeightKernel hb hs h1 V (ball (torusHeight b lam V x) r)).toReal/Real.log r)
      (𝓝[>] 0) (𝓝 t))
    (lower : ∀ a, 0<a → a<t → ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume {y : ℝ | y∈Icc (-1) 2 ∧ |torusHeight b lam V y-torusHeight b lam V x|≤r}≤ENNReal.ofReal (r^a)) :
    Tendsto (fun n : ℕ => -Real.log (phaseReturnMass b lam (V+translationOrbit b x) (q^n)).toReal/n)
      atTop (𝓝 (t*(-Real.log q))) := by
  let f := torusHeight b lam V
  have mf : Measurable f := measurable_fixed_height hb hs h1 V
  let J := Icc (x-1) (x+1)
  let θ := (volume.restrict J).map f
  let ν := unitHeightKernel hb hs h1 V
  haveI : IsFiniteMeasure (volume.restrict J) := ⟨by simp [J,Real.volume_Icc]⟩
  haveI : IsFiniteMeasure θ := inferInstanceAs (IsFiniteMeasure (Measure.map f (volume.restrict J)))
  have dom (r : ℝ) : ν (ball (f x) r)≤θ (ball (f x) r) := by
    change ((volume.restrict (Icc (0:ℝ) 1)).map f) _≤((volume.restrict J).map f) _
    rw [Measure.map_apply mf measurableSet_ball,Measure.map_apply mf measurableSet_ball]
    exact Measure.restrict_mono_set _ (Icc_subset_Icc (by linarith [hx.2] : x-1≤0) (by linarith [hx.1] : 1≤x+1)) _
  have dim := local_dimension_of_interval_component ν θ (f x) tp zero_lt_one pos
    (fun r _ => by simpa using ENNReal.toReal_mono (measure_ne_top θ _) (dom r)) lim
  have dim' := dim (fun a ha at' => (lower a ha at').mono (fun r H => by
    change ((volume.restrict J).map f) (ball (f x) r)≤_
    rw [Measure.map_apply mf measurableSet_ball,Measure.restrict_apply (mf measurableSet_ball)]
    apply (measure_mono ?_).trans H
    rintro y ⟨hy,hI⟩
    exact ⟨⟨by linarith [hI.1,hx.1],by linarith [hI.2,hx.2]⟩,(show |f y-f x|<r from hy).le⟩))
  simpa only [centered_return_mass hb hs h1] using closed_rate_of_local_dimension θ (f x) hq hq1
    (fun r hr => (pos r hr).trans_le (dom r)) dim'

abbrev ExactStationaryHeight {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (μ : ProbabilityMeasure PhaseSpace) (t : ℝ) : Prop :=
  ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᵐ y ∂unitHeightKernel hb hs h1 V,
    Tendsto (fun r : ℝ => Real.log (unitHeightKernel hb hs h1 V (ball y r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t)

/-- The very same height exponent occurs at the zero centre in the return
length of almost every stationary phase, at any fixed geometric ratio. -/
theorem ergodic_phase_return_rate {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ∈stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam μ t ∧ ExactStationaryHeight hb hs h1 μ t ∧ ∀ q : ℝ, 0<q → q<1 →
      ∀ᵐ W ∂(μ : Measure PhaseSpace), Tendsto (fun n : ℕ => -Real.log (phaseReturnMass b lam W (q^n)).toReal/n)
        atTop (𝓝 (t*(-Real.log q))) := by
  obtain ⟨t,tp,t1,law,exactH⟩ := ergodic_phase_exact_height hb hs h1 μ hμ erg
  refine ⟨t,tp,t1,law,exactH,?_⟩
  intro q hq hq1
  let ρ := volume.restrict (Icc (0:ℝ) 1)
  letI : IsProbabilityMeasure ρ := ⟨by simp [ρ]⟩
  let T (z : PhaseSpace × ℝ) := z.1+translationOrbit b z.2
  have pr := translated_phase_sampling b μ hμ ρ
  let G (W : PhaseSpace) := Tendsto (fun n : ℕ => -Real.log (phaseReturnMass b lam W (q^n)).toReal/n)
    atTop (𝓝 (t*(-Real.log q)))
  have mG : MeasurableSet {W | G W} := measurableSet_tendsto _ (fun n =>
    ((Real.measurable_log.comp (measurable_phaseReturnMass hb hs h1 _).ennreal_toReal).neg.div_const _))
  have good := law
  unfold HeightLowerForLaw at good
  rw [restrict_Ioc_eq_restrict_Icc] at good
  have swapped := Measure.measurePreserving_swap.quasiMeasurePreserving.ae good
  have each := Measure.ae_ae_of_ae_prod swapped
  change ∀ᵐ W ∂(μ : Measure PhaseSpace), G W
  rw [←pr.map_eq,ae_map_iff pr.measurable.aemeasurable mG]
  apply (Measure.ae_prod_iff_ae_ae (pr.measurable mG)).2
  filter_upwards [exactH,each] with V H P
  have mf : Measurable (torusHeight b lam V) := measurable_fixed_height hb hs h1 V
  have typ := ae_of_ae_map (μ := ρ) mf.aemeasurable ((ae_positive_balls (unitHeightKernel hb hs h1 V)).and H)
  filter_upwards [typ,P,self_mem_ae_restrict (μ := volume) measurableSet_Icc] with x D low hx
  exact component_return_rate hb hs h1 hq hq1 tp V hx D.1 D.2 low

end Takagi
