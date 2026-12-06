import Takagi.EmpiricalPhase

/-! At zero phase and, more generally, for a starting phase in the physical
group, the whole sequence of empirical probabilities converges to Haar.
Open return tests therefore give actual lower bounds on visit frequencies. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

local instance phaseGroupMeasurable (b : ℝ) : MeasurableSpace (orbitGroup b) := borel _
local instance (b : ℝ) : BorelSpace (orbitGroup b) := ⟨rfl⟩
local instance (b : ℝ) : (orbitHaar b).IsAddHaarMeasure := by unfold orbitHaar; infer_instance
local instance (b : ℝ) : IsProbabilityMeasure (orbitHaar b) := ⟨Measure.addHaarMeasure_self⟩

/-- Haar probability on the physical orbit closure, regarded as a measure on
the ambient bilateral torus. -/
def physicalHaar (b : ℝ) : ProbabilityMeasure PhaseSpace :=
  ⟨(orbitHaar b).map Subtype.val,isProbabilityMeasure_map continuous_subtype_val.measurable.aemeasurable⟩

theorem shift_mem_orbitGroup {b : ℝ} (hb : b≠0) {V : PhaseSpace} (hV : V ∈ orbitGroup b) (j : ℕ) :
    (fun k : ℤ => V (k+j)) ∈ orbitGroup b := by
  let T (z : PhaseSpace) (k : ℤ) := z (k+j)
  have cont : Continuous T := continuous_pi fun k => continuous_apply (k+j)
  have incl : range (translationOrbit b) ⊆ T ⁻¹' (orbitGroup b : Set PhaseSpace) := by
    rintro z ⟨x,rfl⟩
    have eq : T (translationOrbit b x) = translationOrbit b (b^j*x) := by
      funext k
      change ((b^(k+(j:ℤ))*x:ℝ):PhaseCircle) = ((b^k*(b^j*x):ℝ):PhaseCircle)
      rw [zpow_add₀ hb,zpow_natCast,mul_assoc]
    change T (translationOrbit b x) ∈ orbitGroup b
    rw [eq]; exact (translationOrbit b).range.le_topologicalClosure ⟨_,rfl⟩
  exact closure_minimal incl ((translationOrbit b).range.isClosed_topologicalClosure.preimage cont) hV

/-- Every starting phase in the physical group is Haar-equidistributed in
the true scale windows for almost every horizontal input on any unit interval. -/
theorem physical_window_tendsto_haar {b A B : ℝ} (hb : 1<b) (hB : 0<B) (hBA : B<A)
    {V : PhaseSpace} (hV : V ∈ orbitGroup b) (v : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)),
      Tendsto (physicalWindowLaw b A B V x) atTop (𝓝 (physicalHaar b)) := by
  let l := windowStart A
  let r := windowStop B
  let ψ (j : ℕ) (k : ℤ) := V (k+j)
  obtain ⟨hl,hr,order,_,_,left,right⟩ := physical_window_rates hB hBA
  have ae := phase_window_haar_comparison b b hb ψ l r hl hr (order.mono (fun _ h => h.le)) left right v
  filter_upwards [ae] with x test
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  let g : C(PhaseSpace,ℂ) := ⟨fun z => (f z:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  let M := ∫ z : orbitGroup b, f z.val ∂orbitHaar b
  have mean (j : ℕ) : (∫ z : orbitGroup b, g (ψ j+z.val) ∂orbitHaar b)=(M:ℂ) := by
    let a : orbitGroup b := ⟨ψ j,shift_mem_orbitGroup (zero_lt_one.trans hb).ne' hV j⟩
    change (∫ z : orbitGroup b, (f (a+z).val:ℂ) ∂orbitHaar b)=_
    rw [integral_complex_ofReal,integral_add_left_eq_self (fun z : orbitGroup b => f z.val) a]
  have target : (∫ z, f z ∂(physicalHaar b : Measure PhaseSpace))=M := by
    exact integral_map continuous_subtype_val.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [target]
  have H := test g
  simp_rw [mean] at H
  have Z := ((Complex.continuous_re.tendsto 0).comp H).add_const M
  change Tendsto _ _ (𝓝 ((0:ℂ).re+M)) at Z
  rw [Complex.zero_re,zero_add] at Z
  apply Z.congr'
  filter_upwards [order] with k hk
  let S := Finset.Ico (l k) (r k)
  let θ := physicalPhase b V x
  have eq := integral_samplePhase S (Finset.nonempty_Ico.mpr hk) θ f
  change _ = ∫ z, f z ∂(samplePhase S θ : Measure PhaseSpace)
  rw [eq]
  change ((((r k-l k:ℕ):ℂ)⁻¹)*(∑ j ∈ S, ((f (θ j):ℂ)-(M:ℂ)))).re+M = _
  rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]
  simp only [Complex.sub_re,Complex.ofReal_re,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have card : S.card=r k-l k := Nat.card_Ico ..
  rw [card]; field_simp [show ((r k-l k:ℕ):ℝ)≠0 by exact_mod_cast (Nat.sub_pos_of_lt hk).ne']; ring

/-- The prescribed zero phase has one explicit weak limit at every real
base greater than one. -/
theorem zero_phase_window_tendsto_haar {b A B : ℝ} (hb : 1<b) (hB : 0<B) (hBA : B<A) (v : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)),
      Tendsto (physicalWindowLaw b A B 0 x) atTop (𝓝 (physicalHaar b)) :=
  physical_window_tendsto_haar hb hB hBA (orbitGroup b).zero_mem v

/-- At transcendental bases the physical group is the whole torus, so the
same limit holds for every prescribed phase. -/
theorem transcendental_window_tendsto_haar {b A B : ℝ} (hb : 1<b) (tr : Transcendental ℤ b)
    (hB : 0<B) (hBA : B<A) (V : PhaseSpace) (v : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)),
      Tendsto (physicalWindowLaw b A B V x) atTop (𝓝 (physicalHaar b)) := by
  apply physical_window_tendsto_haar hb hB hBA _ v
  rw [transcendental_orbitGroup_eq_top (zero_lt_one.trans hb).ne' tr]
  trivial

open scoped Classical in
/-- Every open test with a sufficiently high Haar probability has a high
actual visit frequency throughout all sufficiently large windows. One
full-measure set of points works for all open sets and thresholds. -/
theorem physical_window_open_visits {b A B : ℝ} (hb : 1<b) (hB : 0<B) (hBA : B<A)
    {V : PhaseSpace} (hV : V ∈ orbitGroup b) (v : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ G : Set PhaseSpace, IsOpen G →
    ∀ t : ℝ≥0∞, t < (physicalHaar b : Measure PhaseSpace) G →
    ∀ᶠ k in atTop,
      let S := Finset.Ico (windowStart A k) (windowStop B k)
      t < (((S.filter (fun j => physicalPhase b V x j ∈ G)).card : ℝ≥0∞) / S.card) := by
  classical
  letI : MetricSpace PhaseSpace := TopologicalSpace.metrizableSpaceMetric PhaseSpace
  filter_upwards [physical_window_tendsto_haar hb hB hBA hV v] with x lim
  intro G op t mass
  have lower := eventually_lt_of_lt_liminf (mass.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim op))
  obtain ⟨_,_,order,_⟩ := physical_window_rates hB hBA
  filter_upwards [lower,order] with k freq hk
  let S := Finset.Ico (windowStart A k) (windowStop B k)
  have hn : S.Nonempty := Finset.nonempty_Ico.mpr hk
  let θ := physicalPhase b V x
  change t < (samplePhase S θ : Measure PhaseSpace) G at freq
  simp only [samplePhase,dif_pos hn] at freq
  change t < (Measure.map θ (PMF.uniformOfFinset S hn).toMeasure) G at freq
  rw [Measure.map_apply (measurable_of_countable (f := θ)) op.measurableSet,
    PMF.toMeasure_uniformOfFinset_apply hn _ ((measurable_of_countable (f := θ)) op.measurableSet)] at freq
  exact freq

/-- The physical Haar law itself preserves the phase shift and all physical
translations. Both assertions follow from the same zero-phase window law. -/
theorem physicalHaar_stationary {b : ℝ} (hb : 1<b) :
    MeasurePreserving phaseShift (physicalHaar b : Measure PhaseSpace) (physicalHaar b) ∧
    ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val)
      (physicalHaar b : Measure PhaseSpace) (physicalHaar b) := by
  have invariant := physical_window_stationarity (A := 2) (B := 1) hb zero_lt_one (by norm_num) 0 0
  have converges := zero_phase_window_tendsto_haar (A := 2) (B := 1) hb zero_lt_one (by norm_num) 0
  obtain ⟨_,_,test,lim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioc (0:ℝ) (0+1)) ≠ 0 by simp [Real.volume_Ioc]) (invariant.and converges)
  exact test _ lim.mapClusterPt

open scoped Classical in
/-- For starts in the physical group, a stationary return estimate selects
one positive block length for almost every input and all sufficiently large
physical windows. The block length does not depend on the input. -/
theorem haar_stationary_window_transfer {b lam A B : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (hB : 0<B) (hBA : B<A) {V : PhaseSpace} (hV : V ∈ orbitGroup b)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (unit : ∀ᵐ x ∂ρ, x ∈ Icc 0 1)
    (radii : ℕ → ℝ) (cap : ℕ → ℝ≥0∞)
    (localMass : ∀ᵐ z ∂ρ.prod (physicalHaar b : Measure PhaseSpace), ∀ᶠ n in atTop,
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam z.2 y-torusHeight b lam z.2 z.1| ≤ radii n}
        < cap n) (t : ℝ≥0∞) (ht : t<1) (v : ℝ) :
    ∃ m>0, ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ᶠ k in atTop,
      let S := Finset.Ico (windowStart A k) (windowStop B k)
      t < (((S.filter (fun j => physicalPhase b V x j ∈ returnPhases b lam (radii m) (cap m))).card : ℝ≥0∞) /
        S.card) := by
  have inv := (physicalHaar_stationary hb).2
  have rate := stationary_good_scale_mass hb hs h1 ρ (physicalHaar b) unit radii cap
    (fun x => inv ⟨translationOrbit b x,(translationOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩) localMass
  obtain ⟨m,hm,mass⟩ := ((eventually_gt_atTop 0).and (rate.eventually (lt_mem_nhds ht))).exists
  refine ⟨m,hm,?_⟩
  filter_upwards [physical_window_open_visits hb hB hBA hV v] with x test
  exact test _ (isOpen_returnPhases hb hs h1 _ _) t mass

end Takagi
