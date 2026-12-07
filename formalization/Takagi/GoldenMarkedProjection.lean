import Takagi.EventWindowTransfer
import Takagi.MarkedWu

/-! The golden projection estimate on the same marked CP limit as the
one-bit entropy and component lower estimates. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- State of the physical phase at the horizontal coordinate of the marked point. -/
def goldenCenterPhase (z : ProjectionMark ParentObservation) : PhaseSpace :=
  z.1.1.1.1+translationOrbit goldenRatio (z.2 0)

theorem measurable_goldenCenterPhase : Measurable goldenCenterPhase := by
  have ct : Continuous (translationOrbit goldenRatio) := continuous_pi fun j =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  exact measurable_fst.fst.fst.fst.add (ct.measurable.comp ((measurable_pi_apply 0).comp measurable_snd))

/-- The conditional fixed-direction projection estimate on each mark event of
the original golden limit, with the dimension and the subsequence of the lower bound. -/
def GoldenMarkedEstimate {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) (η : ProbabilityMeasure PhaseSpace) : Prop :=
    let b := goldenRatio
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let len (n : ℕ) := n*n-1
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let M := (windowDepthLaw len).prod P
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    let a (p : ShiftedPlanarSource) := planarGridOrigin p.2
    let u (p : ShiftedPlanarSource) := planarSample b lam p.1
    let w (n : ℕ) (p : ShiftedPlanarSource) := prefixGraphState b (N n) p.1
    let mark (p : ShiftedPlanarSource) := ((s p,a p),u p)
    let Z := mark ∘ Prod.snd
    let Y n := sampledWindowPair P len s a u (w n) n
    ∃ (t : ℝ) (A : PhaseSpace × ℝ → ℝ) (k : ℕ → ℕ) (Q : Kernel _ PlanarPair), 0<t ∧ t≤1 ∧
      HeightLowerForLaw b lam η t ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel one_lt_gold hs h1 (parentObservation b 0 z)).real
        (ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧ Measurable A ∧ StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
      (∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) ∧
      Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q) ∧
      Tendsto (fun l => ∫ p, blockDeficit t l p.2 ∂(M.map Z ⊗ₘ Q)) atTop (𝓝 0) ∧
      (∀ᵐ z ∂M.map Z, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧ ∀ᵐ a ∂ω, ∀ e ∈ 𝓝 a,
        ((volume.restrict (ball (0:ℝ) 1)).map (fun v => A (goldenCenterPhase z,v))) e≠0) ∧
      ∀ (v q : ℝ), |v|≤1 → ∀ (l m : ℕ) (B : Set (ProjectionMark ParentObservation)), MeasurableSet B →
        (∀ z ∈ B, |A (goldenCenterPhase z,v)|≤m ∧ |q-A (goldenCenterPhase z,v)|≤((2:ℝ)^((l+1)+3))⁻¹) →
        (∫ p in Prod.fst ⁻¹' B, projectedInformation l q p.2.1 * depthCost l ∂(M.map Z ⊗ₘ Q)) ≤
          (M.map Z).real B * (((l+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ))

theorem golden_marked_estimate_for_law {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws goldenRatio) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) : GoldenMarkedEstimate hs h1 η := by
  unfold GoldenMarkedEstimate
  intro b N len P₀ P M s a u w mark Z Y
  obtain ⟨t,A,tp,t1,lower,rate,mA,support,est⟩ := golden_event_estimate_for_law hs h1 η stat erg
  obtain ⟨t',_,_,rate',k,Q,mk,mQ,lim,prop,mean,deficit,_⟩ := takagi_planar_cp_lower one_lt_gold hs h1 η stat erg
  obtain ⟨x,hx⟩ := (rate.and rate').exists
  have eq : t=t' := tendsto_nhds_unique hx.1 hx.2
  subst t'
  letI := mQ
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable a := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample one_lt_gold hs h1).comp measurable_fst
  have mm : Measurable mark := (ms.prodMk ma).prodMk mu
  have mz : Measurable Z := mm.comp measurable_snd
  have mw (n : ℕ) : Measurable (w n) :=
    (((measurable_parentObservation b (N n)).prodMk ((prefixInputOrigin_wholePast b (N n)).mono (wholePast_le b (N n)) le_rfl))).comp measurable_fst
  have marginal : M.map Z=P.map mark := by
    change M.map (mark ∘ Prod.snd)=_; rw [←Measure.map_map mm measurable_snd]; simp [M]
  have good : MeasurableSet {p : ℝ × ℝ | 0≤p.1 ∧ p.1<p.2 ∧ p.2≤1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  letI : StandardBorelSpace PositiveInterval := good.standardBorel
  letI : StandardBorelSpace ParentObservation :=
    @StandardBorelSpace.prod (PhaseSpace × ℝ) _ PositiveInterval _
      (@StandardBorelSpace.prod PhaseSpace _ ℝ _ inferInstance inferInstance) inferInstance
  refine ⟨t,A,k,Q,tp,t1,lower,rate,mA,mk,mQ,lim,prop,mean,deficit,?_,?_⟩
  · rw [marginal]
    let ν := (volume.restrict (Ico (0:ℝ) 1) : Measure ℝ)
    letI : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
    have fstP : MeasurePreserving (Prod.fst : ShiftedPlanarSource → _) P P₀ := ⟨measurable_fst,by simp [P]⟩
    have H := (translated_phase_sampling b η stat ν).comp ((trajectory_phase_input η stat 0).comp fstP)
    have mp : MeasurePreserving goldenCenterPhase (P.map mark) (η : Measure PhaseSpace) :=
      ⟨measurable_goldenCenterPhase,by rw [Measure.map_map measurable_goldenCenterPhase mm]; exact H.map_eq⟩
    exact mp.quasiMeasurePreserving.ae support
  · intro v q hv l m B mb inside
    let E := mark ⁻¹' B
    have me : MeasurableSet E := mm mb
    have mass : (M.map Z) B=P E := by rw [marginal,Measure.map_apply mm mb]
    by_cases ne : P E=0
    · have zero : (M.map Z ⊗ₘ Q) (Prod.fst ⁻¹' B)=0 := by
        rw [←Measure.map_apply measurable_fst mb]
        change (M.map Z ⊗ₘ Q).fst B=0
        rw [Measure.fst_compProd,mass,ne]
      rw [Measure.restrict_eq_zero.mpr zero,integral_zero_measure,Measure.real,mass,ne]
      simp
    · have typical := (ae_restrict_mem (μ := P) me).mono (fun x hx => inside (mark x) hx)
      have bound := est v hv E me ne m (typical.mono fun _ h => h.1) w mw
      have fixed := bound.2 q (l+1) (typical.mono fun _ h => h.2)
      have H := marked_event_projection_transfer P ms ma mu w mw mb q l
        (((l+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ)) ne fixed mk lim
      simpa only [Measure.real,mass] using H

theorem golden_marked_projection_upper {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) : GoldenMarkedEstimate hs h1 (physicalHaar goldenRatio) :=
  golden_marked_estimate_for_law hs h1 (physicalHaar goldenRatio) (physicalHaar_stationary one_lt_gold) (physicalHaar_ergodic one_lt_gold)

end Takagi
