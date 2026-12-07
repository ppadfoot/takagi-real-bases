import Takagi.ExternalEventHeight
import Takagi.ExternalProjectedMean

/-! Scalar and projected entropy on the golden Haar, input and shifted-grid source,
localized to positive events of bounded derivative. The projected estimate uses a
fixed direction approximating the derivative at the specified resolution. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

/-- Scalar and projected bounds at the given common exponent and slope field. -/
def GoldenEventBoundsFor (η : ProbabilityMeasure PhaseSpace) (lam t : ℝ) (A : PhaseSpace × ℝ → ℝ) : Prop :=
    let b := goldenRatio
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    let V (p : ShiftedPlanarSource) := (s p).1.1
    let X (p : ShiftedPlanarSource) := timeInput 0 p.1
    let o (p : ShiftedPlanarSource) := planarGridOrigin p.2
    let u (p : ShiftedPlanarSource) := planarSample b lam p.1
      ∀ (w : ℝ), |w|≤1 → ∀ (E : Set ShiftedPlanarSource), MeasurableSet E → ∀ (nonzero : P E≠0),
      ∀ m : ℕ, (∀ᵐ p ∂P.restrict E, |A (V p+translationOrbit b (X p),w)|≤m) →
      let Q := ProbabilityTheory.cond P E
      let T : PhaseSpace := fun j => ((goldenConj^j*w:ℝ):PhaseCircle)
      let Y p := torusHeight b lam (V p+T) (X p)
      let label := E.indicator (fun _ => (1:ℕ))
      let j k p := scalarAddress k (Y p)
      ∀ {W : Type*} [MeasurableSpace W] (pastRecord : ℕ → ShiftedPlanarSource → W),
        (∀ n, Measurable (pastRecord n)) →
        let data n k p := ((((s p,label p),o p),translatedCell (o p) (u p) k),pastRecord n p)
        let score n k l (L : ℝ) p := min L
          (-Real.log ((condDistrib (j (k+l)) (data n k) Q (data n k p)).real {j (k+l) p}))
        (∀ (l : ℕ) (L ε : ℝ), 0≤L → 0<ε → ∀ᶠ n : ℕ in atTop,
          (∑ i ∈ Finset.range (n*n), ∫ p, score n (n+i) l L p ∂Q)/(n:ℝ)^2
            ≤ l*(t*Real.log 2)+(2*(m+2)+1:ℕ)+ε) ∧
        (∀ (q : ℝ) (l : ℕ), (∀ᵐ p ∂P.restrict E,
          |q-A (V p+translationOrbit b (X p),w)|≤((2:ℝ)^(l+3))⁻¹) →
          let v k p := translatedCellPoint (o p) (u p) k
          let pair n k := (letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure nonzero; conditionalWindowPair Q (data n k) (v k))
          ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
            (∑ i ∈ Finset.range (n*n), ∫ p, projectedInformation l q (pair n (n+i) p).1 * depthCost l ∂Q)/(n:ℝ)^2
              ≤ (l+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ)+ε)

abbrev GoldenEventBounds.{u} := GoldenEventBoundsFor.{u} (physicalHaar goldenRatio)

set_option maxHeartbeats 850000 in
/-- Scalar entropy and resampled projected entropy, on the same golden source conditioned on a positive event. -/
theorem golden_event_estimate_for_law {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws goldenRatio) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    let b := goldenRatio
    ∃ (t : ℝ) (A : PhaseSpace × ℝ → ℝ), 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam η t ∧
      (∀ᵐ z ∂intervalSourceLaw (η : Measure PhaseSpace), Tendsto (fun r : ℝ =>
        Real.log ((parentHeightKernel one_lt_gold hs h1 (parentObservation b 0 z)).real (ball (sampledHeight b lam z) r))/Real.log r)
          (𝓝[>] 0) (𝓝 t)) ∧ Measurable A ∧
      (∀ᵐ v ∂(η : Measure PhaseSpace), ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ a ∂ω, ∀ e ∈ 𝓝 a, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (v,w))) e ≠ 0) ∧
      GoldenEventBoundsFor η lam t A := by
  classical
  intro b
  obtain ⟨t,t0,t1,lower,parent,reference⟩  := stationary_external_event_height_with_rate one_lt_gold hs h1 η stat erg
  obtain ⟨A,mA,der,support⟩ := golden_sampled_derivative_for_law hs h1 η stat
  refine ⟨t,A,t0,t1,lower,parent,mA,support,?_⟩
  unfold GoldenEventBoundsFor
  intro b' P₀ P s V X o u w hw E mE ep m size Q T Y label j W mW pastRecord mp data score
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure ep
  have phys : T ∈ orbitGroup b := by
    have bridge (j : ℤ) : (((w:ℂ)*(goldenConj:ℂ)^j).re)=goldenConj^j*w := by
      rw [←Complex.ofReal_zpow,←Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
    simpa only [bridge,T,b] using golden_conjugate_phases (w:ℂ)
  have ml : Measurable label := measurable_const.indicator mE
  let S p := (s p,label p)
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have mS : Measurable S := ms.prodMk ml
  have mo : Measurable o := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample one_lt_gold hs h1).comp measurable_fst
  let F (z : (ParentObservation × ℕ) × ℝ) :=
    torusHeight b lam (z.1.1.1.1+T) z.2-torusHeight b lam z.1.1.1.1 z.2
  have mv : Measurable (fun z : (ParentObservation × ℕ) × ℝ => z.1.1.1.1) :=
    measurable_fst.fst.fst.fst
  have mh := measurable_torusHeight one_lt_gold hs h1
  have mt (T' : PhaseSpace) : Measurable (fun z : (ParentObservation × ℕ) × ℝ =>
      torusHeight b lam (z.1.1.1.1+T') z.2) := by
    have m1 : Measurable (fun z : (ParentObservation × ℕ) × ℝ => z.1.1.1.1+T') := mv.add_const T'
    have m2 : Measurable (Prod.snd : ((ParentObservation × ℕ) × ℝ) → ℝ) := measurable_snd
    have H := mh.comp (m1.prodMk m2)
    exact H
  have base : Measurable (fun z : (ParentObservation × ℕ) × ℝ =>
      torusHeight b lam z.1.1.1.1 z.2) := by simpa only [add_zero] using mt 0
  have mF : Measurable F := (mt T).sub base
  have minput : Measurable X := (timeInput_measurable 0).comp measurable_fst
  have phaseMeas : Measurable (fun p : ShiftedPlanarSource => V p+T) := ms.fst.fst.add_const T
  have my0 := mh.comp (phaseMeas.prodMk minput)
  have my : Measurable Y := my0
  have dx (p : ShiftedPlanarSource) : u p 0=X p := by simp [u,X,planarSample,planarCoordinates]
  have dy (p : ShiftedPlanarSource) : u p 1=torusHeight b lam (V p) (X p) := by
    simp [b,b',u,X,V,s,planarSample,planarCoordinates,sampledHeight,Function.comp_def,parentObservation]
  have equal : (fun p => u p 1+F (S p,u p 0))=Y := funext fun p => by
    rw [dx,dy]; dsimp only [F,Y,S,V]; ring
  obtain ⟨R,κ,markov,r0,bound,joint,rate⟩ := reference T phys label ml
  letI := markov
  let B : Set (ParentObservation × ℕ) := {z | z.2=1}
  have mb : MeasurableSet B := measurable_snd (measurableSet_singleton 1)
  have pre : S ⁻¹' B=E := by
    ext p; change label p=1 ↔ p ∈ E
    by_cases h : p ∈ E <;> simp [label,h]
  have jointQ : Q.map (fun p => (S p,Y p))=Q.map S ⊗ₘ κ := by
    have J := conditional_joint_on_recorded_event P mS my κ joint mb
    simpa only [pre] using J
  have ac : Q ≪ P := cond_absolutelyContinuous
  let ν := (volume.restrict (Ico (0:ℝ) 1) : Measure ℝ)
  letI : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have fp : MeasurePreserving (Prod.fst : ShiftedPlanarSource → _) P P₀ := ⟨measurable_fst,by simp [P]⟩
  have gp : MeasurePreserving (fun p => (V p,X p)) P ((η : Measure PhaseSpace).prod ν) :=
    (trajectory_phase_input η stat 0).comp fp
  have sampled := gp.quasiMeasurePreserving.ae (der w hw ν)
  have qs : ∀ᵐ p ∂Q, |A (V p+translationOrbit b (X p),w)|≤m :=
    Measure.AbsolutelyContinuous.ae_le (Measure.AbsolutelyContinuous.rfl.smul_left _) size
  have df : ∀ᵐ p ∂Q, ∃ a : ℝ, |a|≤m ∧ HasDerivAt (fun h => F (S p,h)) a (u p 0) := by
    filter_upwards [ac.ae_le sampled,qs] with p hp hm
    exact ⟨_,hm,hp⟩
  have point (p : ShiftedPlanarSource) : u p 1+F (S p,u p 0)=Y p := congrFun equal p
  constructor
  · intro l L ε hL epos
    have H := differentiable_external_window_entropy Q mS mu mo pastRecord mp mF m df κ r0 t1 bound
    dsimp only at H
    simp only [point] at H
    exact H jointQ (ac.ae_le rate) l L ε hL epos
  · intro q l close v pair ε ep'
    have qc : ∀ᵐ p ∂Q, |q-A (V p+translationOrbit b (X p),w)|≤((2:ℝ)^(l+3))⁻¹ :=
      Measure.AbsolutelyContinuous.ae_le (Measure.AbsolutelyContinuous.rfl.smul_left _) close
    have dA : ∀ᵐ p ∂Q, HasDerivAt (fun h => F (S p,h)) (A (V p+translationOrbit b (X p),w)) (u p 0) :=
      ac.ae_le sampled
    have H := differentiable_external_projected_window Q mS mu mo pastRecord mp mF dA m qs κ r0 t1 bound q l qc
    dsimp only at H
    simp only [point] at H
    exact H jointQ (ac.ae_le rate) ε ep'

theorem golden_external_event_projection_with_rate {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let η := physicalHaar b
    ∃ (t : ℝ) (A : PhaseSpace × ℝ → ℝ), 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam η t ∧
      (∀ᵐ z ∂intervalSourceLaw (η : Measure PhaseSpace), Tendsto (fun r : ℝ =>
        Real.log ((parentHeightKernel one_lt_gold hs h1 (parentObservation b 0 z)).real (ball (sampledHeight b lam z) r))/Real.log r)
          (𝓝[>] 0) (𝓝 t)) ∧ Measurable A ∧
      (∀ᵐ v ∂(η : Measure PhaseSpace), ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ a ∂ω, ∀ e ∈ 𝓝 a, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (v,w))) e ≠ 0) ∧
      GoldenEventBounds lam t A :=
  golden_event_estimate_for_law hs h1 (physicalHaar goldenRatio) (physicalHaar_stationary one_lt_gold) (physicalHaar_ergodic one_lt_gold)

set_option maxHeartbeats 850000 in
/-- Scalar entropy and resampled projected entropy, on the same golden source conditioned on a positive event. -/
theorem golden_external_event_projection {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let η := physicalHaar b
    ∃ (t : ℝ) (A : PhaseSpace × ℝ → ℝ), 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam η t ∧ Measurable A ∧
      (∀ᵐ v ∂(η : Measure PhaseSpace), ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ a ∂ω, ∀ e ∈ 𝓝 a, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (v,w))) e ≠ 0) ∧
      GoldenEventBounds lam t A := by
  obtain ⟨t,A,h0,ht,lo,_,mA,supp,est⟩ := golden_external_event_projection_with_rate hs h1
  exact ⟨t,A,h0,ht,lo,mA,supp,est⟩

set_option maxHeartbeats 850000 in
theorem golden_external_event_window {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let η := physicalHaar b
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    let V (p : ShiftedPlanarSource) := (s p).1.1
    let X (p : ShiftedPlanarSource) := timeInput 0 p.1
    let o (p : ShiftedPlanarSource) := planarGridOrigin p.2
    let u (p : ShiftedPlanarSource) := planarSample b lam p.1
    ∃ (t : ℝ) (A : PhaseSpace × ℝ → ℝ), 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam η t ∧ Measurable A ∧
      (∀ᵐ v ∂(η : Measure PhaseSpace), ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ a ∂ω, ∀ e ∈ 𝓝 a, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (v,w))) e ≠ 0) ∧
      ∀ (w : ℝ), |w|≤1 → ∀ (E : Set ShiftedPlanarSource), MeasurableSet E → P E≠0 →
      ∀ m : ℕ, (∀ᵐ p ∂P.restrict E, |A (V p+translationOrbit b (X p),w)|≤m) →
      let Q := ProbabilityTheory.cond P E
      let T : PhaseSpace := fun j => ((goldenConj^j*w:ℝ):PhaseCircle)
      let Y p := torusHeight b lam (V p+T) (X p)
      let label := E.indicator (fun _ => (1:ℕ))
      let j k p := scalarAddress k (Y p)
      ∀ {W : Type*} [MeasurableSpace W] (pastRecord : ℕ → ShiftedPlanarSource → W),
        (∀ n, Measurable (pastRecord n)) →
        let data n k p := ((((s p,label p),o p),translatedCell (o p) (u p) k),pastRecord n p)
        let score n k l (L : ℝ) p := min L
          (-Real.log ((condDistrib (j (k+l)) (data n k) Q (data n k p)).real {j (k+l) p}))
        ∀ (l : ℕ) (L ε : ℝ), 0≤L → 0<ε → ∀ᶠ n : ℕ in atTop,
          (∑ i ∈ Finset.range (n*n), ∫ p, score n (n+i) l L p ∂Q)/(n:ℝ)^2
            ≤ l*(t*Real.log 2)+(2*(m+2)+1:ℕ)+ε := by
  intro b η P₀ P s V X o u
  obtain ⟨t,A,ht,h1t,hL,mA,supp,est⟩ := golden_external_event_projection hs h1
  refine ⟨t,A,ht,h1t,hL,mA,supp,?_⟩
  intro w hw E mE ep m size Q T Y label j W mW pastRecord mp data score
  exact (est w hw E mE ep m size pastRecord mp).1

end Takagi
