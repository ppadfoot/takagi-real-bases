import Takagi.GoldenHeightOne
import Takagi.CPErgodicDecomposition
import Takagi.ConjugateDirectionMoments
import Takagi.SupportedSliceHeight
import Takagi.ColumnLimit

/-! # A real contracting conjugate of moderate modulus

The golden-ratio argument uses only five properties of the pair (φ, −1/φ):
the base exceeds one, the conjugate contracts, the auxiliary coordinate is
fast (b·λ·|c| < 1), every conjugate translation is a physical phase, and no
positive power of the conjugate is rational. This file states that argument
for an arbitrary pair with these properties. The projection step uses the
slice gain (Lemma B.1) and the Fourier moments of the conjugate direction law
(Lemma B.2); no external theorem is assumed. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- A real direction along a contracting conjugate of the base, fast at the amplitude. -/
structure RealConjugateDirection (b lam c : ℝ) : Prop where
  one_lt : 1 < b
  abs_lt : |c| < 1
  fast : b*(lam*|c|) < 1
  phases : ∀ w : ℝ, (fun j : ℤ => ((c^j*w:ℝ):PhaseCircle)) ∈ orbitGroup b
  irrational : ∀ n : ℕ, 0 < n → Irrational (c^n)

/-- At the real-conjugate ratio, one measurable derivative of the full two-sided
height difference gives a nonatomic probability supported on its
essential direction set, with Fourier moments. -/
theorem realConj_stationary_external_derivative {b lam c : ℝ} (D : RealConjugateDirection b lam c) (hs : b⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) :
    let μ := (η : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ᵐ V ∂μ,
        HasDerivAt (fun h => torusHeight b lam (V+(fun j : ℤ => ((c^j*w:ℝ):PhaseCircle))) h-
          torusHeight b lam V h) (A (V,w)) 0) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) := by
  intro μ
  have hc : |c| < 1 := D.abs_lt
  have lp := (inv_pos.mpr (zero_lt_one.trans D.one_lt)).trans hs
  have bp := mul_pos (zero_lt_one.trans D.one_lt) lp
  obtain ⟨cut,mc,good⟩ := crossing_cutoff b c
  let A (p : PhaseSpace × ℝ) := realConjugateSlope b lam c p.1 (cut p.1) p.2
  refine ⟨A,measurable_realConjugateSlope (inv_pos.mpr bp).le
    ((inv_lt_one₀ bp).2 ((inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans D.one_lt)).1 hs)) mc,?_,?_⟩
  · intro w hw
    have fast : b*(lam*|c|)<1 := D.fast
    have phys : (fun j : ℤ => ((c^j*w:ℝ):PhaseCircle)) ∈ orbitGroup b := D.phases w
    filter_upwards [conjugate_height_difference_derivative D.one_lt hs h1 fast w hw phys
      η stat.2,
      conjugate_future_crossings_finite (zero_lt_one.trans D.one_lt).ne' hc _ stat.2] with V der ok
    exact der (cut V) (fun j hj => good V ok j hj w hw)
  · filter_upwards [conjugate_slope_support_fourier D.one_lt hs hc D.irrational
      η stat.2] with V H
    exact H (cut V)


/-- Physical derivative of the height difference at a sampled horizontal input. -/
theorem realConj_sampled_derivative_for_law {b lam c : ℝ} (D : RealConjugateDirection b lam c) (hs : b⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) :
    let μ := (η : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∀ᵐ p ∂μ.prod ν,
        let V := p.1
        let x := p.2
        let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
        let F t := torusHeight b lam (V+T) t-torusHeight b lam V t
        HasDerivAt F (A (V+translationOrbit b x,w)) x) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) := by
  intro μ
  obtain ⟨A,mA,der,support⟩ := realConj_stationary_external_derivative D hs h1 η stat
  refine ⟨A,mA,?_,support⟩
  intro w hw ν prob
  have tr := translated_phase_sampling b η stat ν
  filter_upwards [tr.quasiMeasurePreserving.ae (der w hw)] with p H
  rcases p with ⟨V,x⟩
  intro _ _ T F
  let W := V+translationOrbit b x
  let a := A (W,w)
  let f h := torusHeight b lam (W+T) h-torusHeight b lam W h
  change HasDerivAt f a 0 at H
  have inc (h : ℝ) : f h=F (x+h)-F x := by
    dsimp only [f,W,F]
    rw [add_right_comm V (translationOrbit b x) T,torus_recenter D.one_lt hs h1,
      torus_recenter D.one_lt hs h1]; ring
  apply hasDerivAt_iff_tendsto_slope_zero.2
  change Tendsto (fun h : ℝ => h⁻¹ • (F (x+h)-F x)) (𝓝[≠] 0) (𝓝 a)
  simpa only [zero_add,inc,add_zero,sub_self,sub_zero] using H.tendsto_slope_zero


/-- Scalar and projected bounds at the given common exponent and slope field. -/
def RealConjEventBoundsFor (b c : ℝ) (η : ProbabilityMeasure PhaseSpace) (lam t : ℝ) (A : PhaseSpace × ℝ → ℝ) : Prop :=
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
      let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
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


set_option maxHeartbeats 850000 in
/-- Scalar entropy and resampled projected entropy, on the same real-conjugate source conditioned on a positive event. -/
theorem realConj_event_estimate_for_law {b lam c : ℝ} (D : RealConjugateDirection b lam c) (hs : b⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    ∃ (t : ℝ) (A : PhaseSpace × ℝ → ℝ), 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam η t ∧
      (∀ᵐ z ∂intervalSourceLaw (η : Measure PhaseSpace), Tendsto (fun r : ℝ =>
        Real.log ((parentHeightKernel D.one_lt hs h1 (parentObservation b 0 z)).real (ball (sampledHeight b lam z) r))/Real.log r)
          (𝓝[>] 0) (𝓝 t)) ∧ Measurable A ∧
      (∀ᵐ v ∂(η : Measure PhaseSpace), ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧
        ∀ᵐ a ∂ω, ∀ e ∈ 𝓝 a, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (v,w))) e ≠ 0) ∧
      RealConjEventBoundsFor b c η lam t A := by
  classical
  obtain ⟨t,t0,t1,lower,parent,reference⟩  := stationary_external_event_height_with_rate D.one_lt hs h1 η stat erg
  obtain ⟨A,mA,der,support⟩ := realConj_sampled_derivative_for_law D hs h1 η stat
  refine ⟨t,A,t0,t1,lower,parent,mA,support,?_⟩
  unfold RealConjEventBoundsFor
  intro P₀ P s V X o u w hw E mE ep m size Q T Y label j W mW pastRecord mp data score
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure ep
  have phys : T ∈ orbitGroup b := D.phases w
  have ml : Measurable label := measurable_const.indicator mE
  let S p := (s p,label p)
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have mS : Measurable S := ms.prodMk ml
  have mo : Measurable o := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample D.one_lt hs h1).comp measurable_fst
  let F (z : (ParentObservation × ℕ) × ℝ) :=
    torusHeight b lam (z.1.1.1.1+T) z.2-torusHeight b lam z.1.1.1.1 z.2
  have mv : Measurable (fun z : (ParentObservation × ℕ) × ℝ => z.1.1.1.1) :=
    measurable_fst.fst.fst.fst
  have mh := measurable_torusHeight D.one_lt hs h1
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
    simp [u,X,V,s,planarSample,planarCoordinates,sampledHeight,Function.comp_def,parentObservation]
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


/-- State of the physical phase at the horizontal coordinate of the marked point. -/
def centerPhase (b : ℝ) (z : ProjectionMark ParentObservation) : PhaseSpace :=
  z.1.1.1.1+translationOrbit b (z.2 0)

theorem measurable_centerPhase (b : ℝ) : Measurable (centerPhase b) := by
  have ct : Continuous (translationOrbit b) := continuous_pi fun j =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  exact measurable_fst.fst.fst.fst.add (ct.measurable.comp ((measurable_pi_apply 0).comp measurable_snd))

/-- The conditional fixed-direction projection estimate on each mark event of
the original real-conjugate limit, with the dimension and the subsequence of the lower bound. -/
def RealConjMarkedEstimate {b lam c : ℝ} (D : RealConjugateDirection b lam c) (hs : b⁻¹<lam) (h1 : lam<1) (η : ProbabilityMeasure PhaseSpace) : Prop :=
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
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel D.one_lt hs h1 (parentObservation b 0 z)).real
        (ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧ Measurable A ∧ StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
      (∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) ∧
      Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q) ∧
      (∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, (∫ p, columnSliceDeficit t m l p.2 ∂(M.map Z ⊗ₘ Q)) ≤ ε) ∧
      (∀ᵐ z ∂M.map Z, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧ ∀ᵐ a ∂ω, ∀ e ∈ 𝓝 a,
        ((volume.restrict (ball (0:ℝ) 1)).map (fun v => A (centerPhase b z,v))) e≠0) ∧
      ∀ (v q : ℝ), |v|≤1 → ∀ (l m : ℕ) (B : Set (ProjectionMark ParentObservation)), MeasurableSet B →
        (∀ z ∈ B, |A (centerPhase b z,v)|≤m ∧ |q-A (centerPhase b z,v)|≤((2:ℝ)^((l+1)+3))⁻¹) →
        (∫ p in Prod.fst ⁻¹' B, projectedInformation l q p.2.1 * depthCost l ∂(M.map Z ⊗ₘ Q)) ≤
          (M.map Z).real B * (((l+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ))

theorem realConj_marked_estimate_for_law {b lam c : ℝ} (D : RealConjugateDirection b lam c) (hs : b⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) : RealConjMarkedEstimate D hs h1 η := by
  unfold RealConjMarkedEstimate
  intro N len P₀ P M s a u w mark Z Y
  obtain ⟨t,A,tp,t1,lower,rate,mA,support,est⟩ := realConj_event_estimate_for_law D hs h1 η stat erg
  obtain ⟨t',_,_,rate',k,Q,mk,mQ,lim,prop,mean,deficit⟩ := takagi_planar_cp_column D.one_lt hs h1 η stat erg
  obtain ⟨x,hx⟩ := (rate.and rate').exists
  have eq : t=t' := tendsto_nhds_unique hx.1 hx.2
  subst t'
  letI := mQ
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable a := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample D.one_lt hs h1).comp measurable_fst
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
    have mp : MeasurePreserving (centerPhase b) (P.map mark) (η : Measure PhaseSpace) :=
      ⟨(measurable_centerPhase b),by rw [Measure.map_map (measurable_centerPhase b) mm]; exact H.map_eq⟩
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


/-- At every supercritical real-conjugate amplitude the height of each shift-ergodic stationary law has
the full lower dimension needed for the sharp zero-phase transfer. -/
theorem realConj_ergodic_height_one
    {b lam c : ℝ} (D : RealConjugateDirection b lam c) (hs : b⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw b lam η ∧
      ∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel D.one_lt hs h1 V) 1 := by
  let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 2)
  let M := (windowDepthLaw (fun n => n*n-1)).prod P
  let mark (p : ShiftedPlanarSource) := ((parentObservation b 0 p.1,planarGridOrigin p.2),planarSample b lam p.1)
  let z := mark ∘ (Prod.snd : (ℕ → ℕ) × ShiftedPlanarSource → _)
  let μ := M.map z
  have mz : Measurable z := ((((measurable_parentObservation b 0).comp measurable_fst).prodMk
    (measurable_planarGridOrigin.comp measurable_snd)).prodMk
      ((measurable_planarSample D.one_lt hs h1).comp measurable_fst)).comp measurable_snd
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map mz.aemeasurable
  obtain ⟨t,A,k,Q,tp,t1,lower,parent,mA,_,mQ,_,cp,mean,deficit,dirs,upper⟩ := realConj_marked_estimate_for_law D hs h1 η stat erg
  letI := mQ
  let slope (p : ProjectionMark ParentObservation × ℝ) := A (centerPhase b p.1,p.2)
  have ms : Measurable slope := mA.comp (((measurable_centerPhase b).comp measurable_fst).prodMk measurable_snd)
  have all := marked_supported_slope_bound μ Q ms t upper
  have mixture : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ m, ∫ p, columnSliceDeficit t m l p ∂(μ ⊗ₘ Q).snd ≤ ε := by
    intro ε hε
    filter_upwards [deficit ε hε] with l hl m
    exact (integral_map measurable_snd.aemeasurable (measurable_columnSliceDeficit t m l).aestronglyMeasurable).trans_le (hl m)
  have localZero := ae_mark_realized μ Q tp.le
    (realized_of_column_deficit μ Q (cp.mono fun _ h => h.1) tp.le mixture)
  obtain ⟨x,⟨⟨⟨gx,dx⟩,directions⟩,hx⟩,mx⟩ :=
    exists_mark_one_bit μ Q (((cp.and localZero).and dirs).and all) mean
  obtain ⟨ω,prob,fm,carried⟩ := directions
  letI := prob
  have estimate : ∀ᵐ a ∂ω, ∃ K : ℝ, ∀ n, markProjectionScore n a (Q x) ≤ t*depthCost n+K := by
    filter_upwards [carried] with a ha
    obtain ⟨m,hm⟩ := hx a ha
    refine ⟨4*(t*Real.log 2)+(2*(m+2)+1:ℕ),fun n => (hm n).trans_eq ?_⟩
    simp [depthCost,Real.log_pow,Real.log_inv]; ring
  have one := height_one_at_supported_mark_fourier (Q x) gx.1 tp t1 dx mx ω fm estimate
  obtain ⟨t',_,_,_,parent',unit⟩ := ergodic_phase_paired_exact_height D.one_lt hs h1 η
    stat erg
  obtain ⟨y,h⟩ := (parent.and parent').exists
  have eq : t=t' := tendsto_nhds_unique h.1 h.2
  subst t'
  rw [one] at lower unit
  exact ⟨lower,unit⟩


/-- Every stationary law has height dimension one along a fast real conjugate. -/
theorem realConj_stationary_height_one {b lam c : ℝ} (D : RealConjugateDirection b lam c)
    (hs : b⁻¹<lam) (h1 : lam<1) : StationaryHeightOne b lam univ := fun μ hμ =>
  height_lower_of_ergodic_laws D.one_lt hs h1 isClosed_univ
    (fun ν hν erg => (realConj_ergodic_height_one D hs h1 ν hν.1 erg).1) μ hμ

/-- Theorem A along a fast real contracting conjugate, for every prescribed phase. -/
theorem realConj_graph {b lam c : ℝ} (D : RealConjugateDirection b lam c) (hs : b⁻¹<lam) (hl : lam<1)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph b lam p I)=ENNReal.ofReal (2+Real.log lam/Real.log b) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure b lam p I) (2+Real.log lam/Real.log b)) := by
  have est := realConj_stationary_height_one D hs hl
  let V (j : ℤ) := p j.toNat
  have inc : (fun j => (V j : PhaseCircle)) ∈ (univ : Set PhaseSpace) := mem_univ _
  have sh : MapsTo phaseShift univ univ := mapsTo_univ _ _
  have tr (w : orbitGroup b) : MapsTo (fun z : PhaseSpace => z+w.val) univ univ := mapsTo_univ _ _
  constructor
  · simpa only [V,Int.toNat_natCast] using prescribed_phase_graph_dimension D.one_lt hs hl isClosed_univ sh tr est inc hi
  · intro hI
    simpa only [V,Int.toNat_natCast] using (sharp_graph_of_stationary_height D.one_lt hs hl isClosed_univ sh tr est inc hi hI).2

/-- The golden ratio and its conjugate form a fast real conjugate pair at every supercritical amplitude. -/
theorem golden_realConjugateDirection {lam : ℝ} (h1 : lam<1) :
    RealConjugateDirection goldenRatio lam goldenConj where
  one_lt := one_lt_gold
  abs_lt := abs_lt.2 ⟨neg_one_lt_goldConj,goldConj_neg.trans zero_lt_one⟩
  fast := by
    rw [abs_of_neg goldConj_neg]
    calc
      _ = -(goldenRatio*goldenConj)*lam := by ring
      _ < 1 := by simpa [gold_mul_goldConj] using h1
  phases := fun w => by
    have bridge (j : ℤ) : (((w:ℂ)*(goldenConj:ℂ)^j).re) = goldenConj^j*w := by
      rw [←Complex.ofReal_zpow,←Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
    simpa only [bridge] using golden_conjugate_phases (w:ℂ)
  irrational := goldenConj_powers_irrational

/-- Theorem A at the golden ratio for every supercritical amplitude and every
prescribed phase. No external theorem is assumed. -/
theorem golden_graph {lam : ℝ} (hs : goldenRatio⁻¹<lam) (hl : lam<1)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph goldenRatio lam p I)=ENNReal.ofReal (2+Real.log lam/Real.log goldenRatio) ∧
      (Bornology.IsBounded I →
        ExactDimensional (graphMeasure goldenRatio lam p I) (2+Real.log lam/Real.log goldenRatio)) :=
  realConj_graph (golden_realConjugateDirection hl) hs hl p hi

/-- The golden example: dimension 5/4 at amplitude φ^(−3/4), for every phase. -/
theorem golden_five_fourths_graph (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph goldenRatio (goldenRatio^(-(3/4:ℝ))) p I)=ENNReal.ofReal (5/4) ∧
      (Bornology.IsBounded I →
        ExactDimensional (graphMeasure goldenRatio (goldenRatio^(-(3/4:ℝ))) p I) (5/4)) := by
  have hs : goldenRatio⁻¹ < goldenRatio^(-(3/4:ℝ)) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_gold (by norm_num)
  have hl := Real.rpow_lt_one_of_one_lt_of_neg one_lt_gold (by norm_num : -(3/4:ℝ)<0)
  have e : 2+Real.log (goldenRatio^(-(3/4:ℝ)))/Real.log goldenRatio = 5/4 := by
    rw [Real.log_rpow gold_pos, mul_div_assoc, div_self (Real.log_pos one_lt_gold).ne']; norm_num
  have H := golden_graph hs hl p hi
  rw [e] at H; exact H

end Takagi
