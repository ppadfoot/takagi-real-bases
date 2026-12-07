import Takagi.RealConjugateHeightOne

/-! # Height one from a family of differentiable phase perturbations

An abstract form of the conjugate argument. A probability space of
parameters indexes physical phase translations. For almost every parameter
the difference of the two-sided heights is differentiable at almost every
phase, with a jointly measurable slope. If at almost every phase the
essential support of the slope law carries a probability with Fourier
moments, every ergodic stationary law has height dimension one. Neither
Wu's nor any other external projection theorem is used. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- The derivative at a sampled horizontal input, from the derivative at zero. -/
theorem sampled_derivative_of_stationary {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) {T : PhaseSpace} {S : PhaseSpace → ℝ}
    (der : ∀ᵐ V ∂(η : Measure PhaseSpace),
      HasDerivAt (fun h => torusHeight b lam (V+T) h-torusHeight b lam V h) (S V) 0)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂(η : Measure PhaseSpace).prod ν,
      HasDerivAt (fun t => torusHeight b lam (p.1+T) t-torusHeight b lam p.1 t)
        (S (p.1+translationOrbit b p.2)) p.2 := by
  have tr := translated_phase_sampling b η stat ν
  filter_upwards [tr.quasiMeasurePreserving.ae der] with p H
  rcases p with ⟨V,x⟩
  let F t := torusHeight b lam (V+T) t-torusHeight b lam V t
  let W := V+translationOrbit b x
  let a := S W
  let f h := torusHeight b lam (W+T) h-torusHeight b lam W h
  change HasDerivAt f a 0 at H
  have inc (h : ℝ) : f h=F (x+h)-F x := by
    dsimp only [f,W,F]
    rw [add_right_comm V (translationOrbit b x) T,torus_recenter hb hs h1,
      torus_recenter hb hs h1]; ring
  change HasDerivAt F a x
  apply hasDerivAt_iff_tendsto_slope_zero.2
  change Tendsto (fun h : ℝ => h⁻¹ • (F (x+h)-F x)) (𝓝[≠] 0) (𝓝 a)
  simpa only [zero_add,inc,add_zero,sub_self,sub_zero] using H.tendsto_slope_zero

/-- Scalar and projected bounds for one physical translation and one slope field. -/
def EventBoundsAt (b : ℝ) (η : ProbabilityMeasure PhaseSpace) (lam t : ℝ) (T : PhaseSpace) (A : PhaseSpace → ℝ) : Prop :=
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    let V (p : ShiftedPlanarSource) := (s p).1.1
    let X (p : ShiftedPlanarSource) := timeInput 0 p.1
    let o (p : ShiftedPlanarSource) := planarGridOrigin p.2
    let u (p : ShiftedPlanarSource) := planarSample b lam p.1
      ∀ (E : Set ShiftedPlanarSource), MeasurableSet E → ∀ (nonzero : P E≠0),
      ∀ m : ℕ, (∀ᵐ p ∂P.restrict E, |A (V p+translationOrbit b (X p))|≤m) →
      let Q := ProbabilityTheory.cond P E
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
          |q-A (V p+translationOrbit b (X p))|≤((2:ℝ)^(l+3))⁻¹) →
          let v k p := translatedCellPoint (o p) (u p) k
          let pair n k := (letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure nonzero; conditionalWindowPair Q (data n k) (v k))
          ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
            (∑ i ∈ Finset.range (n*n), ∫ p, projectedInformation l q (pair n (n+i) p).1 * depthCost l ∂Q)/(n:ℝ)^2
              ≤ (l+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ)+ε)

set_option maxHeartbeats 850000 in
/-- One stationary exponent t serves every physical translation whose height
difference is differentiable at sampled inputs. -/
theorem event_bounds_of_derivative {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam η t ∧
      (∀ᵐ z ∂intervalSourceLaw (η : Measure PhaseSpace), Tendsto (fun r : ℝ =>
        Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real (ball (sampledHeight b lam z) r))/Real.log r)
          (𝓝[>] 0) (𝓝 t)) ∧
      ∀ (T : PhaseSpace), T ∈ orbitGroup b → ∀ (A : PhaseSpace → ℝ), Measurable A →
        (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∀ᵐ p ∂(η : Measure PhaseSpace).prod ν,
          HasDerivAt (fun t => torusHeight b lam (p.1+T) t-torusHeight b lam p.1 t)
            (A (p.1+translationOrbit b p.2)) p.2) →
        EventBoundsAt b η lam t T A := by
  classical
  obtain ⟨t,t0,t1,lower,parent,reference⟩  := stationary_external_event_height_with_rate hb hs h1 η stat erg
  refine ⟨t,t0,t1,lower,parent,?_⟩
  intro T phys A mA der
  unfold EventBoundsAt
  intro P₀ P s V X o u E mE ep m size Q Y label j W mW pastRecord mp data score
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure ep
  have ml : Measurable label := measurable_const.indicator mE
  let S p := (s p,label p)
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have mS : Measurable S := ms.prodMk ml
  have mo : Measurable o := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample hb hs h1).comp measurable_fst
  let F (z : (ParentObservation × ℕ) × ℝ) :=
    torusHeight b lam (z.1.1.1.1+T) z.2-torusHeight b lam z.1.1.1.1 z.2
  have mv : Measurable (fun z : (ParentObservation × ℕ) × ℝ => z.1.1.1.1) :=
    measurable_fst.fst.fst.fst
  have mh := measurable_torusHeight hb hs h1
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
  have sampled := gp.quasiMeasurePreserving.ae (der ν)
  have qs : ∀ᵐ p ∂Q, |A (V p+translationOrbit b (X p))|≤m :=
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
    have qc : ∀ᵐ p ∂Q, |q-A (V p+translationOrbit b (X p))|≤((2:ℝ)^(l+3))⁻¹ :=
      Measure.AbsolutelyContinuous.ae_le (Measure.AbsolutelyContinuous.rfl.smul_left _) close
    have dA : ∀ᵐ p ∂Q, HasDerivAt (fun h => F (S p,h)) (A (V p+translationOrbit b (X p))) (u p 0) :=
      ac.ae_le sampled
    have H := differentiable_external_projected_window Q mS mu mo pastRecord mp mF dA m qs κ r0 t1 bound q l qc
    dsimp only at H
    simp only [point] at H
    exact H jointQ (ac.ae_le rate) ε ep'

/-- The marked supported-slope bound for an arbitrary probability of parameters. -/
theorem marked_supported_slope_bound_param {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    (μ : Measure Z) [IsProbabilityMeasure μ] (Q : Kernel Z PlanarPair) [IsMarkovKernel Q]
    (ρ : Measure U) [IsProbabilityMeasure ρ] {A : Z × U → ℝ} (mA : Measurable A) (t : ℝ)
    (upper : ∀ᵐ v ∂ρ, ∀ (q : ℝ) (l m : ℕ) (B : Set Z), MeasurableSet B →
      (∀ z ∈ B, |A (z,v)|≤m ∧ |q-A (z,v)|≤((2:ℝ)^((l+1)+3))⁻¹) →
      (∫ p in Prod.fst ⁻¹' B, projectedInformation l q p.2.1 * depthCost l ∂μ ⊗ₘ Q) ≤
        μ.real B * (((l+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ))) :
    ∀ᵐ z ∂μ, ∀ a : ℝ, (∀ e ∈ 𝓝 a, (ρ.map (fun v => A (z,v))) e≠0) →
      ∃ m : ℕ, ∀ l : ℕ, markProjectionScore l a (Q z) ≤
        (((l+1)+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ) := by
  let γ (l : ℕ) := ((2:ℝ)^((l+1)+3))⁻¹
  let C (l m : ℕ) : ℝ := ((l+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ)
  let test (q : ℚ) (l m : ℕ) (z : Z) (v : U) :=
    |A (z,v)|≤m ∧ |(q:ℝ)-A (z,v)|≤γ l → markProjectionScore l q (Q z)≤C l m
  have point (q : ℚ) (l m : ℕ) : ∀ᵐ z ∂μ, ∀ᵐ v ∂ρ, test q l m z v := by
    have mg : Measurable (fun z => markProjectionScore l q (Q z)) :=
      (((measurable_projectedInformation l).comp
        (measurable_const.prodMk (measurable_fst (β := ObservationCube 2)))).mul_const
        (depthCost l)).stronglyMeasurable.integral_kernel.measurable
    apply (Measure.ae_ae_comm (μ := μ) (ν := ρ) (p := test q l m) _).2
    · filter_upwards [upper] with v hv
      have ma := mA.comp (measurable_id.prodMk (measurable_const (a := v)))
      have md := (measurableSet_le (continuous_abs.measurable.comp ma) (measurable_const (a := (m:ℝ)))).inter
        (measurableSet_le (continuous_abs.measurable.comp ((measurable_const (a := (q:ℝ))).sub ma)) (measurable_const (a := γ l)))
      exact score_on_event μ Q l q (C l m) md (fun B mb sub => hv q l m B mb sub)
    · have hD := (measurableSet_le (continuous_abs.measurable.comp mA) (measurable_const (a := (m:ℝ)))).inter
        (measurableSet_le (continuous_abs.measurable.comp ((measurable_const (a := (q:ℝ))).sub mA)) (measurable_const (a := γ l)))
      have hB : MeasurableSet {p : Z × U | markProjectionScore l q (Q p.1)≤C l m} := measurableSet_le (mg.comp measurable_fst) (measurable_const (a := C l m))
      convert hD.compl.union hB using 1
      ext p; simp [test,imp_iff_not_or]
  have all : ∀ᵐ z ∂μ, ∀ᵐ v ∂ρ, ∀ q l m, test q l m z v := by
    have H := ae_all_iff.2 fun q => ae_all_iff.2 fun l => ae_all_iff.2 fun m => point q l m
    filter_upwards [H] with z hz
    exact ae_all_iff.2 fun q => ae_all_iff.2 fun l => ae_all_iff.2 fun m => hz q l m
  filter_upwards [all] with z good
  intro a supp
  obtain ⟨m,hm⟩ := exists_nat_gt (|a|+1)
  refine ⟨m,fun l => ?_⟩
  let r := min 1 (γ (l+1)/2)
  have rp : 0<r := lt_min (by norm_num) (by dsimp [γ]; positivity)
  have pos := supp (ball a r) (ball_mem_nhds a rp)
  have mAz : Measurable (fun v => A (z,v)) := mA.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply mAz measurableSet_ball] at pos
  obtain ⟨v,hv,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos (ae_restrict_of_ae good)
  have near : |A (z,v)-a|<r := by simpa [Real.dist_eq,mem_ball] using hv
  have size : |A (z,v)|≤m := by
    have h := abs_sub_le (A (z,v)) a 0
    simp only [sub_zero] at h
    linarith [min_le_left 1 (γ (l+1)/2)]
  have gp : r≤γ (l+1)/2 := min_le_right _ _
  have frequent : ∃ᶠ q : ℝ in 𝓝 a, markProjectionScore (l+1) q (Q z)≤ C (l+1) m := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨e,he,heU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (ball_mem_nhds a rp))
    obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_dist_lt a he
    have qboth := heU (show (q:ℝ) ∈ ball a e from (dist_comm _ _).le.trans_lt hq)
    have qq : |(q:ℝ)-a|<r := by simpa [mem_ball,Real.dist_eq] using qboth.2
    refine ⟨q,qboth.1,hgood q (l+1) m ⟨size,?_⟩⟩
    have tri := abs_sub_le (q:ℝ) a (A (z,v))
    rw [abs_sub_comm a] at tri
    linarith
  have move (n : ℕ) (v : ℝ) : markProjectionScore n v (Q z) =
      ∫ η, projectedInformation n v η*depthCost n ∂(Q z).fst :=
    (integral_map measurable_fst.aemeasurable (((measurable_projectedInformation _).comp
      (measurable_const.prodMk measurable_id)).mul_const _).aestronglyMeasurable).symm
  rw [move]; apply projection_upper_of_approximating_slopes (Q z).fst l
  exact frequent.mono fun v hv => (move (l+1) v) ▸ hv

set_option maxHeartbeats 1600000 in
/-- Height dimension one from a family of differentiable physical
perturbations with supported Fourier-moment direction laws. -/
theorem height_one_of_supported_perturbations {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace))
    {U : Type*} [MeasurableSpace U] (ρ : Measure U) [IsProbabilityMeasure ρ]
    (T : U → PhaseSpace) (phys : ∀ v, T v ∈ orbitGroup b)
    {A : PhaseSpace × U → ℝ} (mA : Measurable A)
    (der : ∀ᵐ v ∂ρ, ∀ᵐ V ∂(η : Measure PhaseSpace),
      HasDerivAt (fun h => torusHeight b lam (V+T v) h-torusHeight b lam V h) (A (V,v)) 0)
    (dir : ∀ᵐ V ∂(η : Measure PhaseSpace), ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧
      ∀ᵐ a ∂ω, ∀ s ∈ 𝓝 a, (ρ.map (fun v => A (V,v))) s ≠ 0) :
    HeightOneForLaw b lam η ∧
      ∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs h1 V) 1 := by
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
  let Z := mark ∘ (Prod.snd : (ℕ → ℕ) × ShiftedPlanarSource → _)
  obtain ⟨t,tp,t1,lower,rate,bounds⟩ := event_bounds_of_derivative hb hs h1 η stat erg
  obtain ⟨t',_,_,rate',k,Q,mk,mQ,lim,prop,mean,deficit⟩ := takagi_planar_cp_column hb hs h1 η stat erg
  obtain ⟨x,hx⟩ := (rate.and rate').exists
  have eq : t=t' := tendsto_nhds_unique hx.1 hx.2
  subst t'
  letI := mQ
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable a := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample hb hs h1).comp measurable_fst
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
  let μ := M.map Z
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map mz.aemeasurable
  -- the centre phase of a mark has law η
  have center : MeasurePreserving (centerPhase b) (P.map mark) (η : Measure PhaseSpace) := by
    let ν := (volume.restrict (Ico (0:ℝ) 1) : Measure ℝ)
    letI : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
    have fstP : MeasurePreserving (Prod.fst : ShiftedPlanarSource → _) P P₀ := ⟨measurable_fst,by simp [P]⟩
    have H := (translated_phase_sampling b η stat ν).comp ((trajectory_phase_input η stat 0).comp fstP)
    exact ⟨(measurable_centerPhase b),by rw [Measure.map_map (measurable_centerPhase b) mm]; exact H.map_eq⟩
  -- the projection upper bound at every good parameter
  let slope (p : ProjectionMark ParentObservation × U) := A (centerPhase b p.1,p.2)
  have msl : Measurable slope := mA.comp (((measurable_centerPhase b).comp measurable_fst).prodMk measurable_snd)
  have upper : ∀ᵐ v ∂ρ, ∀ (q : ℝ) (l m : ℕ) (B : Set (ProjectionMark ParentObservation)), MeasurableSet B →
      (∀ z ∈ B, |slope (z,v)|≤m ∧ |q-slope (z,v)|≤((2:ℝ)^((l+1)+3))⁻¹) →
      (∫ p in Prod.fst ⁻¹' B, projectedInformation l q p.2.1 * depthCost l ∂μ ⊗ₘ Q) ≤
        μ.real B * (((l+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ)) := by
    filter_upwards [der] with v dv q l m B mb inside
    have mAv : Measurable (fun V => A (V,v)) := mA.comp (measurable_id.prodMk measurable_const)
    have est := bounds (T v) (phys v) (fun V => A (V,v)) mAv
      (fun ν _ => sampled_derivative_of_stationary hb hs h1 η stat dv ν)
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
      have bound := est E me ne m (typical.mono fun _ h => h.1) w mw
      have fixed := bound.2 q (l+1) (typical.mono fun _ h => h.2)
      have H := marked_event_projection_transfer P ms ma mu w mw mb q l
        (((l+1)+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ)) ne fixed mk lim
      have mass' : μ B = P E := mass
      simp only [Measure.real] at H ⊢
      rw [mass']; exact H
  have all := marked_supported_slope_bound_param μ Q ρ msl t upper
  have dirs : ∀ᵐ z ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧
      ∀ᵐ a ∂ω, ∀ e ∈ 𝓝 a, (ρ.map (fun v => slope (z,v))) e ≠ 0 := by
    change ∀ᵐ z ∂M.map Z, _
    rw [marginal]
    exact center.quasiMeasurePreserving.ae dir
  have mixture : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ m, ∫ p, columnSliceDeficit t m l p ∂(μ ⊗ₘ Q).snd ≤ ε := by
    intro ε hε
    filter_upwards [deficit ε hε] with l hl m
    exact (integral_map measurable_snd.aemeasurable (measurable_columnSliceDeficit t m l).aestronglyMeasurable).trans_le (hl m)
  have cp : ∀ᵐ z ∂μ, DyadicCP (Q z) ∧ _ := prop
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
  obtain ⟨t',_,_,_,parent',unit⟩ := ergodic_phase_paired_exact_height hb hs h1 η stat erg
  obtain ⟨y,h⟩ := (rate.and parent').exists
  have eq : t=t' := tendsto_nhds_unique h.1 h.2
  subst t'
  rw [one] at lower unit
  exact ⟨lower,unit⟩

end Takagi
