import Takagi.SliceHeightOne
import Takagi.ColumnLimit
import Takagi.DirectionMoments
import Takagi.MarkedWu
import Takagi.PlanarStationaryHeight
import Takagi.CPErgodicDecomposition
import Takagi.ExponentialBase

/-! # Scalar piece models without projection theorems

The planar conclusion `t = 1` from exact-dimensional scalar pieces, mean
one-bit entropy and vanishing column deficits. The direction laws need
Fourier moments instead of being atomless. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem height_one_of_scalar_pieces_fourier {Ω S W I U E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace W] [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    [MeasurableSpace U] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {a u : Ω → Fin 2 → ℝ} {w : ℕ → Ω → W}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u) (mw : ∀ n, Measurable (w n))
    (ρ : Measure U) [IsProbabilityMeasure ρ] {A : ProjectionMark S × U → ℝ} (mA : Measurable A)
    {t : ℝ} (ht : 0 < t) (t1 : t ≤ 1) (models : ∀ᵐ v ∂ρ, ScalarPieceModel I μ s a u (fun z => A (z,v)) t)
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C] {base : E → ProjectionMark S} (mb : Measurable base)
    (good : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) ∧ FourierMoments (ρ.map (fun v => A (base e,v)))) :
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod μ
    let z (p : (ℕ → ℕ) × Ω) := ((s p.2,a p.2),u p.2)
    let Y n := sampledWindowPair μ len s a u (w n) n
    ∀ {k : ℕ → ℕ} {Q : Kernel (ProjectionMark S) PlanarPair} [IsMarkovKernel Q], StrictMono k → MarkedSampleLimit M z Y k Q →
      (ν ⊗ₘ C).map (fun p => (base p.1,p.2)) = M.map z ⊗ₘ Q →
      (∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, (∫ p, columnSliceDeficit t m l p ∂(M.map z ⊗ₘ Q).snd) ≤ ε) →
      Real.log 2 ≤ (∫ p, dyadicEntropy 1 p.1 ∂(M.map z ⊗ₘ Q).snd) → t = 1 := by
  intro len M z Y k Q _ mono lim same deficit mean
  have mz : Measurable z := ((ms.prodMk ma).prodMk mu).comp measurable_snd
  let m := M.map z
  letI : IsProbabilityMeasure m := isProbabilityMeasure_map mz.aemeasurable
  let P := m ⊗ₘ Q
  let lift (q : E × PlanarPair) := (base q.1,q.2)
  have ml : Measurable lift := (mb.comp measurable_fst).prodMk measurable_snd
  have marginal : (ν ⊗ₘ C).snd = (M.map z ⊗ₘ Q).snd := by
    rw [←same,Measure.snd,Measure.snd,Measure.map_map measurable_snd ml]; rfl
  let Wd := observableKernel (Kernel.const E ρ) (fun p => A (base p.1,p.2)) (mA.comp ((mb.comp measurable_fst).prodMk measurable_snd))
  letI : IsMarkovKernel Wd := observableKernel_markov ..
  have comp : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) ∧ FourierMoments (Wd e) := good
  have upper : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, (∫ e, componentProjectionTest C Wd n e ∂ν)≤t+ε := by
    let L := Real.log 2
    have lp : 0 < L := Real.log_pos (by norm_num)
    have cost (n : ℕ) : depthCost n = ((n:ℝ)+1)*L := by simp [depthCost,L,Real.log_pow,Real.log_inv]
    have finite (n : ℕ) : (∫ e, componentProjectionTest C Wd n e ∂ν) * depthCost n ≤ t*depthCost (n+1)+5 := by
      let F (p : U × (ProjectionMark S × PlanarPair)) := projectedInformation n (A (p.2.1,p.1)) p.2.2.1
      have mf : Measurable F := (measurable_projectedInformation n).comp
        ((mA.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_snd.snd.fst)
      have cap (p : U × (ProjectionMark S × PlanarPair)) : ‖F p‖ ≤ 1 := by
        have h := projectedInformation_bounds n (A (p.2.1,p.1)) p.2.2.1
        simpa only [F,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
      have ih : Integrable (fun v => ∫ p, F (v,p) ∂P) ρ := by
        apply (integrable_const 1).mono' mf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        exact Eventually.of_forall fun v => (norm_integral_le_of_norm_le_const (μ := P) (C := 1) (Eventually.of_forall fun p => cap (v,p))).trans_eq (by simp)
      rw [marked_projection_average ν C m Q ρ mb mA same n,←integral_mul_const]
      refine (integral_mono_ae (ih.mul_const _) (integrable_const (t*depthCost (n+1)+5)) ?_).trans_eq (by simp)
      filter_upwards [models] with v model
      obtain ⟨label,θ,κ,mκ,R,mlab,mθ,dir,pos,supp,joint,rate⟩ := model
      letI := mκ
      have bound := marked_piece_projection_upper μ ms ma mu mw mlab mθ κ pos supp t1 joint rate mono lim n
      rw [←integral_mul_const]
      let mark x := ((s x,a x),u x)
      have mm : Measurable mark := (ms.prodMk ma).prodMk mu
      have eqm : m = μ.map mark := by
        change M.map (mark ∘ Prod.snd) = μ.map mark
        rw [←Measure.map_map mm measurable_snd]
        change M.snd.map mark = μ.map mark; simp [M]
      have first : P.map Prod.fst = μ.map mark := (Measure.fst_compProd m Q).trans eqm
      have edir := ae_of_ae_map (μ := P) measurable_fst.aemeasurable (first ▸ dir)
      refine (integral_congr_ae ?_).trans_le bound
      filter_upwards [edir] with p hp
      change projectedInformation n (A (p.1,v)) p.2.1 * _ = _
      rw [hp]
    intro ε ep
    have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((t*L+5)/(ε*L))
    filter_upwards [large] with n hn
    have slack := (div_le_iff₀ (mul_pos ep lp)).1 hn
    have B := finite n
    rw [cost,cost] at B; push_cast at B
    apply (mul_le_mul_right (show 0<((n:ℝ)+1)*L by positivity)).1
    nlinarith only [B,slack,mul_nonneg ep.le lp.le]
  have slices := slices_of_column_deficit ν C (good.mono fun _ h => h.1) ht.le (by rw [marginal]; exact deficit)
  exact height_one_of_slice_projection ν C Wd comp ht t1 slices (marginal ▸ mean) upper


/-- For the actual stationary Takagi source, a countable affine-piece
resampling whose slope laws have Fourier moments forces the exact height
rate to be one, given a marked ergodic decomposition. -/
theorem takagi_height_one_from_resampling_fourier {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace))
    {U E I : Type*} [MeasurableSpace U] [MeasurableSpace E]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    (ρ : Measure U) [IsProbabilityMeasure ρ] {A : ProjectionMark ParentObservation × U → ℝ} (mA : Measurable A) :
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    let a (p : ShiftedPlanarSource) := planarGridOrigin p.2
    let u (p : ShiftedPlanarSource) := planarSample b lam p.1
    let mark x := ((s x,a x),u x)
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real
        (ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∃ (Q : Kernel (ProjectionMark ParentObservation) PlanarPair) (_ : IsMarkovKernel Q),
        (∀ᵐ z ∂P.map mark, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) ∧
        ((∀ᵐ v ∂ρ, ScalarPieceModel I P s a u (fun z => A (z,v)) t) →
         (∀ᵐ z ∂P.map mark, FourierMoments (ρ.map (fun v => A (z,v)))) →
         ∀ (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C]
           (base : E → ProjectionMark ParentObservation), Measurable base →
           (ν ⊗ₘ C).map (fun p => (base p.1,p.2)) = P.map mark ⊗ₘ Q →
           (∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e)) → t = 1) := by
  intro P₀ P s a u mark
  let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
  let w (n : ℕ) (p : ShiftedPlanarSource) := prefixGraphState b (N n) p.1
  let len (n : ℕ) := n*n-1
  let M := (windowDepthLaw len).prod P
  let z := mark ∘ (Prod.snd : (ℕ → ℕ) × ShiftedPlanarSource → ShiftedPlanarSource)
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable a := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample hb hs h1).comp measurable_fst
  have mw (n : ℕ) : Measurable (w n) :=
    (((measurable_parentObservation b (N n)).prodMk ((prefixInputOrigin_wholePast b (N n)).mono (wholePast_le b (N n)) le_rfl))).comp measurable_fst
  have mm : Measurable mark := (ms.prodMk ma).prodMk mu
  have eqm : M.map z = P.map mark := by
    rw [show z = mark ∘ Prod.snd from rfl,←Measure.map_map mm measurable_snd]
    change M.snd.map mark = _; simp [M]
  obtain ⟨t,tp,t1,hr,k,Q,mk,mQ,lim,Qgood,mean,coldef⟩ := takagi_planar_cp_column hb hs h1 μ hμ erg
  letI := mQ
  change ∀ᵐ v ∂M.map z, _ at Qgood
  rw [eqm] at Qgood
  refine ⟨t,tp,t1,hr,Q,mQ,Qgood,?_⟩
  intro models dirs ν _ C _ base mb same er
  have mz : IsProbabilityMeasure (P.map mark) := isProbabilityMeasure_map mm.aemeasurable
  have eqb : ν.map base = P.map mark := by
    have H := congrArg Measure.fst same
    have liftm : Measurable (fun p : E × PlanarPair => (base p.1,p.2)) := (mb.comp measurable_fst).prodMk measurable_snd
    rw [Measure.fst_compProd,Measure.fst,Measure.map_map measurable_fst liftm] at H
    change (ν ⊗ₘ C).map (base ∘ Prod.fst) = P.map mark at H
    rw [←Measure.map_map mb measurable_fst] at H
    change (ν ⊗ₘ C).fst.map base = P.map mark at H
    rwa [Measure.fst_compProd] at H
  have nodir := ae_of_ae_map mb.aemeasurable (eqb ▸ dirs)
  have good := er.and nodir
  have mint : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1} :=
    (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
  letI : StandardBorelSpace PositiveInterval := mint.standardBorel
  letI : StandardBorelSpace PhaseSpace := inferInstance
  letI : StandardBorelSpace (PhaseSpace × ℝ) := StandardBorelSpace.prod
  letI : StandardBorelSpace ParentObservation := StandardBorelSpace.prod
  have key := height_one_of_scalar_pieces_fourier P ms ma mu mw ρ mA tp t1 models ν C mb (by
    filter_upwards [good] with e h; exact ⟨h.1.1,h.1.2,h.2⟩) mk lim (same.trans (congrArg (fun m => m ⊗ₘ Q) eqm.symm))
  have sndInt (f : PlanarPair → ℝ) (mf : Measurable f) :
      (∫ p, f p ∂(M.map z ⊗ₘ Q).snd) = ∫ p, f p.2 ∂M.map z ⊗ₘ Q :=
    integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable
  apply key
  · intro ε hε
    filter_upwards [coldef ε hε] with l hl m
    exact (sndInt _ (measurable_columnSliceDeficit t m l)).trans_le (hl m)
  · exact mean.trans_eq (sndInt (fun p => dyadicEntropy 1 p.1) ((measurable_dyadic_one_entropy 2).comp measurable_fst)).symm


set_option maxHeartbeats 850000 in
/-- The planar stationary theorem from physical, locally affine phase
perturbations whose slope laws have Fourier moments. -/
theorem stationary_height_one_of_affine_perturbations_fourier {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (er : Ergodic phaseShift (η : Measure PhaseSpace))
    {U : Type*} [MeasurableSpace U] (ρ : Measure U) [IsProbabilityMeasure ρ]
    (w : U → PhaseSpace) {A : ProjectionMark ParentObservation × U → ℝ} (mA : Measurable A) :
    let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let mark (p : ShiftedPlanarSource) := ((parentObservation b 0 p.1,planarGridOrigin p.2),planarSample b lam p.1)
    (∀ᵐ v ∂ρ, w v ∈ orbitGroup b ∧ ∀ᵐ p ∂P, ∃ d : ℝ, 0<d ∧ ∀ h : ℝ, |h|<d →
      let V := timePhase b 0 p.1
      let x := timeInput 0 p.1
      (torusHeight b lam (V+w v) (x+h) - torusHeight b lam (V+w v) x) -
        (torusHeight b lam V (x+h) - torusHeight b lam V x) = A (mark p,v)*h) →
    (∀ᵐ z ∂P.map mark, FourierMoments (ρ.map (fun v => A (z,v)))) →
    HeightOneForLaw b lam η ∧ ∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs hl V) 1 := by
  intro _ _ aff dirs
  let Z := ProjectionMark ParentObservation
  let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
  let P := P₀.prod (gridShiftLaw 2)
  let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
  let a (p : ShiftedPlanarSource) := planarGridOrigin p.2
  let u (p : ShiftedPlanarSource) := planarSample b lam p.1
  let mark (p : ShiftedPlanarSource) := ((s p,a p),u p)
  have mm : Measurable mark := (((measurable_parentObservation b 0).comp measurable_fst).prodMk
    (measurable_planarGridOrigin.comp measurable_snd)).prodMk ((measurable_planarSample hb hs hl).comp measurable_fst)
  letI : IsProbabilityMeasure (P.map mark) := isProbabilityMeasure_map mm.aemeasurable
  obtain ⟨t,_,_,rate,Q,mQ,Qgood,finish⟩ :=
    takagi_height_one_from_resampling_fourier (E := Z × PlanarPair) (I := ℕ) hb hs hl η stat er ρ mA
  letI := mQ
  obtain ⟨t',_,_,lower,other,unit⟩ := ergodic_phase_paired_exact_height hb hs hl
    η stat er
  obtain ⟨x,hx⟩ := (rate.and other).exists
  have eq : t = t' := tendsto_nhds_unique hx.1 hx.2
  subst t'
  obtain ⟨ν,C,mC,same,erg⟩ := lift_ordinary_cp_decomposition planarCPErgodicDecomposition (P.map mark) Q
    (Qgood.mono fun _ h => h.1)
  letI := mC
  have model : ∀ᵐ v ∂ρ, ScalarPieceModel ℕ P s a u (fun z => A (z,v)) t := by
    filter_upwards [aff] with v hv
    have pair : Measurable (fun z : Z => (z,v)) := measurable_id.prodMk measurable_const
    exact physical_scalar_pieces_of_affine_perturbation hb hs hl η stat (w v) hv.1 (mA.comp pair) hv.2 unit
  have one := finish model dirs
    (ν : Measure (Z × PlanarPair)) C Prod.fst measurable_fst same erg
  subst t
  exact ⟨lower,unit⟩

/-- The full physical torus supplies sparse past flips whose slope laws have
Fourier moments, for every supercritical amplitude. -/
theorem full_torus_stationary_height_one_fourier {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (top : orbitGroup b = ⊤) :
    HeightOneForLaw b lam (physicalHaar b) ∧
      ∀ᵐ V ∂(physicalHaar b : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs hl V) 1 := by
  let q := (b*lam)⁻¹
  have b0 := zero_lt_one.trans hb
  have pos := mul_pos b0 ((inv_pos.mpr b0).trans hs)
  have q0 : 0<q := inv_pos.mpr pos
  have q1 : q<1 := (inv_lt_one₀ pos).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  have ev := (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨L,lt,lp⟩ := (ev.and (eventually_gt_atTop 0)).exists
  obtain ⟨phys,_,law⟩ := atomless_past_resampling_at_spacing top q0 q1 lp lt
  have dir := flip_marked_slopes hb hs (L := L) (fun U => (law U).2.2)
  apply stationary_height_one_of_affine_perturbations_fourier hb hs hl (physicalHaar b)
    (physicalHaar_stationary hb) (physicalHaar_ergodic hb) flipLaw (fun v j => (pastFlip L v j : PhaseCircle)) dir.1
  · apply Eventually.of_forall; intro v
    refine ⟨phys v,?_⟩
    filter_upwards [flip_affine_at_actual_marks hb hs hl L] with p hp
    obtain ⟨d,pos,H⟩ := hp
    exact ⟨d,pos,H v⟩
  · apply Eventually.of_forall; intro z
    exact flip_fourier_moments q0 q1 lp lt (fun j => phaseLift ((flipCenteredPhase b) z j))

/-- Theorem A at every transcendental real base: for every supercritical
amplitude and every prescribed phase the graph over any interval with
nonempty interior has the predicted Hausdorff dimension, and the graph
measure is exact dimensional. No external theorem is assumed. -/
theorem transcendental_graph {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (ht : Transcendental ℤ b) (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph b lam p I)=ENNReal.ofReal (2+Real.log lam/Real.log b) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure b lam p I) (2+Real.log lam/Real.log b)) := by
  have top := transcendental_orbitGroup_eq_top (zero_lt_one.trans hb).ne' ht
  have H := (full_torus_stationary_height_one_fourier hb hs hl top).1
  have est : StationaryHeightOne b lam univ := by
    intro μ hμ
    have supp : ∀ᵐ z ∂(μ : Measure PhaseSpace), z ∈ orbitGroup b :=
      Eventually.of_forall (fun z => by rw [top]; trivial)
    rw [physicalHaar_unique b μ supp hμ.1.2]; exact H
  let V (j : ℤ) := p j.toNat
  have inc : (fun j => (V j : PhaseCircle)) ∈ (univ : Set PhaseSpace) := mem_univ _
  have sh : MapsTo phaseShift univ univ := mapsTo_univ _ _
  have tr (w : orbitGroup b) : MapsTo (fun z : PhaseSpace => z+w.val) univ univ := mapsTo_univ _ _
  constructor
  · simpa only [V,Int.toNat_natCast] using prescribed_phase_graph_dimension hb hs hl isClosed_univ sh tr est inc hi
  · intro hI
    simpa only [V,Int.toNat_natCast] using (sharp_graph_of_stationary_height hb hs hl isClosed_univ sh tr est inc hi hI).2

/-- The exponential example at every prescribed phase: the graph of the
`exp 4`-adic Takagi series with amplitude `exp (-2)` has dimension `3/2`.
No external theorem is assumed. -/
theorem exp_four_graph (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph (Real.exp 4) (Real.exp (-2)) p I)=ENNReal.ofReal (3/2) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure (Real.exp 4) (Real.exp (-2)) p I) (3/2)) := by
  have hb : 1<Real.exp 4 := Real.one_lt_exp_iff.2 (by norm_num)
  have hs : (Real.exp 4)⁻¹<Real.exp (-2) := by rw [←Real.exp_neg]; exact Real.exp_lt_exp.2 (by norm_num)
  have h1 : Real.exp (-2)<1 := Real.exp_lt_one_iff.2 (by norm_num)
  have e : 2+Real.log (Real.exp (-2))/Real.log (Real.exp 4)=3/2 := by norm_num [Real.log_exp]
  have H := transcendental_graph hb hs h1 (exp_nat_transcendental (d := 4) (by decide)) p hi
  rw [e] at H; exact H

end Takagi
