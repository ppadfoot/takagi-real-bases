import Takagi.MarkedWu
import Takagi.VerticalProjection

/-! The planar projection implication for the stationary Takagi height.
The CP limit, entropy lower bound and lower deficit are constructed here.
The remaining inputs describe the resampling and a marked ergodic decomposition. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- For the actual stationary Takagi source, a countable affine-piece
resampling with nonatomic slopes forces the exact height rate to be one
when the marked ergodic decomposition is supplied. No projected entropy
bound, component dimension or lower deficit is a hypothesis. -/
theorem takagi_height_one_from_resampling {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace))
    (wu : MengWuPlanarProjection) {U E I : Type*} [MeasurableSpace U] [MeasurableSpace E]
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
         (∀ᵐ z ∂P.map mark, NoAtoms (ρ.map (fun v => A (z,v)))) →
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
  obtain ⟨t,tp,t1,hr,k,Q,mk,mQ,lim,Qgood,mean,deficit,_⟩ := takagi_planar_cp_lower hb hs h1 μ hμ erg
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
  let G (p : PlanarPair) := p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0
  have faces : MeasurableSet (rationalCubeFaces 2) := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun q =>
    measurableSet_eq_fun (measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const
  have me : MeasurableSet {p | G p} := (measurable_snd faces).compl.inter
    (((resampleLaw.measurable_coe faces).comp measurable_fst) (measurableSet_singleton 0))
  have jointG : ∀ᵐ p ∂P.map mark ⊗ₘ Q, G p.2 :=
    Measure.ae_compProd_of_ae_ae (measurable_snd me) (Qgood.mono fun _ h => h.2)
  rw [←same] at jointG
  have lifted := ae_of_ae_map ((mb.comp measurable_fst).prodMk measurable_snd).aemeasurable jointG
  have bound := Measure.ae_ae_of_ae_compProd (show ∀ᵐ q ∂ν ⊗ₘ C, G q.2 from lifted)
  have good := er.and (nodir.and bound)
  have mint : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1} :=
    (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
  letI : StandardBorelSpace PositiveInterval := mint.standardBorel
  letI : StandardBorelSpace PhaseSpace := inferInstance
  letI : StandardBorelSpace (PhaseSpace × ℝ) := StandardBorelSpace.prod
  letI : StandardBorelSpace ParentObservation := StandardBorelSpace.prod
  have key : Tendsto (fun n => ∫ p, blockDeficit t n p ∂(M.map z ⊗ₘ Q).snd) atTop (𝓝 0) →
      Real.log 2 ≤ (∫ p, dyadicEntropy 1 p.1 ∂(M.map z ⊗ₘ Q).snd) → t = 1 := height_one_of_scalar_pieces wu P ms ma mu mw ρ mA tp.le t1 models ν C mb (by
    filter_upwards [good] with e h; exact ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩) mk lim (same.trans (congrArg (fun m => m ⊗ₘ Q) eqm.symm))
  have sndInt (f : PlanarPair → ℝ) (mf : Measurable f) :
      (∫ p, f p ∂(M.map z ⊗ₘ Q).snd) = ∫ p, f p.2 ∂M.map z ⊗ₘ Q :=
    integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable
  apply key
  · have eq n := sndInt (blockDeficit t n) (measurable_blockDeficit t n)
    simp_rw [eq]; exact deficit
  · rw [sndInt (fun p => dyadicEntropy 1 p.1) ((measurable_dyadic_one_entropy 2).comp measurable_fst)]
    exact mean

end Takagi
