import Takagi.ErgodicMarkLift

/-! The planar stationary theorem from physical, locally affine phase
perturbations. Sparse past flips instantiate it at every transcendental
real base throughout the supercritical range. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

set_option maxHeartbeats 850000 in
/-- The project-specific geometric criterion uses the actual increments
of the perturbed heights and their slope law. All scalar piece measures
and the marked coupling are constructed in the proof. -/
theorem stationary_height_one_of_affine_perturbations {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (er : Ergodic phaseShift (η : Measure PhaseSpace))
    (wu : MengWuPlanarProjection) (dec : PlanarCPErgodicDecomposition)
    {U : Type*} [MeasurableSpace U] (ρ : Measure U) [IsProbabilityMeasure ρ]
    (w : U → PhaseSpace) {A : ProjectionMark ParentObservation × U → ℝ} (mA : Measurable A) :
    let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let mark (p : ShiftedPlanarSource) := ((parentObservation b 0 p.1,planarGridOrigin p.2),planarSample b lam p.1)
    (∀ᵐ v ∂ρ, w v ∈ orbitGroup b ∧ ∀ᵐ p ∂P, ∃ d : ℝ, 0<d ∧ ∀ h : ℝ, |h|<d →
      let V := timePhase b 0 p.1
      let x := timeInput 0 p.1
      (torusHeight b lam (V+w v) (x+h) - torusHeight b lam (V+w v) x) -
        (torusHeight b lam V (x+h) - torusHeight b lam V x) = A (mark p,v)*h) →
    (∀ᵐ z ∂P.map mark, NoAtoms (ρ.map (fun v => A (z,v)))) →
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
  obtain ⟨t,_,_,rate,Q,mQ,Qgood,finish⟩ := takagi_height_one_from_resampling (E := Z × PlanarPair) (I := ℕ) hb hs hl η stat er wu ρ mA
  letI := mQ
  obtain ⟨t',_,_,lower,other,unit⟩ := ergodic_phase_paired_exact_height hb hs hl
    η stat er
  obtain ⟨x,hx⟩ := (rate.and other).exists
  have eq : t = t' := tendsto_nhds_unique hx.1 hx.2
  subst t'
  obtain ⟨ν,C,mC,same,erg⟩ := lift_ordinary_cp_decomposition dec (P.map mark) Q (Qgood.mono fun _ h => h.1)
  letI := mC
  have model : ∀ᵐ v ∂ρ, ScalarPieceModel ℕ P s a u (fun z => A (z,v)) t := by
    filter_upwards [aff] with v hv
    have pair : Measurable (fun z : Z => (z,v)) := measurable_id.prodMk measurable_const
    exact physical_scalar_pieces_of_affine_perturbation hb hs hl η stat (w v) hv.1 (mA.comp pair) hv.2 unit
  have one := finish model dirs
    (ν : Measure (Z × PlanarPair)) C Prod.fst measurable_fst same erg
  subst t
  exact ⟨lower,unit⟩

/-- The full physical torus supplies sparse past flips for every
supercritical amplitude. Their spacing can grow near the threshold. -/
theorem full_torus_stationary_height_one {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (top : orbitGroup b = ⊤) (wu : MengWuPlanarProjection) (dec : PlanarCPErgodicDecomposition) :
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
  apply stationary_height_one_of_affine_perturbations hb hs hl (physicalHaar b)
    (physicalHaar_stationary hb) (physicalHaar_ergodic hb) wu dec flipLaw (fun v j => (pastFlip L v j : PhaseCircle)) dir.1
  · apply Eventually.of_forall; intro v
    refine ⟨phys v,?_⟩
    filter_upwards [flip_affine_at_actual_marks hb hs hl L] with p hp
    obtain ⟨d,pos,H⟩ := hp
    exact ⟨d,pos,H v⟩
  · exact Eventually.of_forall dir.2

/-- All prescribed phases, including zero, for every transcendental real
base and every supercritical amplitude. The two ordinary CP theorems
are supplied as explicit arguments. -/
theorem transcendental_graph_of_wu_and_decomposition {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (ht : Transcendental ℤ b) (wu : MengWuPlanarProjection) (dec : PlanarCPErgodicDecomposition)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph b lam p I)=ENNReal.ofReal (2+Real.log lam/Real.log b) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure b lam p I) (2+Real.log lam/Real.log b)) := by
  have top := transcendental_orbitGroup_eq_top (zero_lt_one.trans hb).ne' ht
  have H := (full_torus_stationary_height_one hb hs hl top wu dec).1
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

end Takagi
