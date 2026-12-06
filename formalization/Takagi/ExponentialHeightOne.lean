import Takagi.ExponentialPieceModel

/-! The exponential test, with separate arguments for Wu's projection
theorem and for existence of a marked ergodic CP decomposition. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Decompose the dyadic CP laws over fixed marks. Recombining the
components must reproduce the joint marked distribution. -/
def MarkedPlanarCPDecomposition (Z : Type*) [MeasurableSpace Z] : Prop :=
  ∀ (m : Measure Z) [IsProbabilityMeasure m] (Q : Kernel Z PlanarPair) [IsMarkovKernel Q],
    (∀ᵐ z ∂m, DyadicCP (Q z)) →
    ∃ (ν : ProbabilityMeasure (Z × PlanarPair)) (C : Kernel (Z × PlanarPair) PlanarPair) (_ : IsMarkovKernel C),
      (((ν : Measure (Z × PlanarPair)) ⊗ₘ C).map (fun p => (p.1.1,p.2)) = m ⊗ₘ Q) ∧
        ∀ᵐ e ∂(ν : Measure (Z × PlanarPair)), DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e)

set_option maxHeartbeats 850000 in
/-- Full dimension of the stationary scalar height for the exponential
test. Both external inputs are stated in the signature. -/
theorem exp_four_stationary_height_one (wu : MengWuPlanarProjection)
    (dec : MarkedPlanarCPDecomposition (ProjectionMark ParentObservation)) :
    let b := Real.exp 4
    let lam := Real.exp (-2)
    let hb : 1 < b := Real.one_lt_exp_iff.2 (by norm_num)
    let hs : b⁻¹ < lam := by dsimp [b,lam]; rw [←Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)
    let hl : lam < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    HeightOneForLaw b lam (physicalHaar b) ∧
      ∀ᵐ V ∂(physicalHaar b : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs hl V) 1 := by
  intro b lam hb hs hl
  let Z := ProjectionMark ParentObservation
  let P₀ := intervalSourceLaw (physicalHaar b : Measure PhaseSpace)
  let P := P₀.prod (gridShiftLaw 2)
  let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
  let a (p : ShiftedPlanarSource) := planarGridOrigin p.2
  let u (p : ShiftedPlanarSource) := planarSample b lam p.1
  let mark (p : ShiftedPlanarSource) := ((s p,a p),u p)
  have mm : Measurable mark := (((measurable_parentObservation b 0).comp measurable_fst).prodMk
    (measurable_planarGridOrigin.comp measurable_snd)).prodMk ((measurable_planarSample hb hs hl).comp measurable_fst)
  letI : IsProbabilityMeasure (P.map mark) := isProbabilityMeasure_map mm.aemeasurable
  obtain ⟨t,_,_,rate,Q,mQ,Qgood,finish⟩ := exp_four_height_one_from_scalar_pieces (E := Z × PlanarPair) wu
  letI := mQ
  obtain ⟨t',_,_,lower,other,unit⟩ := ergodic_phase_paired_exact_height hb hs hl
    (physicalHaar b) (physicalHaar_stationary hb) (physicalHaar_ergodic hb)
  obtain ⟨x,hx⟩ := (rate.and other).exists
  have eq : t = t' := tendsto_nhds_unique hx.1 hx.2
  subst t'
  obtain ⟨ν,C,mC,same,erg⟩ := dec (P.map mark) Q (Qgood.mono fun _ h => h.1)
  letI := mC
  have one := finish (Eventually.of_forall (exp_four_scalar_piece_models unit))
    (ν : Measure (Z × PlanarPair)) C Prod.fst measurable_fst same erg
  subst t
  exact ⟨lower,unit⟩

/-- The all-phase graph and graph measure at the exponential pair. -/
theorem exp_four_all_phases_of_wu_and_decomposition (wu : MengWuPlanarProjection)
    (dec : MarkedPlanarCPDecomposition (ProjectionMark ParentObservation))
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph (Real.exp 4) (Real.exp (-2)) p I)=ENNReal.ofReal (3/2) ∧
    (Bornology.IsBounded I → ExactDimensional (graphMeasure (Real.exp 4) (Real.exp (-2)) p I) (3/2)) :=
  exp_four_all_phases_of_haar_height (exp_four_stationary_height_one wu dec).1 p hi

end Takagi
