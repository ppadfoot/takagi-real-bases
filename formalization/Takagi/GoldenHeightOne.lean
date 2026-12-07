import Takagi.SupportedHeightOne
import Takagi.SharpZeroPhase
import Takagi.ErgodicHeightTransfer

/-! Sharp golden graph dimension from Wu and ordinary CP ergodic decomposition. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- At every supercritical golden amplitude the height of each shift-ergodic stationary law has
the full lower dimension needed for the sharp zero-phase transfer. -/
theorem golden_ergodic_height_one (wu : MengWuPlanarProjection)
    (dec : PlanarCPErgodicDecomposition) {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws goldenRatio) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw goldenRatio lam η ∧
      ∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel one_lt_gold hs h1 V) 1 := by
  let b := goldenRatio
  let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 2)
  let M := (windowDepthLaw (fun n => n*n-1)).prod P
  let mark (p : ShiftedPlanarSource) := ((parentObservation b 0 p.1,planarGridOrigin p.2),planarSample b lam p.1)
  let z := mark ∘ (Prod.snd : (ℕ → ℕ) × ShiftedPlanarSource → _)
  let μ := M.map z
  have mz : Measurable z := ((((measurable_parentObservation b 0).comp measurable_fst).prodMk
    (measurable_planarGridOrigin.comp measurable_snd)).prodMk
      ((measurable_planarSample one_lt_gold hs h1).comp measurable_fst)).comp measurable_snd
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map mz.aemeasurable
  obtain ⟨t,A,k,Q,tp,t1,lower,parent,mA,_,mQ,_,cp,mean,deficit,dirs,upper⟩ := golden_marked_estimate_for_law hs h1 η stat erg
  letI := mQ
  let slope (p : ProjectionMark ParentObservation × ℝ) := A (goldenCenterPhase p.1,p.2)
  have ms : Measurable slope := mA.comp ((measurable_goldenCenterPhase.comp measurable_fst).prodMk measurable_snd)
  have all := marked_supported_slope_bound μ Q ms t upper
  have localZero := ae_zero_mark_deficit μ Q dec (cp.mono fun _ h => h.1) tp.le deficit
  obtain ⟨x,⟨⟨⟨gx,dx⟩,directions⟩,hx⟩,mx⟩ :=
    exists_mark_one_bit μ Q (((cp.and localZero).and dirs).and all) mean
  obtain ⟨ω,prob,na,carried⟩ := directions
  letI := prob
  letI := na
  have estimate : ∀ᵐ a ∂ω, ∃ K : ℝ, ∀ n, markProjectionScore n a (Q x) ≤ t*depthCost n+K := by
    filter_upwards [carried] with a ha
    obtain ⟨m,hm⟩ := hx a ha
    refine ⟨4*(t*Real.log 2)+(2*(m+2)+1:ℕ),fun n => (hm n).trans_eq ?_⟩
    simp [depthCost,Real.log_pow,Real.log_inv]; ring
  have one := height_one_at_supported_mark wu dec (Q x) gx.1 gx.2 tp.le t1 dx mx ω estimate
  obtain ⟨t',_,_,_,parent',unit⟩ := ergodic_phase_paired_exact_height one_lt_gold hs h1 η
    stat erg
  obtain ⟨y,h⟩ := (parent.and parent').exists
  have eq : t=t' := tendsto_nhds_unique h.1 h.2
  subst t'
  rw [one] at lower unit
  exact ⟨lower,unit⟩

theorem golden_height_one_of_wu_and_decomposition (wu : MengWuPlanarProjection)
    (dec : PlanarCPErgodicDecomposition) {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    HeightOneForLaw goldenRatio lam (physicalHaar goldenRatio) ∧
      ∀ᵐ V ∂(physicalHaar goldenRatio : Measure PhaseSpace), localProjectionRate (unitHeightKernel one_lt_gold hs h1 V) 1 :=
  golden_ergodic_height_one wu dec hs h1 (physicalHaar goldenRatio) (physicalHaar_stationary one_lt_gold) (physicalHaar_ergodic one_lt_gold)

/-- Hausdorff dimension of the unshifted golden graph for the whole supercritical interval. -/
theorem golden_zero_phase_sharp (wu : MengWuPlanarProjection) (dec : PlanarCPErgodicDecomposition)
    {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1)
    {I : Set ℝ} (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    dimH (graph goldenRatio lam 0 I)=ENNReal.ofReal (2+Real.log lam/Real.log goldenRatio) ∧
    ExactDimensional (graphMeasure goldenRatio lam 0 I) (2+Real.log lam/Real.log goldenRatio) :=
  zero_phase_sharp_of_haar_height one_lt_gold hs h1 (golden_height_one_of_wu_and_decomposition wu dec hs h1).1 hi hI

/-- The 5/4 test for the golden base and amplitude φ^(−3/4). -/
theorem golden_five_fourths_of_wu_and_decomposition (wu : MengWuPlanarProjection)
    (dec : PlanarCPErgodicDecomposition)
    {I : Set ℝ} (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    dimH (graph goldenRatio (goldenRatio^(-(3/4:ℝ))) 0 I)=ENNReal.ofReal (5/4) ∧
    ExactDimensional (graphMeasure goldenRatio (goldenRatio^(-(3/4:ℝ))) 0 I) (5/4) := by
  have hs : goldenRatio⁻¹ < goldenRatio^(-(3/4:ℝ)) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_gold (by norm_num)
  have hl := Real.rpow_lt_one_of_one_lt_of_neg one_lt_gold (by norm_num : -(3/4:ℝ)<0)
  exact golden_sharp_of_haar_height (golden_height_one_of_wu_and_decomposition wu dec hs hl).1 hi hI

/-- Sharp graph and natural measure for a prescribed golden phase in the physical orbit closure. -/
theorem golden_physical_phase_sharp (wu : MengWuPlanarProjection) (dec : PlanarCPErgodicDecomposition)
    {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) {V : ℤ → ℝ}
    (hV : (fun i => (V i : PhaseCircle)) ∈ orbitGroup goldenRatio) {I : Set ℝ} (hi : (interior I).Nonempty) :
    let d := 2+Real.log lam/Real.log goldenRatio
    dimH (graph goldenRatio lam (fun n => V n) I)=ENNReal.ofReal d ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure goldenRatio lam (fun n => V n) I) d) :=
  physical_phase_sharp_of_haar_height one_lt_gold hs h1 (golden_height_one_of_wu_and_decomposition wu dec hs h1).1 hV hi

/-- The unshifted formula applies also to unbounded sets with nonempty interior. -/
theorem golden_graph_dimension (wu : MengWuPlanarProjection) (dec : PlanarCPErgodicDecomposition)
    {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph goldenRatio lam 0 I)=ENNReal.ofReal (2+Real.log lam/Real.log goldenRatio) :=
  (golden_physical_phase_sharp wu dec hs h1 (V := 0) (by exact (orbitGroup goldenRatio).zero_mem) hi).1

/-- Sharp golden graph dimension and exact graph measure for every prescribed
one-sided real phase sequence throughout the supercritical regime. -/
theorem golden_prescribed_phase_sharp (wu : MengWuPlanarProjection) (dec : PlanarCPErgodicDecomposition)
    {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) (p : ℕ → ℝ)
    {I : Set ℝ} (hi : (interior I).Nonempty) :
    let d := 2+Real.log lam/Real.log goldenRatio
    dimH (graph goldenRatio lam p I)=ENNReal.ofReal d ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure goldenRatio lam p I) d) := by
  let V (j : ℤ) := p j.toNat
  have est : StationaryHeightOne goldenRatio lam univ :=
    height_lower_of_ergodic_laws one_lt_gold hs h1 isClosed_univ
      (fun η hη erg => (golden_ergodic_height_one wu dec hs h1 η hη.1 erg).1)
  have sh : MapsTo phaseShift univ univ := mapsTo_univ _ _
  have tr (w : orbitGroup goldenRatio) : MapsTo (fun z : PhaseSpace => z+w.val) univ univ := mapsTo_univ _ _
  have inc : (fun j => (V j : PhaseCircle)) ∈ (univ : Set PhaseSpace) := mem_univ _
  constructor
  · simpa only [V,Int.toNat_natCast] using prescribed_phase_graph_dimension one_lt_gold hs h1 isClosed_univ sh tr est inc hi
  · intro hI
    simpa only [V,Int.toNat_natCast] using (sharp_graph_of_stationary_height one_lt_gold hs h1 isClosed_univ sh tr est inc hi hI).2

/-- The golden 5/4 test for an arbitrary one-sided real phase sequence. -/
theorem golden_five_fourths_every_phase (wu : MengWuPlanarProjection) (dec : PlanarCPErgodicDecomposition)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph goldenRatio (goldenRatio^(-(3/4:ℝ))) p I)=ENNReal.ofReal (5/4) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure goldenRatio (goldenRatio^(-(3/4:ℝ))) p I) (5/4)) := by
  have hs : goldenRatio⁻¹ < goldenRatio^(-(3/4:ℝ)) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_gold (by norm_num)
  have hl := Real.rpow_lt_one_of_one_lt_of_neg one_lt_gold (by norm_num : -(3/4:ℝ)<0)
  have d : 2+Real.log (goldenRatio^(-(3/4:ℝ)))/Real.log goldenRatio = 5/4 := by
    rw [Real.log_rpow (zero_lt_one.trans one_lt_gold)]
    field_simp [(Real.log_pos one_lt_gold).ne']
    <;> ring
  simpa only [d] using golden_prescribed_phase_sharp wu dec hs hl p hi

end Takagi
