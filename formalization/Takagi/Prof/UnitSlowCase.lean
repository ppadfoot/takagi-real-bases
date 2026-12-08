import Takagi.Prof.PLBasic
import Takagi.UnitSlowCase
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ComplexPlacement
import Takagi.Prof.ComplexRescaling
import Takagi.Prof.ComplexChildren
import Takagi.Prof.ComplexCantorCoding
import Takagi.Prof.ComplexCantorGeometry
import Takagi.Prof.ComplexDirectionMeasure
import Takagi.Prof.GoodScales
import Takagi.Prof.ComplexPhysicalDirections
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.StripMass
import Takagi.Prof.WitnessGrid
import Takagi.Prof.DyadicTransfer
import Takagi.Prof.WindowSquare
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.Prof.TransferDensity
import Takagi.Prof.SharpTransfer
import Takagi.Prof.ConjugateLocalHeight
import Takagi.Prof.ConjugateDirectionLaw
import Takagi.Prof.ComplexHeightPieces
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindow
import Takagi.Prof.PastWindowMass
import Takagi.Prof.FiniteStateLaw
import Takagi.Prof.FullPastLaw
import Takagi.Prof.PastEndpoints
import Takagi.Prof.ParentPastCells
import Takagi.Prof.ParentPieces
import Takagi.Prof.ParentSampling
import Takagi.Prof.LabelledSampling
import Takagi.Prof.HeightEntropy
import Takagi.Prof.StationaryCoding
import Takagi.Prof.HeightPower
import Takagi.Prof.IntervalHeightBound
import Takagi.Prof.TrajectoryEntropy
import Takagi.Prof.PrefixGraphLaw
import Takagi.Prof.HeightWindowSampling
import Takagi.Prof.PhaseHeightDimension
import Takagi.Prof.HeightGridEntropy
import Takagi.Prof.HorizontalGridEntropy
import Takagi.Prof.PlanarEntropyWindow
import Takagi.Prof.PrefixEntropyWindow
import Takagi.Prof.RandomPrefixInformation
import Takagi.Prof.LongPlanarWindow
import Takagi.Prof.PlanarCP
import Takagi.Prof.VerticalRefinement
import Takagi.Prof.ComponentDeficit
import Takagi.Prof.PlanarCPLower
import Takagi.Prof.MarkedFlip
import Takagi.Prof.ExponentialPieceModel
import Takagi.Prof.ConjugateSampling
import Takagi.Prof.ConjugateFullDerivative
import Takagi.Prof.ExternalEventHeight
import Takagi.Prof.LiftedSample
import Takagi.Prof.ColumnHeightWindows
import Takagi.Prof.LiftedPieces
import Takagi.Prof.CodeFiniteness
import Takagi.Prof.LiftedExternal
import Takagi.Prof.LiftedEvent
import Takagi.Prof.LiftedMean
import Takagi.Prof.ColumnLimit
import Takagi.Prof.JointTreeMoments
import Takagi.Prof.ErgodicHeightTransfer
import Takagi.Prof.SupportedPerturbation
import Takagi.Prof.ComplexConjugateHeightOne
import Takagi.Prof.JointDirectionLaw
import Takagi.Prof.FullCenterSlope
import Takagi.Prof.LiftedColumns
import Takagi.Prof.DirectionAtMarks
import Takagi.HSupported
import Takagi.AlgebraicTheoremA

/-! # The unit slow case and Theorem A

Given a contracting conjugate `c` of the base (`0 < |c| < 1`, all phase
translations `Re(c^j w)` physical, no power of `c` rational), the lifted
observation `(X, Re D, Im D, Y)` has a marked CP limit with mean entropy one
bit and vanishing column deficits. At almost every mark the piece event
bounds give the projection upper bound at the realized slopes, and the
directions `(A, Re w, -Im w)` have a law with Fourier moments carried by the
support of the parameter image. The CP endgame then forces the height
dimension to be one. A unit constant coefficient always provides such a
root, which discharges the remaining case of Theorem A. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric Polynomial
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

set_option maxHeartbeats 1600000 in
/-- **Height one along a contracting conjugate.** -/
theorem height_one_of_contracting_conjugate {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    {c : ℂ} (nz : c ≠ 0) (hc : ‖c‖ < 1) (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ))
    (phases : ∀ w : ℂ, conjTranslation c w ∈ orbitGroup b)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw b lam η := by
  let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
  let len (n : ℕ) := n*n-1
  let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
  let P := P₀.prod (gridShiftLaw 4)
  let M := (windowDepthLaw len).prod P
  let s (p : LiftedSource) := parentObservation b 0 p.1
  let o (p : LiftedSource) : Fin 4 → ℝ := fun i => unitRep (p.2 i)
  let u (p : LiftedSource) := liftedSample b lam c p.1
  let mark (p : LiftedSource) : LiftedMark := ((s p, o p), u p)
  let z := mark ∘ (Prod.snd : (ℕ → ℕ) × LiftedSource → _)
  obtain ⟨t,tp,t1,lower,rate0,rate⟩ := grid_external_event_rate hb hs h1 η stat erg 4
  obtain ⟨t',_,_,rate',k,Q,mk,mQ,lim,prop,mean,deficit⟩ := lifted_cp_column (c := c) hb hs h1 hc η stat erg
  obtain ⟨x,hx⟩ := (rate0.and rate').exists
  have eq : t=t' := tendsto_nhds_unique hx.1 hx.2
  subst t'
  letI := mQ
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable o := measurable_gridOrigin4
  have mu : Measurable u := (measurable_liftedSample hb hs h1 hc).comp measurable_fst
  have mm : Measurable mark := (ms.prodMk ma).prodMk mu
  have mz : Measurable z := mm.comp measurable_snd
  have marginal : M.map z = P.map mark := by
    change M.map (mark ∘ Prod.snd) = _; rw [← Measure.map_map mm measurable_snd]; simp [M]
  have good : MeasurableSet {p : ℝ × ℝ | 0≤p.1 ∧ p.1<p.2 ∧ p.2≤1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  letI : StandardBorelSpace PositiveInterval := good.standardBorel
  letI : StandardBorelSpace ParentObservation :=
    @StandardBorelSpace.prod (PhaseSpace × ℝ) _ PositiveInterval _
      (@StandardBorelSpace.prod PhaseSpace _ ℝ _ inferInstance inferInstance) inferInstance
  let μ := M.map z
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map mz.aemeasurable
  -- the centre phase of a mark has law η
  have center : MeasurePreserving (markCentre b) (P.map mark) (η : Measure PhaseSpace) := by
    let ν := (volume.restrict (Ico (0:ℝ) 1) : Measure ℝ)
    letI : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
    have fstP : MeasurePreserving (Prod.fst : LiftedSource → _) P P₀ := ⟨measurable_fst,by simp [P]⟩
    have H := (translated_phase_sampling b η stat ν).comp ((trajectory_phase_input η stat 0).comp fstP)
    exact ⟨measurable_markCentre b, by rw [Measure.map_map (measurable_markCentre b) mm]; exact H.map_eq⟩
  -- the projection upper bound at every parameter of the disc
  let Θ (p : LiftedMark × ℂ) := markDirection b lam c p.1 p.2
  have mΘ : Measurable Θ := measurable_markDirection hb hs
  let C (l : ℕ) := t * depthCost (l+1) + ((2*3+5 : ℕ) : ℝ)
  have upper : ∀ᵐ w ∂discLaw, ∀ l : ℕ, ∀ B : Set LiftedMark, MeasurableSet B →
      (∫ p in Prod.fst ⁻¹' B, hProjectedInformation l (Θ (p.1, w)) p.2.1 * depthCost l ∂μ ⊗ₘ Q) ≤
        μ.real B * C l := by
    have inball : ∀ᵐ w ∂discLaw, w ∈ ball (0:ℂ) 1 :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _
    filter_upwards [inball] with w hw l B hB
    have hw' : ‖w‖ ≤ 1 := by rw [mem_ball_zero_iff] at hw; exact hw.le
    exact lifted_event_bound hb hs h1 hc η stat t1 rate w hw' (phases w) hB mk lim l
  have all := h_marked_supported_slope_bound μ Q discLaw mΘ C upper
  -- the direction laws at almost every mark
  have dirs : ∀ᵐ q ∂μ, ∃ ω : Measure (HSpace 3), IsProbabilityMeasure ω ∧ VecFourierMoments ω ∧
      ∀ᵐ θ ∂ω, ∀ e ∈ 𝓝 θ, (discLaw.map (fun w => Θ (q, w))) e ≠ 0 := by
    change ∀ᵐ q ∂M.map z, _
    rw [marginal]
    have fd := center.quasiMeasurePreserving.ae (full_direction_law hb hs nz hc irr η stat.2)
    filter_upwards [fd, mark_direction_eq_full hb hs h1 hc η stat phases] with q hq he
    obtain ⟨ω, prob, fm, carried⟩ := hq
    refine ⟨ω, prob, fm, carried.mono fun θ hθ e he' => ?_⟩
    rw [discLaw_map_ne_zero]
    have same : (volume.restrict (ball (0:ℂ) 1)).map (fun w => Θ (q, w)) =
        (volume.restrict (ball (0:ℂ) 1)).map (fullDirection b lam c (markCentre b q)) := Measure.map_congr he
    rw [same]; exact hθ e he'
  -- realized slices from the column deficits
  have mixture : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ m,
      ∫ p, hColumnSliceDeficit t m l p ∂(μ ⊗ₘ Q).snd ≤ ε := by
    intro ε hε
    filter_upwards [deficit ε hε] with l hl m
    exact (integral_map measurable_snd.aemeasurable
      (measurable_hColumnSliceDeficit t m l).aestronglyMeasurable).trans_le (hl m)
  have cp : ∀ᵐ q ∂μ, DyadicCP (Q q) ∧ _ := prop
  have localZero := h_ae_mark_realized μ Q tp.le
    (h_realized_of_column_deficit μ Q (cp.mono fun _ h => h.1) tp.le mixture)
  obtain ⟨x, ⟨⟨⟨gx, dx⟩, directions⟩, hx⟩, mx⟩ :=
    d_exists_mark_one_bit μ Q (((cp.and localZero).and dirs).and all) mean
  obtain ⟨ω, prob, fm, carried⟩ := directions
  letI := prob
  have estimate : ∀ᵐ θ ∂ω, ∃ K : ℝ, ∀ n, hMarkProjectionScore n θ (Q x) ≤ t * depthCost n + K := by
    filter_upwards [carried] with θ hθ
    refine ⟨2 * t * Real.log 2 + ((2*3+5 : ℕ) : ℝ), fun n => (hx θ hθ n).trans_eq ?_⟩
    simp only [C, depthCost_add_two]; ring
  have one := h_height_one_at_supported_mark (Q x) gx.1 tp t1 dx mx ω fm estimate
  rw [one] at lower
  exact lower

end Takagi.Prof