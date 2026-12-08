import Takagi.Prof.PLBasic
import Takagi.DirectionAtMarks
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
import Takagi.Prof.JointTreeMoments
import Takagi.Prof.ErgodicHeightTransfer
import Takagi.Prof.ColumnLimit
import Takagi.Prof.SupportedPerturbation
import Takagi.Prof.ComplexConjugateHeightOne
import Takagi.Prof.JointDirectionLaw
import Takagi.Prof.FullCenterSlope

/-! # Direction laws at almost every mark

At almost every mark of the lifted windows, the directions attached to the
sampled piece agree, for almost every parameter of the unit disc, with the
directions of the full centre slope at the centre of the mark. The latter
carry a law with vector Fourier moments supported on directions of positive
parameter area. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

/-- The full centre directions agree with every large truncation on the disc. -/
theorem full_direction_law {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n≠(r:ℂ)) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ ω : Measure (HSpace 3), IsProbabilityMeasure ω ∧ VecFourierMoments ω ∧
      ∀ᵐ θ ∂ω, ∀ O ∈ 𝓝 θ, ((volume.restrict (ball (0:ℂ) 1)).map (fullDirection b lam c V)) O ≠ 0 := by
  have bp := zero_lt_one.trans hb
  filter_upwards [complex_joint_direction_law hb hs nz hc irr μ inv,
    complex_future_crossings_finite bp.ne' hc μ inv] with V hV hF
  obtain ⟨ω, prob, fm, supp⟩ := hV
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hF
  refine ⟨ω, prob, fm, ?_⟩
  have agree : ∀ w ∈ ball (0:ℂ) 1, fullDirection b lam c V w = centerDirection b lam c V N₀ w := by
    intro w hw
    have hw' : ‖w‖ ≤ 1 := by rw [mem_ball, dist_zero_right] at hw; exact hw.le
    have finC : EventuallyConst (Sum.inl ()) (complexCrossingCode b c w (futureLift V) 0) := by
      refine ⟨N₀, fun j hj => ?_⟩
      have e := hN₀ j hj w hw'
      change (if pidx (futureLift V j+b^j*0)=pidx (futureLift V j+b^j*0+(c^j*w).re) then Sum.inl () else _) = Sum.inl ()
      rw [if_pos (by simp only [mul_zero, add_zero, futureLift]; exact e.symm)]
    simp only [fullDirection, centerDirection, fullCenterSlope, complexCenterSlope]
    rw [sum_range_eq_of_vanish (B := N₀)]
    · intro j hj
      have h := codeCut_spec finC j hj
      change (if pidx (futureLift V j+b^j*0)=pidx (futureLift V j+b^j*0+(c^j*w).re) then Sum.inl () else _) = Sum.inl () at h
      split_ifs at h with e
      simp only [mul_zero, add_zero, futureLift] at e
      rw [tentSlope_eq_of_half_index e.symm, sub_self, mul_zero]
    · intro j hj
      rw [tentSlope_eq_of_half_index (hN₀ j hj w hw'), sub_self, mul_zero]
  have eqmap : (volume.restrict (ball (0:ℂ) 1)).map (fullDirection b lam c V) =
      (volume.restrict (ball (0:ℂ) 1)).map (centerDirection b lam c V N₀) :=
    Measure.map_congr ((ae_restrict_mem measurableSet_ball).mono fun w hw => agree w hw)
  rw [eqmap]; exact supp N₀

/-- Average slope with the parameter as a variable of the state. -/
def slopeAverageJ (b lam : ℝ) (c : ℂ) : (ParentObservation × ℂ) × ℕ → ℝ :=
  classAverage (parentKernel.comap Prod.fst measurable_fst) (fun r => pieceLabel b c r.1.2 r.1.1.1.1 r.2)
    (fun r => pieceSlope b lam c r.1.2 r.1.1.1.1 r.2)

theorem slopeAverage_eq_J (b lam : ℝ) (c w : ℂ) (s : ParentObservation) (n : ℕ) :
    slopeAverage b lam c w (s, n) = slopeAverageJ b lam c ((s, w), n) := rfl

theorem measurable_markDirection {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) :
    Measurable (fun p : LiftedMark × ℂ => markDirection b lam c p.1 p.2) := by
  have mlab : Measurable (fun r : (ParentObservation × ℂ) × ℝ => pieceLabel b c r.1.2 r.1.1.1.1 r.2) :=
    measurable_pieceLabel_gen b c measurable_fst.fst.fst.fst measurable_fst.snd measurable_snd
  have mf : Measurable (fun r : (ParentObservation × ℂ) × ℝ => pieceSlope b lam c r.1.2 r.1.1.1.1 r.2) :=
    measurable_pieceSlope_gen hb hs c measurable_fst.fst.fst.fst measurable_fst.snd measurable_snd
  have mJ : Measurable (slopeAverageJ b lam c) := measurable_classAverage _ mlab mf
  have ml : Measurable (fun p : LiftedMark × ℂ => pieceLabel b c p.2 p.1.1.1.1.1 (p.1.2 0)) :=
    measurable_pieceLabel_gen b c measurable_fst.fst.fst.fst.fst measurable_snd
      ((measurable_pi_apply 0).comp measurable_fst.snd)
  have mA : Measurable (fun p : LiftedMark × ℂ => slopeAverageJ b lam c ((p.1.1.1, p.2),
      pieceLabel b c p.2 p.1.1.1.1.1 (p.1.2 0))) := by
    have h := mJ.comp ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk ml)
    simpa only [Function.comp_def] using h
  apply measurable_toH.comp
  apply measurable_pi_lambda; intro i
  fin_cases i
  · simpa only [markDirection, slopeAverage_eq_J] using mA
  · exact Complex.continuous_re.measurable.comp measurable_snd
  · exact (Complex.continuous_im.measurable.comp measurable_snd).neg

/-- **At almost every mark the piece directions are the full centre directions.** -/
theorem mark_direction_eq_full {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (phases : ∀ w : ℂ, conjTranslation c w ∈ orbitGroup b) :
    let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 4)
    let s (p : IntervalSource × (Fin 4 → PhaseCircle)) := parentObservation b 0 p.1
    let o (p : IntervalSource × (Fin 4 → PhaseCircle)) : Fin 4 → ℝ := fun i => unitRep (p.2 i)
    let u (p : IntervalSource × (Fin 4 → PhaseCircle)) := liftedSample b lam c p.1
    let mark (p : IntervalSource × (Fin 4 → PhaseCircle)) : LiftedMark := ((s p, o p), u p)
    ∀ᵐ q ∂(P.map mark), ∀ᵐ w ∂(volume.restrict (ball (0:ℂ) 1)),
      markDirection b lam c q w = fullDirection b lam c (markCentre b q) w := by
  intro P s o u mark
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  have q0 : 0 ≤ (b*lam)⁻¹ := (inv_pos.mpr (mul_pos bp lp)).le
  have q1 : (b*lam)⁻¹ < 1 := (inv_lt_one₀ (mul_pos bp lp)).2 ((inv_lt_iff_one_lt_mul₀' bp).1 hs)
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have mo : Measurable o := measurable_pi_lambda _ fun i =>
    unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have mu : Measurable u := (measurable_liftedSample hb hs h1 hc).comp measurable_fst
  have mm : Measurable mark := (ms.prodMk mo).prodMk mu
  have mL := measurable_markDirection (c := c) hb hs
  have mR : Measurable (fun x : LiftedMark × ℂ => fullDirection b lam c (markCentre b x.1) x.2) := by
    have h := (measurable_fullDirection (c := c) q0 q1).comp
      (((measurable_markCentre b).comp measurable_fst).prodMk measurable_snd)
    simpa only [Function.comp_def] using h
  have mset : MeasurableSet {x : LiftedMark × ℂ | markDirection b lam c x.1 x.2 = fullDirection b lam c (markCentre b x.1) x.2} :=
    measurableSet_eq_fun mL mR
  apply (Measure.ae_ae_comm mset).2
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have hw' : ‖w‖ ≤ 1 := by rw [mem_ball, dist_zero_right] at hw; exact hw.le
  have sec : MeasurableSet {q : LiftedMark | markDirection b lam c q w = fullDirection b lam c (markCentre b q) w} :=
    measurable_prodMk_right mset
  rw [ae_map_iff mm.aemeasurable sec]
  have fstP : MeasurePreserving (Prod.fst : IntervalSource × (Fin 4 → PhaseCircle) → _) P
      (intervalSourceLaw (η : Measure PhaseSpace)) := ⟨measurable_fst, by simp [P]⟩
  filter_upwards [fstP.quasiMeasurePreserving.ae (sampled_piece_averages hb hs h1 hc η stat w hw' (phases w)),
    fstP.quasiMeasurePreserving.ae (sample_code_finite hb hc η stat w hw' (phases w))] with p hA hF
  obtain ⟨hA, -⟩ := hA
  have e := pieceSlope_eq_fullCenterSlope b lam (c := c) w (timePhase b 0 p.1) (timeInput 0 p.1)
    (fullCode_eventually hF)
  simp only [mem_setOf_eq, markDirection, fullDirection, markCentre, mark]
  have lbl : (u p) 0 = timeInput 0 p.1 := rfl
  have sV : (s p).1.1 = timePhase b 0 p.1 := rfl
  rw [lbl, sV]
  change toH ![slopeAverage b lam c w (parentObservation b 0 p.1, pieceLabel b c w (timePhase b 0 p.1) (timeInput 0 p.1)),
    w.re, -w.im] = _
  rw [hA, e]

end Takagi.Prof