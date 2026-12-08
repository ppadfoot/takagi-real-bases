import Takagi.Prof.PLBasic
import Takagi.LiftedEvent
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

/-! # Projection bounds on events for one physical perturbation

For a parameter `w` of the unit disc and any event `B` of marks, the
projected information of the CP limit of the lifted windows, in the
direction `(A, Re w, -Im w)` of the sampled piece, is bounded on `B` by the
stationary exponent `t`. The direction is a measurable function of the parent
state and the piece label, obtained by averaging over the piece. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology InnerProductSpace
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb weakLawNonempty

/-- The piece label of an input at a parent state. -/
def stateLabel (b : ℝ) (c w : ℂ) (r : ParentObservation × ℝ) : ℕ := pieceLabel b c w r.1.1.1 r.2

theorem measurable_stateLabel (b : ℝ) (c w : ℂ) : Measurable (stateLabel b c w) :=
  measurable_pieceLabel_gen b c (f := fun r : ParentObservation × ℝ => r.1.1.1) (g := fun _ => w)
    (h := fun r => r.2) measurable_fst.fst.fst measurable_const measurable_snd

/-- Average slope over a piece. -/
def slopeAverage (b lam : ℝ) (c w : ℂ) : ParentObservation × ℕ → ℝ :=
  classAverage parentKernel (stateLabel b c w) (fun r => pieceSlope b lam c w r.1.1.1 r.2)

/-- Average intercept over a piece. -/
def interceptAverage (b lam : ℝ) (c w : ℂ) : ParentObservation × ℕ → ℝ :=
  classAverage parentKernel (stateLabel b c w) (fun r => pieceIntercept b lam c w r.1.1.1 r.2)

/-- The direction attached to a parent state and a label. -/
def pieceDirection (b lam : ℝ) (c w : ℂ) (st : ParentObservation × ℕ) : HSpace 3 :=
  toH ![slopeAverage b lam c w (st.1, (Nat.unpair st.2).1), w.re, -w.im]

/-- The label of a mark: the piece label paired with the indicator of an event. -/
def markLabel (b : ℝ) (c w : ℂ) (B : Set LiftedMark) (q : LiftedMark) : ℕ :=
  Nat.pair (pieceLabel b c w q.1.1.1.1 (q.2 0)) (B.indicator (fun _ => 1) q)

/-- The direction at a mark. -/
def markDirection (b lam : ℝ) (c : ℂ) (q : LiftedMark) (w : ℂ) : HSpace 3 :=
  toH ![slopeAverage b lam c w (q.1.1, pieceLabel b c w q.1.1.1.1 (q.2 0)), w.re, -w.im]

theorem pieceDirection_markLabel (b lam : ℝ) (c w : ℂ) (B : Set LiftedMark) (q : LiftedMark) :
    pieceDirection b lam c w (q.1.1, markLabel b c w B q) = markDirection b lam c q w := by
  simp [pieceDirection, markDirection, markLabel, Nat.unpair_pair]

theorem measurable_slopeAverage {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (w : ℂ) :
    Measurable (slopeAverage b lam c w) :=
  measurable_classAverage _ (measurable_stateLabel b c w)
    (measurable_pieceSlope_gen hb hs c (f := fun r : ParentObservation × ℝ => r.1.1.1) (g := fun _ => w)
      (h := fun r => r.2) measurable_fst.fst.fst measurable_const measurable_snd)

theorem measurable_interceptAverage {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (w : ℂ) : Measurable (interceptAverage b lam c w) :=
  measurable_classAverage _ (measurable_stateLabel b c w)
    (measurable_pieceIntercept_gen hb hs h1 hc (f := fun r : ParentObservation × ℝ => r.1.1.1) (g := fun _ => w)
      (h := fun r => r.2) measurable_fst.fst.fst measurable_const measurable_snd)

theorem measurable_pieceDirection {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (w : ℂ) :
    Measurable (pieceDirection b lam c w) := by
  have mu : Measurable (fun st : ParentObservation × ℕ => (st.1, (Nat.unpair st.2).1)) :=
    measurable_fst.prodMk ((measurable_of_countable (fun n : ℕ => (Nat.unpair n).1)).comp measurable_snd)
  apply measurable_toH.comp
  apply measurable_pi_lambda; intro i
  fin_cases i
  · exact (measurable_slopeAverage hb hs w).comp mu
  · exact measurable_const
  · exact measurable_const

theorem measurable_markLabel (b : ℝ) (c w : ℂ) {B : Set LiftedMark} (hB : MeasurableSet B) :
    Measurable (markLabel b c w B) := by
  have m1 : Measurable (fun q : LiftedMark => pieceLabel b c w q.1.1.1.1 (q.2 0)) :=
    measurable_pieceLabel_gen b c (f := fun q : LiftedMark => q.1.1.1.1) (g := fun _ => w)
      (h := fun q => q.2 0) measurable_fst.fst.fst.fst measurable_const ((measurable_pi_apply 0).comp measurable_snd)
  have m2 : Measurable (B.indicator (fun _ => (1:ℕ))) := measurable_const.indicator hB
  exact (measurable_of_countable (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp (m1.prodMk m2)

/-- **The averages recover the sampled slope and intercept.** -/
theorem sampled_piece_averages {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (w : ℂ) (hw : ‖w‖ ≤ 1)
    (phys : conjTranslation c w ∈ orbitGroup b) :
    ∀ᵐ z ∂intervalSourceLaw (η : Measure PhaseSpace),
      let s := parentObservation b 0 z
      let ℓ := pieceLabel b c w (timePhase b 0 z) (timeInput 0 z)
      slopeAverage b lam c w (s, ℓ) = pieceSlope b lam c w (timePhase b 0 z) (timeInput 0 z) ∧
      interceptAverage b lam c w (s, ℓ) = pieceIntercept b lam c w (timePhase b 0 z) (timeInput 0 z) := by
  set P₀ := intervalSourceLaw (η : Measure PhaseSpace)
  have joint := parentObservation_joint hb η stat 0
  have ms := measurable_parentObservation b 0
  have pos := ae_class_pos P₀ parentKernel ms (timeInput_measurable 0) joint (measurable_stateLabel b c w)
  filter_upwards [pos, sample_code_finite hb hc η stat w hw phys] with z hp hf
  intro s ℓ
  have lpos : pieceLabel b c w (timePhase b 0 z) (timeInput 0 z) ≠ 0 := codeLabel_pos hf
  have const (f : PieceArg → ℝ) (hf : ∀ y, pieceLabel b c w (timePhase b 0 z) y = ℓ →
      f (timePhase b 0 z, w, y) = f (timePhase b 0 z, w, timeInput 0 z)) :
      ∀ᵐ y ∂parentKernel s, stateLabel b c w (s, y) = stateLabel b c w (s, timeInput 0 z) →
        f (s.1.1, w, y) = f (s.1.1, w, timeInput 0 z) :=
    Eventually.of_forall fun y hy => hf y hy
  constructor
  · have := classAverage_eq parentKernel (measurable_stateLabel b c w) (f := fun r => pieceSlope b lam c w r.1.1.1 r.2)
      (s := s) (x := timeInput 0 z) hp (Eventually.of_forall fun y hy =>
        (piece_constant_of_label hb hs h1 hc w (timePhase b 0 z) hy.symm lpos).1)
    exact this
  · have := classAverage_eq parentKernel (measurable_stateLabel b c w) (f := fun r => pieceIntercept b lam c w r.1.1.1 r.2)
      (s := s) (x := timeInput 0 z) hp (Eventually.of_forall fun y hy =>
        (piece_constant_of_label hb hs h1 hc w (timePhase b 0 z) hy.symm lpos).2)
    exact this

/-- Bounds of the lifted sample. -/
theorem liftedSample_bound {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (θ : HSpace 3) (z : IntervalSource), |hForm θ (liftedSample b lam c z)| ≤ R := by
  obtain ⟨RF, RFp, bound⟩ := torus_unit_bound hb hs h1
  set CD := 1 / (1 - ‖(lam:ℂ)*c‖)
  have ac := lam_c_lt_one hb hs h1 hc
  have CDp : 0 ≤ CD := by have : 0 < 1 - ‖(lam:ℂ)*c‖ := by linarith
                          positivity
  refine ⟨1 + 2 * CD + RF, by positivity, fun θ z => ?_⟩
  refine (abs_hForm_le_sum θ _).trans ?_
  have hX : |timeInput 0 z| ≤ 1 := by
    have h := (unitRep_spec (z.2 0)).1
    show |unitRep (z.2 0)| ≤ 1
    rw [abs_of_nonneg h.1]; exact h.2.le
  have hD : ‖liftedD b lam c z‖ ≤ CD := norm_complexCoordinate_le ac _ _ _
  have hre : |(liftedD b lam c z).re| ≤ CD := (Complex.abs_re_le_norm _).trans hD
  have him : |(liftedD b lam c z).im| ≤ CD := (Complex.abs_im_le_norm _).trans hD
  have hY : |sampledHeight b lam z| ≤ RF := by
    have h := (unitRep_spec (z.2 0)).1
    exact bound _ _ ⟨h.1, h.2.le⟩
  simp only [liftedSample, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  linarith

set_option maxHeartbeats 1600000 in
/-- **Projection bound on events for one perturbation.** -/
theorem lifted_event_bound {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) {t : ℝ} (t1 : t ≤ 1)
    (rate : ∀ (T : PhaseSpace), T ∈ orbitGroup b → ∀ (label : IntervalSource × (Fin 4 → PhaseCircle) → ℕ),
      Measurable label →
        let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 4)
        let s (p : IntervalSource × (Fin 4 → PhaseCircle)) := parentObservation b 0 p.1
        let st p := (s p, label p)
        let Y (p : IntervalSource × (Fin 4 → PhaseCircle)) := torusHeight b lam ((s p).1.1+T) (timeInput 0 p.1)
        ∀ᵐ p ∂P, Tendsto (fun r : ℝ => Real.log ((condDistrib Y st P (st p)).real (ball (Y p) r))/Real.log r)
          (𝓝[>] 0) (𝓝 t))
    (w : ℂ) (hw : ‖w‖ ≤ 1) (phys : conjTranslation c w ∈ orbitGroup b)
    {B : Set LiftedMark} (hB : MeasurableSet B) :
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 4)
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod P
    let s (p : IntervalSource × (Fin 4 → PhaseCircle)) := parentObservation b 0 p.1
    let o (p : IntervalSource × (Fin 4 → PhaseCircle)) : Fin 4 → ℝ := fun i => unitRep (p.2 i)
    let u (p : IntervalSource × (Fin 4 → PhaseCircle)) := liftedSample b lam c p.1
    let ws (n : ℕ) (p : IntervalSource × (Fin 4 → PhaseCircle)) := prefixGraphState b (N n) p.1
    let mark (p : IntervalSource × (Fin 4 → PhaseCircle)) : LiftedMark := ((s p, o p), u p)
    let z := mark ∘ Prod.snd
    let Y n := sampledWindowPair P len s o u (ws n) n
    ∀ {k : ℕ → ℕ} {Q : Kernel _ (HPair 3)} [IsMarkovKernel Q], StrictMono k → MarkedSampleLimit M z Y k Q →
      ∀ l : ℕ, (∫ p in Prod.fst ⁻¹' B, hProjectedInformation l (markDirection b lam c p.1 w) p.2.1 * depthCost l
          ∂(M.map z ⊗ₘ Q)) ≤ (M.map z).real B * (t * depthCost (l+1) + (2*3+5 : ℕ)) := by
  intro P₀ P N len M s o u ws mark z Y k Q _ mono lim l
  have good : MeasurableSet {p : ℝ × ℝ | 0≤p.1 ∧ p.1<p.2 ∧ p.2≤1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  letI : StandardBorelSpace PositiveInterval := good.standardBorel
  letI : StandardBorelSpace ParentObservation :=
    @StandardBorelSpace.prod (PhaseSpace × ℝ) _ PositiveInterval _
      (@StandardBorelSpace.prod PhaseSpace _ ℝ _ inferInstance inferInstance) inferInstance
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have mo : Measurable o := measurable_pi_lambda _ fun i =>
    unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have mu : Measurable u := (measurable_liftedSample hb hs h1 hc).comp measurable_fst
  have mws (n : ℕ) : Measurable (ws n) :=
    (((measurable_parentObservation b (N n)).prodMk ((prefixInputOrigin_wholePast b (N n)).mono
      (wholePast_le b (N n)) le_rfl))).comp measurable_fst
  have mm : Measurable mark := (ms.prodMk mo).prodMk mu
  let lab := markLabel b c w B
  have ml : Measurable lab := measurable_markLabel b c w hB
  let θ := pieceDirection b lam c w
  have mθ : Measurable θ := measurable_pieceDirection hb hs w
  let st p := (s p, lab (mark p))
  have mst : Measurable st := ms.prodMk (ml.comp mm)
  let out p := hForm (θ (st p)) (u p)
  have mout : Measurable out := measurable_hForm_gen (mθ.comp mst) mu
  -- external heights
  let Yx (p : IntervalSource × (Fin 4 → PhaseCircle)) := torusHeight b lam ((s p).1.1 + conjTranslation c w) (timeInput 0 p.1)
  have mYx : Measurable Yx := by
    have mphase : Measurable (fun p : IntervalSource × (Fin 4 → PhaseCircle) => (s p).1.1 + conjTranslation c w) :=
      ms.fst.fst.add_const _
    have h := (measurable_torusHeight hb hs h1).comp (mphase.prodMk ((timeInput_measurable 0).comp measurable_fst))
    exact h
  have hr := rate (conjTranslation c w) phys (fun p => lab (mark p)) (ml.comp mm)
  -- the affine relation
  let K (q : ParentObservation × ℕ) := interceptAverage b lam c w (q.1, (Nat.unpair q.2).1)
  let Nn (q : ParentObservation × ℕ) := Real.sqrt (1 + ‖θ q‖ ^ 2)
  have Npos (q) : 0 < Nn q := Real.sqrt_pos.2 (by positivity)
  have mK : Measurable K := (measurable_interceptAverage hb hs h1 hc w).comp
    (measurable_fst.prodMk ((measurable_of_countable (fun n : ℕ => (Nat.unpair n).1)).comp measurable_snd))
  have mN : Measurable Nn := (Real.continuous_sqrt.measurable.comp
    (measurable_const.add ((continuous_norm.measurable.comp mθ).pow_const 2)))
  let φ (q : (ParentObservation × ℕ) × ℝ) := (q.2 - K q.1) / Nn q.1
  have mφ : Measurable φ := (measurable_snd.sub (mK.comp measurable_fst)).div (mN.comp measurable_fst)
  have ident : ∀ᵐ p ∂P, out p = φ (st p, Yx p) := by
    have fstP : MeasurePreserving (Prod.fst : IntervalSource × (Fin 4 → PhaseCircle) → _) P P₀ :=
      ⟨measurable_fst, by simp [P]⟩
    filter_upwards [fstP.quasiMeasurePreserving.ae (sampled_piece_averages hb hs h1 hc η stat w hw phys)] with p hp
    obtain ⟨hA, hK⟩ := hp
    have lbl : (Nat.unpair (lab (mark p))).1 = pieceLabel b c w (timePhase b 0 p.1) (timeInput 0 p.1) := by
      simp only [lab, markLabel, Nat.unpair_pair]; rfl
    have θval : θ (st p) = toH ![pieceSlope b lam c w (timePhase b 0 p.1) (timeInput 0 p.1), w.re, -w.im] := by
      simp only [θ, pieceDirection, st, lbl]
      rw [show (s p) = parentObservation b 0 p.1 from rfl, hA]
    have Kval : K (st p) = pieceIntercept b lam c w (timePhase b 0 p.1) (timeInput 0 p.1) := by
      simp only [K, st, lbl]; exact hK
    change hForm (θ (st p)) (u p) = (Yx p - K (st p)) / Nn (st p)
    rw [hForm_four, Kval]
    simp only [Nn]
    congr 1
    rw [θval]
    simp only [toH_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, u, liftedSample, Matrix.cons_val_three, pieceIntercept, Yx, s, liftedD, sampledHeight,
      Function.comp_apply]
    change _ = torusHeight b lam (timePhase b 0 p.1 + conjTranslation c w) (timeInput 0 p.1) - _
    rw [Complex.mul_re]
    ring
  -- kernels
  let Kx := condDistrib Yx st P
  have jointX : P.map (fun p => (st p, Yx p)) = P.map st ⊗ₘ Kx := (compProd_map_condDistrib mYx.aemeasurable).symm
  let κ0 := observableKernel Kx φ mφ
  have joint0 := observableKernel_joint P (P.map st) Kx st Yx mst mYx jointX φ mφ
  have joint1 : P.map (fun p => (st p, out p)) = P.map st ⊗ₘ κ0 := by
    rw [← joint0]; exact Measure.map_congr (ident.mono fun p hp => by simp only [hp])
  obtain ⟨Rb, Rbp, bnd⟩ := liftedSample_bound hb hs h1 hc
  let clip (v : ℝ) := max (-Rb) (min Rb v)
  have mc : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  let κ := observableKernel κ0 (fun q => clip q.2) (mc.comp measurable_snd)
  have supp (v) : ∀ᵐ y ∂κ v, y ∈ Icc (-Rb) Rb := by
    change ∀ᵐ y ∂(κ0 v).map clip, y ∈ Icc (-Rb) Rb
    apply (ae_map_iff (p := fun y => y ∈ Icc (-Rb) Rb) mc.aemeasurable measurableSet_Icc).2
    exact ae_of_all _ fun x => ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have joint2 : P.map (fun p => (st p, out p)) = P.map st ⊗ₘ κ := by
    apply (Measure.map_congr ?_).trans (observableKernel_joint P (P.map st) κ0 st out mst mout joint1
      (fun q => clip q.2) (mc.comp measurable_snd))
    apply ae_of_all; intro p
    have h := abs_le.1 (bnd (θ (st p)) p.1)
    simp [clip, min_eq_right h.2, max_eq_right h.1, out, u]
  have same := ae_of_ae_map mst.aemeasurable ((condDistrib_ae_eq_of_measure_eq_compProd mst mout κ joint2).and
    (condDistrib_ae_eq_of_measure_eq_compProd mst mout κ0 joint1))
  have rateκ : ∀ᵐ p ∂P, Tendsto (fun r : ℝ => Real.log ((κ (st p)).real (ball (out p) r)) / Real.log r)
      (𝓝[>] 0) (𝓝 t) := by
    filter_upwards [same, hr, ident] with p e h i
    rw [e.1.trans e.2.symm, i]
    have e0 : κ0 (st p) = (Kx (st p)).map (fun v => (v - K (st p)) / Nn (st p)) := rfl
    have e1 : φ (st p, Yx p) = (Yx p - K (st p)) / Nn (st p) := rfl
    rw [e0, e1]
    exact tendsto_rate_affine (Npos (st p)) h
  have bound := h_marked_piece_event_upper (a := 3) P ms mo mu mws ml mθ κ Rbp supp t1
    (J := {n : ℕ | (Nat.unpair n).2 = 1}) (Set.to_countable _).measurableSet joint2 rateκ mono lim l
  have pre : lab ⁻¹' {n : ℕ | (Nat.unpair n).2 = 1} = B := by
    ext q
    simp only [mem_preimage, mem_setOf_eq, lab, markLabel, Nat.unpair_pair]
    by_cases hq : q ∈ B <;> simp [hq]
  have dir (q : LiftedMark) : θ (q.1.1, lab q) = markDirection b lam c q w := pieceDirection_markLabel b lam c w B q
  rw [pre] at bound
  simp only [dir] at bound
  have marginal : M.map z = P.map mark := by
    change M.map (mark ∘ Prod.snd) = _; rw [← Measure.map_map mm measurable_snd]; simp [M]
  rw [marginal, Measure.real, Measure.map_apply mm hB]
  rw [marginal] at bound
  exact bound

end Takagi.Prof