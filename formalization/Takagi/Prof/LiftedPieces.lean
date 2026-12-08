import Takagi.Prof.PLBasic
import Takagi.LiftedPieces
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
import Takagi.Prof.ConjugateFullDerivative
import Takagi.Prof.ExternalEventHeight
import Takagi.Prof.ColumnHeightWindows
import Takagi.Prof.LiftedSample
import Takagi.ClassAverage
import Takagi.Prof.ConjugateSampling

/-! # Labels of the affine pieces and their measurability

The full code of an input records the future crossings, and the past
half-cells of the perturbed and of the unperturbed phase. Its label is a
natural number; equal positive labels give equal slopes and intercepts of
`F_{V+T} − F_V − Re(w D_V)`. Everything is measurable jointly in the phase,
the parameter and the input. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

/-- Past half-cell displacements of the unperturbed phase. -/
def unperturbedPastCode (b : ℝ) (V : PhaseSpace) (x : ℝ) (k : ℕ) : ℤ :=
  pidx (phaseLift (V (Int.negSucc k)) + b^(Int.negSucc k)*x) - pidx (phaseLift (V (Int.negSucc k)))

/-- The full code of an input. -/
def fullCode (b : ℝ) (c w : ℂ) (V : PhaseSpace) (x : ℝ) : ℕ → ((Unit ⊕ ℤ × ℤ) × ℤ) × ℤ :=
  fun k => (pieceCode b c w V x k, unperturbedPastCode b V x k)

/-- The label of the piece of an input: zero if the code is not eventually trivial. -/
def pieceLabel (b : ℝ) (c w : ℂ) (V : PhaseSpace) (x : ℝ) : ℕ :=
  codeLabel fullDefault (fullCode b c w V x)

/-- The intercept of `F_{V+T} − F_V − Re(w D_V)` on the piece of an input. -/
def pieceIntercept (b lam : ℝ) (c w : ℂ) (V : PhaseSpace) (x : ℝ) : ℝ :=
  torusHeight b lam (V + conjTranslation c w) x - torusHeight b lam V x -
    (w * complexCoordinate ((lam:ℂ)*c) b (futureLift V) x).re - pieceSlope b lam c w V x * x

theorem fullCode_eventually {b : ℝ} {c w : ℂ} {V : PhaseSpace} {x : ℝ}
    (h : EventuallyConst fullDefault (fullCode b c w V x)) : EventuallyConst pieceDefault (pieceCode b c w V x) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun j hj => congrArg Prod.fst (hN j hj)⟩

/-- **Equal positive labels give equal slopes and intercepts.** -/
theorem piece_constant_of_label {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (w : ℂ) (V : PhaseSpace) {x y : ℝ} (same : pieceLabel b c w V x = pieceLabel b c w V y)
    (pos : pieceLabel b c w V x ≠ 0) :
    pieceSlope b lam c w V y = pieceSlope b lam c w V x ∧
      pieceIntercept b lam c w V y = pieceIntercept b lam c w V x := by
  have eq := codeLabel_inj same pos
  have fin := fullCode_eventually (eventuallyConst_of_codeLabel pos)
  have pc : pieceCode b c w V x = pieceCode b c w V y := funext fun k => congrArg Prod.fst (congrFun eq k)
  have cells (n : ℕ) : pidx (phaseLift (V (Int.negSucc n)) + b^(Int.negSucc n)*x) =
      pidx (phaseLift (V (Int.negSucc n)) + b^(Int.negSucc n)*y) := by
    have := congrArg Prod.snd (congrFun eq n); simp only [fullCode, unperturbedPastCode] at this; linarith
  obtain ⟨hs', hi⟩ := parent_piece_identity hb hs h1 hc w V fin pc cells
  exact ⟨hs', by simpa only [pieceIntercept] using hi⟩

/-! ### Measurability -/

theorem measurable_fullCode (b : ℝ) (c : ℂ) :
    Measurable (fun p : PieceArg => fullCode b c p.2.1 p.1 p.2.2) := by
  have mU : Measurable (fun p : PieceArg => futureLift p.1) := measurable_futureLift.comp measurable_fst
  have mcc := (measurable_complexCrossingCode b c).comp (mU.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have lift (j : ℤ) : Measurable (fun p : PieceArg => phaseLift (p.1 j)) :=
    measurePreserving_phaseLift.measurable.comp ((measurable_pi_apply j).comp measurable_fst)
  have sub : Measurable (fun q : ℤ × ℤ => q.1 - q.2) := measurable_of_countable _
  have fl {f : PieceArg → ℝ} (hf : Measurable f) : Measurable (fun p => pidx (f p)) :=
    measurable_pidx.comp hf
  apply measurable_pi_lambda; intro k
  refine (Measurable.prodMk ?_ ?_).prodMk ?_
  · exact (measurable_pi_apply k).comp mcc
  · have mS : Measurable (fun p : PieceArg => perturbedLift c p.2.1 p.1 (Int.negSucc k)) :=
      (lift _).add (Complex.continuous_re.measurable.comp (measurable_const.mul measurable_snd.fst))
    have mx : Measurable (fun p : PieceArg => b^(Int.negSucc k) * p.2.2) := measurable_const.mul measurable_snd.snd
    have m1 := fl (mS.add mx)
    have m2 := fl mS
    exact sub.comp (m1.prodMk m2)
  · have mx : Measurable (fun p : PieceArg => b^(Int.negSucc k) * p.2.2) := measurable_const.mul measurable_snd.snd
    have m1 := fl ((lift (Int.negSucc k)).add mx)
    have m2 := fl (lift (Int.negSucc k))
    exact sub.comp (m1.prodMk m2)

theorem measurable_pieceLabel (b : ℝ) (c : ℂ) :
    Measurable (fun p : PieceArg => pieceLabel b c p.2.1 p.1 p.2.2) :=
  (measurable_codeLabel fullDefault).comp (measurable_fullCode b c)

theorem measurable_pieceCut (b : ℝ) (c : ℂ) :
    Measurable (fun p : PieceArg => codeCut pieceDefault (pieceCode b c p.2.1 p.1 p.2.2)) := by
  have m : Measurable (fun p : PieceArg => pieceCode b c p.2.1 p.1 p.2.2) :=
    measurable_pi_lambda _ fun k => measurable_fst.comp ((measurable_pi_apply k).comp (measurable_fullCode b c))
  exact (measurable_codeCut pieceDefault).comp m

/-- Past slopes of a measurable family of phases. -/
theorem measurable_pastSlopeValue {X : Type*} [MeasurableSpace X] {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    {P : X → ℤ → ℝ} (mP : ∀ j, Measurable (fun x => P x j)) : Measurable (fun x => pastSlopeValue q (P x)) := by
  let g (k : ℕ) (x : X) := q^(k+1)*tentSlope (P x (Int.negSucc k))
  have mg (k : ℕ) : Measurable (g k) := measurable_const.mul (measurable_tent_slope.comp (mP _))
  apply measurable_of_tendsto_metrizable (f := fun n x => ∑ k ∈ Finset.range n, g k x)
    (fun n => Finset.measurable_sum _ fun k _ => mg k)
  apply tendsto_pi_nhds.mpr; intro x
  have sm : Summable (fun k => g k x) := ((summable_geometric_of_lt_one q0 q1).mul_left q).of_norm_bounded _
    (fun k => by
      have := norm_mul_tentSlope_le q0 (k+1) (P x (Int.negSucc k))
      simpa [g, pow_succ, mul_comm] using this)
  exact sm.hasSum.tendsto_sum_nat

theorem measurable_pieceSlope {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (c : ℂ) :
    Measurable (fun p : PieceArg => pieceSlope b lam c p.2.1 p.1 p.2.2) := by
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  have q0 : 0 ≤ (b*lam)⁻¹ := (inv_pos.mpr (mul_pos bp lp)).le
  have q1 : (b*lam)⁻¹ < 1 := (inv_lt_one₀ (mul_pos bp lp)).2 ((inv_lt_iff_one_lt_mul₀' bp).1 hs)
  have lift (j : ℤ) : Measurable (fun p : PieceArg => phaseLift (p.1 j)) :=
    measurePreserving_phaseLift.measurable.comp ((measurable_pi_apply j).comp measurable_fst)
  let term (j : ℕ) (p : PieceArg) := (b*lam)^j * (tentSlope (futureLift p.1 j + (c^j*p.2.1).re + b^j*p.2.2) -
      tentSlope (futureLift p.1 j + b^j*p.2.2))
  have mterm (j : ℕ) : Measurable (term j) := by
    have mf : Measurable (fun p : PieceArg => futureLift p.1 j) := lift j
    refine measurable_const.mul ((measurable_tent_slope.comp ?_).sub (measurable_tent_slope.comp ?_))
    · exact (mf.add (Complex.continuous_re.measurable.comp (measurable_const.mul measurable_snd.fst))).add
        (measurable_const.mul measurable_snd.snd)
    · exact mf.add (measurable_const.mul measurable_snd.snd)
  let F (q : PieceArg × ℕ) := ∑ j ∈ Finset.range q.2, term j q.1
  have mF : Measurable F := measurable_from_prod_countable fun n => by
    change Measurable (fun x => ∑ j ∈ Finset.range n, term j x)
    exact Finset.measurable_sum _ fun j _ => mterm j
  have msum : Measurable (fun p : PieceArg => F (p, codeCut pieceDefault (pieceCode b c p.2.1 p.1 p.2.2))) :=
    mF.comp (measurable_id.prodMk (measurable_pieceCut b c))
  have mS := measurable_pastSlopeValue (P := fun p : PieceArg => physical (perturbedLift c p.2.1 p.1) b p.2.2)
    q0 q1 fun j => ((lift j).add (Complex.continuous_re.measurable.comp (measurable_const.mul measurable_snd.fst))).add
      (measurable_const.mul measurable_snd.snd)
  have mR := measurable_pastSlopeValue (P := fun p : PieceArg => physical (fun j => phaseLift (p.1 j)) b p.2.2)
    q0 q1 fun j => (lift j).add (measurable_const.mul measurable_snd.snd)
  exact (msum.add mS).sub mR

theorem measurable_pieceIntercept {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    Measurable (fun p : PieceArg => pieceIntercept b lam c p.2.1 p.1 p.2.2) := by
  have mt := measurable_torusHeight hb hs h1
  have m1 : Measurable (fun p : PieceArg => (p.1 + conjTranslation c p.2.1, p.2.2)) :=
    (measurable_fst.add ((measurable_conjTranslation c).comp measurable_snd.fst)).prodMk measurable_snd.snd
  have h1' := mt.comp m1
  have h2' := mt.comp (measurable_fst.prodMk measurable_snd.snd : Measurable (fun p : PieceArg => (p.1, p.2.2)))
  have mD := (measurable_complexCoordinate_joint (lam_c_lt_one hb hs h1 hc) b).comp
    ((measurable_futureLift.comp measurable_fst).prodMk measurable_snd.snd :
      Measurable (fun p : PieceArg => (futureLift p.1, p.2.2)))
  have mwD : Measurable (fun p : PieceArg => (p.2.1 * complexCoordinate ((lam:ℂ)*c) b (futureLift p.1) p.2.2).re) :=
    Complex.continuous_re.measurable.comp (measurable_snd.fst.mul mD)
  exact ((h1'.sub h2').sub mwD).sub ((measurable_pieceSlope hb hs c).mul measurable_snd.snd)

end Takagi.Prof
namespace Takagi.Prof
variable [PLProfile]
open MeasureTheory

theorem measurable_pieceLabel_gen {X : Type*} [MeasurableSpace X] (b : ℝ) (c : ℂ)
    {f : X → PhaseSpace} {g : X → ℂ} {h : X → ℝ} (mf : Measurable f) (mg : Measurable g) (mh : Measurable h) :
    Measurable (fun x => pieceLabel b c (g x) (f x) (h x)) := by
  have H := (measurable_pieceLabel b c).comp (mf.prodMk (mg.prodMk mh))
  simpa only [Function.comp_def] using H

theorem measurable_pieceSlope_gen {X : Type*} [MeasurableSpace X] {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (c : ℂ)
    {f : X → PhaseSpace} {g : X → ℂ} {h : X → ℝ} (mf : Measurable f) (mg : Measurable g) (mh : Measurable h) :
    Measurable (fun x => pieceSlope b lam c (g x) (f x) (h x)) := by
  have H := (measurable_pieceSlope hb hs c).comp (mf.prodMk (mg.prodMk mh))
  simpa only [Function.comp_def] using H

theorem measurable_pieceIntercept_gen {X : Type*} [MeasurableSpace X] {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam)
    (h1 : lam<1) (hc : ‖c‖<1)
    {f : X → PhaseSpace} {g : X → ℂ} {h : X → ℝ} (mf : Measurable f) (mg : Measurable g) (mh : Measurable h) :
    Measurable (fun x => pieceIntercept b lam c (g x) (f x) (h x)) := by
  have H := (measurable_pieceIntercept hb hs h1 hc).comp (mf.prodMk (mg.prodMk mh))
  simpa only [Function.comp_def] using H

end Takagi.Prof