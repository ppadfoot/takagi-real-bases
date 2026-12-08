import Takagi.Prof.PLBasic
import Takagi.FullCenterSlope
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
import Takagi.Prof.JointTreeMoments
import Takagi.Prof.ErgodicHeightTransfer
import Takagi.Prof.ColumnLimit
import Takagi.Prof.SupportedPerturbation
import Takagi.Prof.ComplexConjugateHeightOne
import Takagi.Prof.LiftedEvent
import Takagi.Prof.JointDirectionLaw

/-! # The centre slope with its own truncation

The centre slope of a perturbation, truncated after the last future crossing
of the centre for that perturbation. It is jointly measurable in the centre
and the parameter, agrees with every larger truncation, and equals the slope
of the sampled piece in parent coordinates. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

/-- Centre slope truncated after the last future crossing. -/
def fullCenterSlope (b lam : ℝ) (c : ℂ) (V : PhaseSpace) (w : ℂ) : ℝ :=
  complexCenterSlope b lam c V (codeCut (Sum.inl ()) (complexCrossingCode b c w (futureLift V) 0)) w

/-- The direction with the full centre slope. -/
def fullDirection (b lam : ℝ) (c : ℂ) (V : PhaseSpace) (w : ℂ) : HSpace 3 :=
  toH ![fullCenterSlope b lam c V w, w.re, -w.im]

theorem measurable_fullCenterSlope {b lam : ℝ} {c : ℂ} (q0 : 0 ≤ (b*lam)⁻¹) (q1 : (b*lam)⁻¹ < 1) :
    Measurable (fun p : PhaseSpace × ℂ => fullCenterSlope b lam c p.1 p.2) := by
  have mN : Measurable (fun p : PhaseSpace × ℂ => codeCut (Sum.inl ()) (complexCrossingCode b c p.2 (futureLift p.1) 0)) := by
    have h := (measurable_complexCrossingCode b c).comp
      ((measurable_futureLift.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd) :
        Measurable (fun p : PhaseSpace × ℂ => (futureLift p.1, (0:ℝ), p.2)))
    have h2 := (measurable_codeCut (Sum.inl () : Unit ⊕ ℤ × ℤ)).comp h
    simpa only [Function.comp_def] using h2
  let F (r : (PhaseSpace × ℂ) × ℕ) := complexCenterSlope b lam c r.1.1 r.2 r.1.2
  have mF : Measurable F := measurable_from_prod_countable fun N => by
    have h := measurable_complexCenterSlope (c := c) q0 q1 (cut := fun _ => N) measurable_const
    simpa only [F] using h
  have h := mF.comp (measurable_id.prodMk mN)
  simpa only [Function.comp_def, F] using h

theorem measurable_fullDirection {b lam : ℝ} {c : ℂ} (q0 : 0 ≤ (b*lam)⁻¹) (q1 : (b*lam)⁻¹ < 1) :
    Measurable (fun p : PhaseSpace × ℂ => fullDirection b lam c p.1 p.2) := by
  apply measurable_toH.comp
  apply measurable_pi_lambda; intro i
  fin_cases i
  · exact measurable_fullCenterSlope q0 q1
  · exact Complex.continuous_re.measurable.comp measurable_snd
  · exact (Complex.continuous_im.measurable.comp measurable_snd).neg

/-- Crossing at a level only depends on the phase modulo one. -/
theorem crossing_inl_iff_shift {b : ℝ} {c w : ℂ} {U U' : ℕ → ℝ} {x x' : ℝ} {j : ℕ} {m : ℤ}
    (shift : U j + b^j*x = U' j + b^j*x' + m) :
    complexCrossingCode b c w U x j = Sum.inl () ↔ complexCrossingCode b c w U' x' j = Sum.inl () := by
  unfold complexCrossingCode
  simp only
  rw [shift, show U' j + b^j*x' + m + (c^j*w).re = (U' j + b^j*x' + (c^j*w).re) + m by ring,
    floor_two_add_int, floor_two_add_int]
  constructor
  · intro h; split_ifs at h with e
    · rw [if_pos (by linarith)]
  · intro h; split_ifs at h with e
    · rw [if_pos (by rw [e])]

/-- **The piece slope is the full centre slope at the centre of the sample.** -/
theorem pieceSlope_eq_fullCenterSlope (b lam : ℝ) {c : ℂ} (w : ℂ) (V : PhaseSpace) (x : ℝ)
    (fin : EventuallyConst pieceDefault (pieceCode b c w V x)) :
    pieceSlope b lam c w V x = fullCenterSlope b lam c (V + translationOrbit b x) w := by
  set V' := V + translationOrbit b x
  set q := (b*lam)⁻¹
  have finC : EventuallyConst (Sum.inl ()) (complexCrossingCode b c w (futureLift V') 0) := by
    obtain ⟨N, hN⟩ := fin
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨m, hm⟩ := futureLift_centre_shift V b x j
    exact (crossing_inl_iff_shift hm).1 (congrArg Prod.fst (hN j hj))
  unfold pieceSlope fullCenterSlope complexCenterSlope
  simp only
  set cutP := codeCut pieceDefault (pieceCode b c w V x)
  set cutC := codeCut (Sum.inl ()) (complexCrossingCode b c w (futureLift V') 0)
  -- the future sums
  let Δ (j : ℕ) := (b*lam)^j * (tentSlope (futureLift V j + (c^j*w).re + b^j*x) - tentSlope (futureLift V j + b^j*x))
  let Δ' (j : ℕ) := (b*lam)^j * (tentSlope (phaseLift (V' j) + (c^j*w).re) - tentSlope (phaseLift (V' j)))
  have same (j : ℕ) : Δ j = Δ' j := by
    obtain ⟨m, hm⟩ := futureLift_centre_shift V b x j
    have e2 : futureLift V j + b^j*x = phaseLift (V' j) + m := by
      rw [hm, mul_zero, add_zero]; rfl
    have e1 : futureLift V j + (c^j*w).re + b^j*x = (phaseLift (V' j) + (c^j*w).re) + m := by
      rw [show futureLift V j + (c^j*w).re + b^j*x = (futureLift V j + b^j*x) + (c^j*w).re by ring, e2]; ring
    simp only [Δ, Δ', e1, e2, tentSlope_add_int]
  have vanishP : ∀ j ≥ cutP, Δ j = 0 := by
    intro j hj
    have h := congrArg Prod.fst (codeCut_spec fin j hj)
    change (if pidx (futureLift V j+b^j*x)=pidx (futureLift V j+b^j*x+(c^j*w).re) then Sum.inl () else _) = Sum.inl () at h
    split_ifs at h with e
    simp only [Δ, show futureLift V j + (c^j*w).re + b^j*x = futureLift V j+b^j*x+(c^j*w).re by ring,
      tentSlope_eq_of_half_index e.symm, sub_self, mul_zero]
  have vanishC : ∀ j ≥ cutC, Δ j = 0 := by
    intro j hj
    have h := codeCut_spec finC j hj
    change (if pidx (futureLift V' j+b^j*0)=pidx (futureLift V' j+b^j*0+(c^j*w).re) then Sum.inl () else _) = Sum.inl () at h
    split_ifs at h with e
    rw [same]
    simp only [mul_zero, add_zero, futureLift] at e
    simp only [Δ', tentSlope_eq_of_half_index e.symm, sub_self, mul_zero]
  have sums : ∑ j ∈ Finset.range cutP, Δ j = ∑ j ∈ Finset.range cutC, Δ' j := by
    rw [sum_range_eq_of_vanish vanishP vanishC]
    exact Finset.sum_congr rfl fun j _ => same j
  -- the past slopes
  have past (W : ℂ) (S : ℤ → ℝ) (hS : ∀ k : ℕ, ((S (Int.negSucc k) : ℝ) : PhaseCircle) = V (Int.negSucc k) + ((c^(Int.negSucc k)*W).re : ℝ)) :
      pastSlopeValue q (physical S b x) = complexPastSlope c q (fun k => phaseLift (V' (-(k:ℤ)))) W := by
    unfold pastSlopeValue complexPastSlope physical
    apply tsum_congr; intro k
    congr 1
    apply slope_of_circle_eq
    have idx : (-(((k+1 : ℕ) : ℤ))) = Int.negSucc k := by simp [Int.negSucc_eq]
    have hV : V' (-(((k+1 : ℕ) : ℤ))) = V (Int.negSucc k) + ((b^(Int.negSucc k) * x : ℝ) : PhaseCircle) := by
      rw [idx]; rfl
    have cz : c^(Int.negSucc k) * W = W / c^(k+1) := by rw [zpow_negSucc, div_eq_mul_inv, mul_comm]
    rw [AddCircle.coe_add, hS k, AddCircle.coe_add, (phaseLift_spec _).2, hV, cz]
    abel
  have pS := past w (perturbedLift c w V) fun k => by simp [perturbedLift, AddCircle.coe_add, (phaseLift_spec _).2]
  have pR := past 0 (fun j => phaseLift (V j)) fun k => by simp [(phaseLift_spec _).2]
  rw [pS, pR]
  simp only [Δ, Δ'] at sums
  rw [sums]
  ring

end Takagi.Prof