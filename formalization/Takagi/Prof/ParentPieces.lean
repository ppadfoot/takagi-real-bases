import Takagi.Prof.PLBasic
import Takagi.ParentPieces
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
import Takagi.PieceCodes
import Takagi.Prof.ParentPastCells
import Takagi.Prof.ConjugateLocalHeight

/-! # Affine pieces of the perturbed height in parent coordinates

Fix a two-sided phase `V` and a complex parameter `w`. The physical
translation `T_j = Re(c^j w)` perturbs every level. Two inputs with the same
crossing code at the future levels, the same half-cells of the perturbed
phase at the past levels, and the same half-cells of `V` at the past levels,
have the same slope and the same intercept of
`F_{V+T} − F_V − Re(w D_V)`, where `D_V` is the complex coordinate of the future
levels. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Displacement of the half-cell of a past level of the perturbed phase. -/
def perturbedPastCode (b : ℝ) (c w : ℂ) (V : PhaseSpace) (x : ℝ) (k : ℕ) : ℤ :=
  pidx (perturbedLift c w V (Int.negSucc k) + b^(Int.negSucc k)*x) - pidx (perturbedLift c w V (Int.negSucc k))

/-- The piece code: future crossings and past half-cells of the perturbed phase. -/
def pieceCode (b : ℝ) (c w : ℂ) (V : PhaseSpace) (x : ℝ) : ℕ → (Unit ⊕ ℤ × ℤ) × ℤ :=
  fun k => (complexCrossingCode b c w (futureLift V) x k, perturbedPastCode b c w V x k)

/-- Slope of the perturbation on the piece of an input. -/
def pieceSlope (b lam : ℝ) (c w : ℂ) (V : PhaseSpace) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (codeCut pieceDefault (pieceCode b c w V x)), (b*lam)^j *
      (tentSlope (futureLift V j + (c^j*w).re + b^j*x) - tentSlope (futureLift V j + b^j*x))) +
    pastSlopeValue (b*lam)⁻¹ (physical (perturbedLift c w V) b x) -
    pastSlopeValue (b*lam)⁻¹ (physical (fun j => phaseLift (V j)) b x)

theorem slope_change_eq_of_code {b : ℝ} {c w : ℂ} {U : ℕ → ℝ} {x y : ℝ} {j : ℕ}
    (same : complexCrossingCode b c w U x j = complexCrossingCode b c w U y j) :
    tentSlope (U j + (c^j*w).re + b^j*x) - tentSlope (U j + b^j*x) =
      tentSlope (U j + (c^j*w).re + b^j*y) - tentSlope (U j + b^j*y) := by
  have rw1 (t : ℝ) : U j + (c^j*w).re + b^j*t = U j + b^j*t + (c^j*w).re := by ring
  rw [rw1, rw1]
  change (if pidx (U j+b^j*x)=pidx (U j+b^j*x+(c^j*w).re) then Sum.inl () else Sum.inr (pidx (U j+b^j*x),pidx (U j+b^j*x+(c^j*w).re))) =
    (if pidx (U j+b^j*y)=pidx (U j+b^j*y+(c^j*w).re) then Sum.inl () else Sum.inr (pidx (U j+b^j*y),pidx (U j+b^j*y+(c^j*w).re))) at same
  split_ifs at same with X Y Y
  · rw [tentSlope_eq_of_half_index X.symm, tentSlope_eq_of_half_index Y.symm]; ring
  · obtain ⟨Z, V⟩ : pidx (U j+b^j*x)=pidx (U j+b^j*y) ∧ pidx (U j+b^j*x+(c^j*w).re)=pidx (U j+b^j*y+(c^j*w).re) := by
      simpa using same
    rw [tentSlope_eq_of_half_index Z, tentSlope_eq_of_half_index V]

theorem pastSlope_eq_of_cells {b q : ℝ} {R : ℤ → ℝ} {x y : ℝ}
    (cells : ∀ n : ℕ, pidx (R (Int.negSucc n) + b^(Int.negSucc n)*x) = pidx (R (Int.negSucc n) + b^(Int.negSucc n)*y)) :
    pastSlopeValue q (physical R b x) = pastSlopeValue q (physical R b y) := by
  unfold pastSlopeValue physical
  congr 1; funext k; rw [tentSlope_eq_of_half_index (cells k)]

/-- **Affine pieces.** Inputs with the same piece code and the same past
half-cells of the unperturbed phase have the same slope and the same
intercept. -/
theorem parent_piece_identity {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (w : ℂ) (V : PhaseSpace) {x y : ℝ}
    (fin : EventuallyConst pieceDefault (pieceCode b c w V x))
    (same : pieceCode b c w V x = pieceCode b c w V y)
    (cellsV : ∀ n : ℕ, pidx (phaseLift (V (Int.negSucc n)) + b^(Int.negSucc n)*x) =
      pidx (phaseLift (V (Int.negSucc n)) + b^(Int.negSucc n)*y)) :
    let D := complexCoordinate ((lam:ℂ)*c) b (futureLift V)
    let Z (t : ℝ) := torusHeight b lam (V + conjTranslation c w) t - torusHeight b lam V t
    pieceSlope b lam c w V y = pieceSlope b lam c w V x ∧
      Z y - (w * D y).re - pieceSlope b lam c w V y * y = Z x - (w * D x).re - pieceSlope b lam c w V x * x := by
  intro D Z
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  have ac : ‖(lam:ℂ)*c‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg lp.le]
    nlinarith [mul_nonneg lp.le (sub_nonneg.mpr hc.le), norm_nonneg c]
  set U := futureLift V
  set R : ℤ → ℝ := fun j => phaseLift (V j)
  set S := perturbedLift c w V
  set N := codeCut pieceDefault (pieceCode b c w V x)
  have finy : EventuallyConst pieceDefault (pieceCode b c w V y) := same ▸ fin
  have Ny : codeCut pieceDefault (pieceCode b c w V y) = N := by rw [← same]
  have codeEq : complexCrossingCode b c w U x = complexCrossingCode b c w U y :=
    funext fun k => congrArg Prod.fst (congrFun same k)
  have pastEq (k : ℕ) : perturbedPastCode b c w V x k = perturbedPastCode b c w V y k :=
    congrArg Prod.snd (congrFun same k)
  have cellsS (n : ℕ) : pidx (S (Int.negSucc n) + b^(Int.negSucc n)*x) = pidx (S (Int.negSucc n) + b^(Int.negSucc n)*y) := by
    have := pastEq n; simp only [perturbedPastCode] at this; linarith
  have tail : ∀ j ≥ N, complexCrossingCode b c w U x j = Sum.inl () := fun j hj =>
    congrArg Prod.fst (codeCut_spec fin j hj)
  -- equal slopes
  have slopeEq : pieceSlope b lam c w V y = pieceSlope b lam c w V x := by
    unfold pieceSlope
    rw [Ny, pastSlope_eq_of_cells (R := S) cellsS, pastSlope_eq_of_cells (R := R) cellsV]
    congr 2
    apply Finset.sum_congr rfl; intro j _
    rw [slope_change_eq_of_code (congrFun codeEq j)]
  refine ⟨slopeEq, ?_⟩
  -- heights through real lifts
  have hS (t : ℝ) : torusHeight b lam (V + conjTranslation c w) t = height tent b lam S t := by
    rw [← perturbedLift_coe, torusHeight_of_real]
  have hR (t : ℝ) : torusHeight b lam V t = height tent b lam R t := by
    conv_lhs => rw [← phaseLift_coe V]
    exact torusHeight_of_real _ _ _ _
  have clearS : ∀ n : ℕ, pidx (physical S b x (Int.negSucc n)+b^(Int.negSucc n)*(y-x)) =
      pidx (physical S b x (Int.negSucc n)) := fun n => by
    simp only [physical]; rw [show S (Int.negSucc n) + b^(Int.negSucc n)*x + b^(Int.negSucc n)*(y-x) =
      S (Int.negSucc n) + b^(Int.negSucc n)*y by ring]; exact (cellsS n).symm
  have clearR : ∀ n : ℕ, pidx (physical R b x (Int.negSucc n)+b^(Int.negSucc n)*(y-x)) =
      pidx (physical R b x (Int.negSucc n)) := fun n => by
    simp only [physical]; rw [show R (Int.negSucc n) + b^(Int.negSucc n)*x + b^(Int.negSucc n)*(y-x) =
      R (Int.negSucc n) + b^(Int.negSucc n)*y by ring]; exact (cellsV n).symm
  have stepS := height_on_clear_past hb hs h1 (physical S b x) (y-x) clearS
  have stepR := height_on_clear_past hb hs h1 (physical R b x) (y-x) clearR
  have trS := height_translate tent_lipschitz tent_norm_le hb hs h1 S x (y-x)
  have trR := height_translate tent_lipschitz tent_norm_le hb hs h1 R x (y-x)
  rw [add_sub_cancel] at trS trR
  have serEq (P : ℤ → ℝ) (t : ℝ) : series b lam (fun n => physical P b x n) t = series b lam (fun n => P n) (x+t) := by
    unfold series term physical; congr 1; funext n; congr 2; push_cast; rw [zpow_natCast]; ring
  rw [serEq, serEq, add_zero, add_sub_cancel] at stepS stepR
  have W : (fun n : ℕ => S n) = fun j => U j + (c^j*w).re := by
    funext n; simp [S, U, perturbedLift, futureLift]
  have Rn : (fun n : ℕ => R n) = U := by funext n; simp [R, U, futureLift]
  rw [W] at stepS; rw [Rn] at stepR
  have id := complex_future_piece_identities lp.le h1 ac U x y N tail codeEq
  dsimp only at id
  have total : Z y - Z x =
      (pieceSlope b lam c w V x) * (y - x) + (w * (D y - D x)).re := by
    simp only [Z, hS, hR]
    have e1 : height tent b lam S y - height tent b lam R y - (height tent b lam S x - height tent b lam R x) =
        (height tent b lam S y - height tent b lam S x) - (height tent b lam R y - height tent b lam R x) := by ring
    rw [e1, ← trS, ← trR, stepS, stepR]
    unfold pieceSlope
    have fsum : ∑ j ∈ Finset.range N, (b*lam)^j * (tentSlope (futureLift V j + (c^j*w).re + b^j*x) -
        tentSlope (futureLift V j + b^j*x)) = ∑ j ∈ Finset.range N, (b*lam)^j *
        (tentSlope ((fun j => U j + (c^j*w).re) j + b^j*x) - tentSlope (U j + b^j*x)) := rfl
    rw [fsum]
    linear_combination id.1
  rw [slopeEq]
  have := total
  simp only [mul_sub, Complex.sub_re] at this ⊢
  linarith

end Takagi.Prof