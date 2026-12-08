import Takagi.ConjugateLocalHeight
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.GoodScales
import Takagi.Prof.ZeroPhaseLaw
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
import Takagi.ConjugatePieces
import Takagi.ConjugatePhase

/-! Piece formulas at the actual center of a stationary tent phase. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory
open scoped ENNReal Topology

private theorem future_increment_sum {b lam : ℝ} (lp : 0 ≤ lam) (h1 : lam<1)
    (U : ℤ → ℝ) (h : ℝ) :
    (∑' n : ℕ, incrementTerm tent b lam U (n:ℤ) h) =
      series b lam (fun n => U n) h-series b lam (fun n => U n) 0 := by
  rw [series,series,←(summable_term lp h1 b _ h).tsum_sub (summable_term lp h1 b _ 0)]
  apply tsum_congr; intro n
  simp only [incrementTerm,term,zpow_natCast,mul_zero,zero_add,mul_sub]
  rw [add_comm (U n)]

private theorem past_increment_sum (b lam : ℝ) (U : ℤ → ℝ) (h : ℝ)
    (clear : ∀ n : ℕ, pidx (U (Int.negSucc n)+b^(Int.negSucc n)*h)=pidx (U (Int.negSucc n))) :
    (∑' n : ℕ, incrementTerm tent b lam U (Int.negSucc n) h)=pastSlopeValue (b*lam)⁻¹ U*h := by
  rw [pastSlopeValue,←tsum_mul_right]
  apply tsum_congr; intro n
  simp only [incrementTerm,tent_increment_on_piece _ _ (clear n),add_sub_cancel_left]
  have eq : lam^(Int.negSucc n)*b^(Int.negSucc n)=(b*lam)⁻¹^(n+1) := by
    simp [zpow_negSucc,mul_pow,inv_pow,mul_comm]
  rw [←eq]; ring

theorem height_on_clear_past {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (U : ℤ → ℝ) (h : ℝ) (clear : ∀ n : ℕ,
      pidx (U (Int.negSucc n)+b^(Int.negSucc n)*h)=pidx (U (Int.negSucc n))) :
    height tent b lam U h =
      series b lam (fun n => U n) h-series b lam (fun n => U n) 0 +
        pastSlopeValue (b*lam)⁻¹ U*h := by
  let f (j : ℤ) := incrementTerm tent b lam U j h
  have sm : Summable f := summable_increment tent_lipschitz tent_norm_le hb hs h1 U h
  have sp : Summable (fun n : ℕ => f (n:ℤ)) := sm.comp_injective Nat.cast_injective
  have sn : Summable (fun n : ℕ => f (-((n:ℤ)+1))) := sm.comp_injective
    (i := fun n : ℕ => -((n:ℤ)+1)) (by intro i j eq; dsimp at eq; omega)
  change (∑' j, f j)=_
  rw [tsum_of_nat_of_neg_add_one sp sn]
  exact congrArg₂ (·+·) (future_increment_sum ((inv_pos.mpr (zero_lt_one.trans hb)).trans hs).le h1 U h)
    (past_increment_sum b lam U h clear)

end Takagi.Prof