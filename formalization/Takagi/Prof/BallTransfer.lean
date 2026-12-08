import Takagi.BallTransfer
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.StripMass
import Takagi.Prof.WitnessGrid
import Takagi.Prof.GoodScales
import Takagi.Prof.DyadicTransfer
import Takagi.Prof.WindowSquare
import Takagi.Prof.ZeroPhaseLaw
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Cancellation
import Takagi.Prof.MassDistribution

/-! From square estimates for the two-sided height to genuine Euclidean
balls for the original one-sided graph. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- A ball at any center maps into a single horizontal/height square.
The Lipschitz bound is uniform over all negative-index extensions. -/
theorem graph_ball_in_height_square {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ c : ℝ, 0<c ∧ ∀ (V : ℤ → ℝ) (z : ℂ) (s : ℝ), 0<s → ∃ a v : ℝ,
      graphMap b lam (fun n => V n) ⁻¹' closedBall z (c*s) ⊆
        {x | x ∈ Ico a (a+s) ∧ height tent b lam V x ∈ Ico v (v+s)} := by
  obtain ⟨C,lip⟩ := uniform_profile_minus_height_lipschitz tent_lipschitz tent_norm_le hb hs h1
  let c := (4*((C:ℝ)+1))⁻¹
  have Cpos : 0<(C:ℝ)+1 := by positivity
  have cp : 0<c := by dsimp [c]; positivity
  have scale : ((C:ℝ)+1)*c=1/4 := by dsimp [c]; field_simp; ring
  refine ⟨c,cp,?_⟩
  intro V z s sp
  let θ (n : ℕ) := V n
  let g (x : ℝ) := profileSeries tent b lam V x-height tent b lam V x
  have eq (x : ℝ) : profileSeries tent b lam V x = series b lam θ x := by
    simp only [profileSeries,series,term,θ,add_comm]
  refine ⟨z.re-s/2,z.im-g z.re-s/2,?_⟩
  intro x hx
  have norm : ‖graphMap b lam θ x-z‖ ≤ c*s := mem_closedBall.mp hx
  have X : |x-z.re| ≤ c*s := (Complex.abs_re_le_norm _).trans norm
  have F : |series b lam θ x-z.im| ≤ c*s := (Complex.abs_im_le_norm _).trans norm
  have GX : |g x-g z.re| ≤ (C:ℝ)*(c*s) :=
    ((lip V).dist_le_mul x z.re).trans (mul_le_mul_of_nonneg_left X C.2)
  have id : height tent b lam V x-(z.im-g z.re) =
      (series b lam θ x-z.im)-(g x-g z.re) := by simp only [g,eq]; ring
  have bound : |height tent b lam V x-(z.im-g z.re)| ≤ s/4 := by
    rw [id]
    have abs := abs_sub (series b lam θ x-z.im) (g x-g z.re)
    calc
      _ ≤ _ := abs.trans (add_le_add F GX)
      _ = (((C:ℝ)+1)*c)*s := by ring
      _ = s/4 := by rw [scale]; ring
  have X' : |x-z.re| ≤ s/4 := by
    have cc : c≤1/4 := by
      rw [←scale]
      exact le_mul_of_one_le_left cp.le (le_add_of_nonneg_left C.2)
    exact X.trans (by nlinarith [mul_le_mul_of_nonneg_right cc sp.le])
  exact ⟨⟨by linarith [(abs_le.mp X').1],by linarith [(abs_le.mp X').2]⟩,
    ⟨by linarith [(abs_le.mp bound).1],by linarith [(abs_le.mp bound).2]⟩⟩

end Takagi.Prof