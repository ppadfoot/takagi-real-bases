import Takagi.ComplexHeightPieces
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
import Takagi.Prof.ComplexCantorEscape
import Takagi.Prof.ComplexDirectionMeasure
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
import Takagi.Prof.ComplexPhysicalDirections
import Takagi.Prof.ConjugateLocalHeight
import Takagi.Prof.ConjugateDirectionLaw

/-! Piece identities for both coordinates of a complex conjugate. On each
crossing-code fiber, subtracting Re(wD) leaves an affine height correction.
The mark D translates by one constant on the same fiber. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- At fixed base phase and perturbation, encode each crossing by its time
and two lifted half-period indices. The zero code means no crossing. -/
def complexCrossingCode (b : ℝ) (c w : ℂ) (U : ℕ → ℝ) (x : ℝ) (j : ℕ) : Unit ⊕ (ℤ × ℤ) :=
  let z := U j + b^j*x
  let i := pidx (z)
  let k := pidx (z+(c^j*w).re)
  if i=k then Sum.inl () else Sum.inr (i,k)

/-- The coefficient obtained on the local height pieces is the same function
used for the joint direction law at the stationary center. -/
theorem complexCenterSlope_eq_height_coefficient (b lam : ℝ) (c : ℂ) (V : PhaseSpace) (N : ℕ) (w : ℂ) :
    let T : PhaseSpace := fun j => ((c^j*w).re:PhaseCircle)
    complexCenterSlope b lam c V N w =
      pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift ((V+T) j)) -
      pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift (V j)) +
      ∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (phaseLift (V j)+(c^j*w).re)-tentSlope (phaseLift (V j))) := by
  intro T
  have P (v : ℂ) : complexPastSlope c (b*lam)⁻¹ (fun k => phaseLift (V (-(k:ℤ)))) v =
      pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift ((V+(fun i : ℤ => ((c^i*v).re:PhaseCircle))) j)) := by
    apply tsum_congr; intro n
    congr 1
    apply slope_of_circle_eq
    simp only [AddCircle.coe_add,(phaseLift_spec _).2,Pi.add_apply,Int.natCast_succ,
      zpow_negSucc,div_eq_inv_mul]
    rfl
  change _ - _ + _ = _
  rw [P w,P 0]
  simp [T]

theorem conjugate_future_crossings_finite {b c : ℝ} (hb : b ≠ 0) (hc : |c| < 1)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, |w|≤1 →
      pidx (phaseLift (V (n:ℤ))+c^n*w) = pidx (phaseLift (V (n:ℤ))) := by
  obtain ⟨q,hcq,hq⟩ := exists_between hc
  have qp := (abs_nonneg c).trans_lt hcq
  have clear := stationary_scaled_avoids_knots hb qp.le hq μ inv (fun n => (n:ℤ))
    (fun n => q^n) (fun n => (abs_of_pos (pow_pos qp n)).le)
  filter_upwards [clear] with V h
  obtain ⟨d,hd,H⟩ := h
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (abs_nonneg c) qp.le)
    ((div_lt_one qp).2 hcq)).eventually_lt_const hd
  filter_upwards [small] with n hn
  intro w hw
  have step : |(c/q)^n*w| < d := by
    rw [abs_mul,abs_pow,abs_div,abs_of_pos qp]
    exact (mul_le_of_le_one_right (pow_nonneg (div_nonneg (abs_nonneg c) qp.le) n) hw).trans_lt hn
  have e : q^n*((c/q)^n*w) = c^n*w := by rw [←mul_assoc,←mul_pow,mul_div_cancel₀ _ qp.ne']
  simpa only [e] using H _ step n

theorem complex_future_crossings_finite {b : ℝ} {c : ℂ} (hb : b≠0) (hc : ‖c‖<1)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖≤1 →
      pidx (phaseLift (V (n:ℤ))+(c^n*w).re) = pidx (phaseLift (V (n:ℤ))) := by
  have finite := conjugate_future_crossings_finite (c := ‖c‖) hb (by simpa using hc) μ inv
  filter_upwards [finite] with V hv
  filter_upwards [hv] with n hn
  intro w hw
  by_cases zero : ‖c‖^n=0
  · have cp : c^n=0 := norm_eq_zero.mp (by simpa using zero)
    simp [cp]
  have pos := lt_of_le_of_ne (pow_nonneg (norm_nonneg c) n) (Ne.symm zero)
  have bound : |(c^n*w).re|≤‖c‖^n := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul,norm_pow]; exact mul_le_of_le_one_right pos.le hw)
  have H := hn ((c^n*w).re/‖c‖^n) (by rwa [abs_div,abs_of_pos pos,div_le_one pos])
  rwa [mul_div_cancel₀ _ zero] at H

end Takagi.Prof