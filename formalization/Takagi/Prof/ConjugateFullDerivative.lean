import Takagi.Prof.PLBasic
import Takagi.ConjugateFullDerivative
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.GoodScales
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
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ConjugateDirectionLaw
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
import Takagi.Prof.ConjugateSampling

/-! Differentiability of the full difference of the two physical heights.
A displacement may leave its original crossing piece. The quotient for a
level outside its knot-free neighbourhood is controlled by the amplitude
of the conjugate translation divided by that neighbourhood's radius. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

theorem series_difference_derivative {b lam k d a : ℝ} (lp : 0 ≤ lam)
    (h1 : lam < 1) (kp : 0 < k) (hd : 0 < d) (ap : 0 ≤ a) (fast : a*k<1)
    (U W : ℕ → ℝ) (N : ℕ)
    (amp : ∀ h j, |term b lam W j h-term b lam U j h| ≤ a^j)
    (clear : ∀ j h, k^j*|h| < d →
      pidx (W j+b^j*h)=pidx (W j) ∧ pidx (U j+b^j*h)=pidx (U j))
    (tail : ∀ j ≥ N, tentSlope (W j)=tentSlope (U j)) :
    HasDerivAt (fun h => series b lam W h-series b lam U h)
      (∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (W j)-tentSlope (U j))) 0 := by
  let f h j := term b lam W j h-term b lam U j h
  let slope j := (b*lam)^j*(tentSlope (W j)-tentSlope (U j))
  let diff h j := (f h j-f 0 j)/h
  have sm h : Summable (f h) := (summable_term lp h1 b W h).sub (summable_term lp h1 b U h)
  have ss : Summable (fun j => |slope j|) := summable_of_ne_finset_zero (s := Finset.range N)
    (fun j hj => by simp [slope,tail j (by simpa using hj)])
  have near (j : ℕ) {h : ℝ} (nz : h ≠ 0) (hh : k^j*|h| < d) : diff h j = slope j := by
    obtain ⟨cw,cu⟩ := clear j h hh
    have piece (V : ℕ → ℝ) (yes : pidx (V j+b^j*h)=pidx (V j)) :
        term b lam V j h-term b lam V j 0=lam^j*(tentSlope (V j)*(b^j*h)) := by
      rw [term,term,mul_zero,zero_add,←mul_sub,add_comm (b^j*h),tent_increment_on_piece _ _ yes,
        add_sub_cancel_left]
    dsimp [diff,f,slope]
    rw [div_eq_iff nz,mul_pow]
    linear_combination piece W cw - piece U cu
  have each (j : ℕ) : Tendsto (fun h => diff h j) (𝓝[≠] 0) (𝓝 (slope j)) := by
    have small : ∀ᶠ h : ℝ in 𝓝 0, k^j*|h| < d :=
      (isOpen_lt (continuous_const.mul continuous_abs) continuous_const).mem_nhds (by simpa using hd)
    apply tendsto_const_nhds.congr'
    filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h hh nz
    exact (near j nz hh).symm
  have bound : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ j, ‖diff h j‖ ≤ |slope j|+(2/d)*(a*k)^j := by
    filter_upwards [self_mem_nhdsWithin] with h hn
    have nz : h ≠ 0 := hn
    intro j
    by_cases small : k^j*|h|<d
    · rw [near j nz small,Real.norm_eq_abs]; exact le_add_of_nonneg_right (by positivity)
    have hh := le_of_not_gt small
    have bd : |f h j-f 0 j| ≤ ((2/d)*a^j)*(k^j*|h|) := calc
      _ ≤ |f h j|+|f 0 j| := abs_sub _ _
      _ ≤ a^j+a^j := add_le_add (amp h j) (amp 0 j)
      _ = ((2/d)*a^j)*d := by field_simp; ring
      _ ≤ _ := by gcongr
    have sharp : ‖diff h j‖ ≤ (2/d)*(a*k)^j := by
      change |(f h j-f 0 j)/h| ≤ _
      rw [abs_div,div_le_iff₀ (abs_pos.mpr nz),mul_pow]
      linarith only [show ((2/d)*a^j)*(k^j*|h|) = 2/d*(a^j*k^j)*|h| by ring,bd]
    exact sharp.trans (le_add_of_nonneg_left (abs_nonneg _))
  have limit := tendsto_tsum_of_dominated_convergence
    (ss.add ((summable_geometric_of_lt_one (mul_nonneg ap kp.le) fast).mul_left (2/d))) each bound
  have tsumS : ∑' j, slope j = ∑ j ∈ Finset.range N, slope j :=
    tsum_eq_sum (fun j hj => by simp [slope,tail j (by simpa using hj)])
  have val h : ∑' j, f h j = series b lam W h-series b lam U h :=
    (summable_term lp h1 b W h).tsum_sub (summable_term lp h1 b U h)
  apply hasDerivAt_iff_tendsto_slope_zero.2
  rw [tsumS] at limit
  apply limit.congr'
  exact Eventually.of_forall fun h => by
    change (∑' j, (f h j-f 0 j)/h) = _
    rw [tsum_div_const,(sm h).tsum_sub (sm 0),val,val,div_eq_inv_mul]
    simp only [zero_add,smul_eq_mul]

end Takagi.Prof