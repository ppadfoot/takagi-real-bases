import Takagi.ResampledHeight
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery

/-! The contracting conjugate coordinate for the tent.  Geometric
clearance gives simultaneous control of every bounded perturbation,
even though the future circle coordinates can be dependent. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- The extra coordinate D in equation (P), with the product λc as parameter. -/
def conjugateCoordinate (a b : ℝ) (U : ℕ → ℝ) (x : ℝ) :=
  ∑' j : ℕ, a^j * tentSlope (U j + b^j*x)

private theorem abs_tentSlope (x : ℝ) : |tentSlope x| = 1 := by
  change ‖(-1:ℝ)^⌊2*x⌋‖ = 1
  simp [norm_zpow]

theorem coordinate_summable {a : ℝ} (ha : |a| < 1) (U : ℕ → ℝ) :
    Summable (fun j : ℕ => a^j * tentSlope (U j)) := by
  apply (summable_geometric_of_lt_one (abs_nonneg a) ha).of_norm_bounded
  intro j
  simp [Real.norm_eq_abs,abs_mul,abs_pow,abs_tentSlope]

/-- The branch recurrence, before changing representatives on the circle. -/
theorem conjugateCoordinate_branch {a b : ℝ} (ha : |a| < 1) (U : ℕ → ℝ) (x : ℝ) :
    conjugateCoordinate a b U x = tentSlope (U 0+x) +
      a * conjugateCoordinate a b (fun j => U (j+1)) (b*x) := by
  unfold conjugateCoordinate
  rw [← (coordinate_summable ha (fun j => U j + b^j*x)).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,pow_zero,one_mul,←tsum_mul_left]
  congr 1
  apply tsum_congr; intro n
  rw [pow_succ b,pow_succ a]
  ring_nf

/-- For almost every physical center, only finitely many future levels can
cross a tent knot under any conjugate displacement in the unit ball. -/
theorem conjugate_future_crossings_finite {b c : ℝ} (hb : b ≠ 0) (hc : |c| < 1)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, |w|≤1 →
      ⌊2*(phaseLift (V (n:ℤ))+c^n*w)⌋ = ⌊2*phaseLift (V (n:ℤ))⌋ := by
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

/-- The extra horizontal coordinate is flat at almost every physical center
whenever its contraction is strictly faster than the input contraction.
The statement is about the actual infinite series, on both sides of zero. -/
theorem conjugateCoordinate_deriv_zero {b a : ℝ} (hb : 1 < b) (fast : b*|a| < 1)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace),
      HasDerivAt (conjugateCoordinate a b (fun n => phaseLift (V (n:ℤ)))) 0 0 := by
  have b0 := zero_lt_one.trans hb
  have ha : |a| < 1 := lt_of_le_of_lt (by nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (abs_nonneg a)]) fast
  obtain ⟨q,hq,h1⟩ := exists_between fast
  have qp := (mul_nonneg b0.le (abs_nonneg a)).trans_lt hq
  let k := b / q
  have kp : 0 < k := div_pos b0 qp
  have ak : |a| * k < 1 := by
    change |a| * (b/q) < 1
    rw [←mul_div_assoc,div_lt_one qp,mul_comm]; exact hq
  have clear := stationary_scaled_avoids_knots b0.ne' qp.le h1 μ inv (fun n => (n:ℤ))
    (fun n => q^n) (fun n => (abs_of_pos (pow_pos qp n)).le)
  filter_upwards [clear] with V hv
  obtain ⟨d,hd,H⟩ := hv
  let U (n : ℕ) := phaseLift (V (n:ℤ))
  let f (h : ℝ) (n : ℕ) := a^n * tentSlope (U n+b^n*h)
  let diff (h : ℝ) (n : ℕ) := (f h n-f 0 n)/h
  have stable (n : ℕ) (h : ℝ) (small : k^n*|h| < d) : f h n = f 0 n := by
    have e : q^n*(k^n*h)=b^n*h := by dsimp [k]; rw [←mul_assoc,←mul_pow,mul_div_cancel₀ _ qp.ne']
    have same := H (k^n*h) (by rwa [abs_mul,abs_of_pos (pow_pos kp _)]) n
    simp only [e] at same
    simp only [f,U,tentSlope,mul_zero,add_zero,same]
  have each (n : ℕ) : Tendsto (fun h => diff h n) (𝓝[≠] 0) (𝓝 0) := by
    have neighborhood : ∀ᶠ h : ℝ in 𝓝 0, k^n*|h| < d :=
      (isOpen_lt (continuous_const.mul continuous_abs) continuous_const).mem_nhds (by simpa using hd)
    apply tendsto_const_nhds.congr'
    filter_upwards [neighborhood.filter_mono nhdsWithin_le_nhds] with h hh
    simp [diff,stable n h hh]
  have bound (h : ℝ) (n : ℕ) : ‖diff h n‖ ≤ (2/d)*(|a| * k)^n := by
    by_cases small : k^n*|h| < d
    · simp only [diff,stable n h small,sub_self,zero_div,norm_zero]
      positivity
    have large := le_of_not_gt small
    have hp : 0 < |h| := by
      by_contra! hz
      have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg kp.le n) hz
      linarith
    have absf (x : ℝ) : |f x n| = |a|^n := by simp [f,abs_mul,abs_pow,abs_tentSlope]
    change |(f h n-f 0 n)/h| ≤ _
    rw [abs_div,div_le_iff₀ hp,mul_pow]
    calc
      _ ≤ |f h n| + |f 0 n| := abs_sub _ _
      _ = ((2/d)*|a|^n)*d := by rw [absf,absf]; field_simp; ring
      _ ≤ ((2/d)*|a|^n)*(k^n*|h|) := by gcongr
      _ = _ := by ring
  have limit := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (mul_nonneg (abs_nonneg a) kp.le) ak).mul_left (2/d))
    each (Eventually.of_forall bound)
  have summ (h : ℝ) : Summable (f h) := coordinate_summable ha _
  apply hasDerivAt_iff_tendsto_slope_zero.2
  have eq (h : ℝ) : (∑' n, diff h n) = h⁻¹ *
      (conjugateCoordinate a b U (0+h) - conjugateCoordinate a b U 0) := by
    change (∑' n, (f h n-f 0 n)/h) = _
    rw [tsum_div_const,(summ h).tsum_sub (summ 0),div_eq_inv_mul,zero_add]
    rfl
  apply Tendsto.congr (fun h => eq h)
  simpa only [tsum_zero] using limit

end Takagi
