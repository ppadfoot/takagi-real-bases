import Takagi.ProfileJumps
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Mean values of absolutely convergent trigonometric series

`(1/T)∫₀ᵀ e(ωt) dt` tends to one at `ω = 0` and to zero otherwise. Hence the
mean of `(∑ wᵢ e(ωᵢt)) e(-Dt)` tends to the sum of the coefficients at
frequency `D`. A polygonal profile has the absolutely convergent expansion
`ψ(x) = m + ∑ Aₖ e(kx)` with `Aₖ = -(∑ cᵢ e(-k aᵢ))/(4π²k²)`. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Complex intervalIntegral
open scoped ENNReal NNReal Topology Real

/-- `e(t) = exp(2πit)`. -/
def cexp2 (t : ℝ) : ℂ := Complex.exp (2 * π * I * t)

theorem norm_cexp2 (t : ℝ) : ‖cexp2 t‖ = 1 := by
  unfold cexp2
  rw [show (2 * π * I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem cexp2_add (s t : ℝ) : cexp2 (s + t) = cexp2 s * cexp2 t := by
  unfold cexp2; rw [← Complex.exp_add]; push_cast; ring_nf

theorem cexp2_zero : cexp2 0 = 1 := by simp [cexp2]

theorem cexp2_half : cexp2 (1/2) = -1 := by
  unfold cexp2
  rw [show (2 * π * I * ((1/2 : ℝ) : ℂ) : ℂ) = π * I by push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem continuous_cexp2 : Continuous cexp2 := by
  unfold cexp2; fun_prop

theorem fourier_eq_cexp2 (k : ℤ) (x : ℝ) : fourier k (x : UnitAddCircle) = cexp2 (k * x) := by
  rw [fourier_coe_apply]; unfold cexp2; push_cast; ring_nf

theorem norm_exp_mul_I_sub_one (y : ℝ) : ‖Complex.exp (y * I) - 1‖ ≤ |y| := by
  have h : ‖Complex.exp (y * I) - 1‖^2 = 2 - 2 * Real.cos y := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq y]
  have c := Real.one_sub_sq_div_two_le_cos (x := y)
  have : ‖Complex.exp (y * I) - 1‖^2 ≤ |y|^2 := by rw [h, sq_abs]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 this

theorem norm_cexp2_sub_one_le (t : ℝ) : ‖cexp2 t - 1‖ ≤ 2 * π * |t| := by
  unfold cexp2
  rw [show (2 * π * I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
  refine (norm_exp_mul_I_sub_one _).trans_eq ?_
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]

theorem norm_cexp2_sub_one_le_two (t : ℝ) : ‖cexp2 t - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_cexp2, norm_one]; norm_num)

/-- The mean of one exponential on `[0, T]`. -/
def expMean (ω T : ℝ) : ℂ := (1 / T : ℂ) * ∫ t in (0:ℝ)..T, cexp2 (ω * t)

theorem norm_expMean_le (ω : ℝ) {T : ℝ} (hT : 0 < T) : ‖expMean ω T‖ ≤ 1 := by
  unfold expMean
  rw [norm_mul]
  have h : ‖∫ t in (0:ℝ)..T, cexp2 (ω * t)‖ ≤ 1 * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => (norm_cexp2 _).le)
  rw [sub_zero, abs_of_pos hT, one_mul] at h
  rw [show ‖(1 / T : ℂ)‖ = 1 / T by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT.le]]
  calc 1 / T * ‖∫ t in (0:ℝ)..T, cexp2 (ω * t)‖ ≤ 1 / T * T :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by field_simp

theorem expMean_tendsto (ω : ℝ) :
    Tendsto (expMean ω) atTop (𝓝 (if ω = 0 then 1 else 0)) := by
  split_ifs with h
  · subst h
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [expMean, zero_mul, cexp2_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
    have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
  · have c0 : (2 * π * I * ω : ℂ) ≠ 0 := by
      have : (ω : ℂ) ≠ 0 := by exact_mod_cast h
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [*, I_ne_zero]
    have val (T : ℝ) : ∫ t in (0:ℝ)..T, cexp2 (ω * t) = (cexp2 (ω * T) - 1) / (2 * π * I * ω) := by
      have e : (fun t : ℝ => cexp2 (ω * t)) = fun t : ℝ => Complex.exp ((2 * π * I * ω) * t) := by
        funext t; unfold cexp2; push_cast; ring_nf
      rw [e, integral_exp_mul_complex c0]
      unfold cexp2; push_cast; ring_nf; simp
    have bound : ∀ T, ‖(cexp2 (ω * T) - 1) / (2 * π * I * ω)‖ ≤ 2 / ‖(2 * π * I * ω : ℂ)‖ := by
      intro T; rw [norm_div]
      exact div_le_div_of_nonneg_right (norm_cexp2_sub_one_le_two _) (norm_nonneg _)
    have lim : Tendsto (fun T : ℝ => (1 / T : ℂ)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ))
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
      refine (h2.congr fun T => ?_).trans (by simp)
      simp
    have : Tendsto (fun T : ℝ => (1 / T : ℂ) * ((cexp2 (ω * T) - 1) / (2 * π * I * ω))) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (lim.norm.mul_const (2 / ‖(2 * π * I * ω : ℂ)‖) |>.trans (by simp))
      · filter_upwards with T
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (bound T) (norm_nonneg _)
    refine this.congr' (Eventually.of_forall fun T => ?_)
    simp only [expMean, val]

/-- **Bohr mean of an absolutely convergent trigonometric series.** -/
theorem bohr_mean_series {ι : Type*} [Countable ι] (w : ι → ℂ) (ω : ι → ℝ)
    (hw : Summable (fun i => ‖w i‖)) (D : ℝ) :
    Tendsto (fun T : ℝ => (1 / T : ℂ) * ∫ t in (0:ℝ)..T, (∑' i, w i * cexp2 (ω i * t)) * cexp2 (-(D * t)))
      atTop (𝓝 (∑' i, if ω i = D then w i else 0)) := by
  have target : (fun i => if ω i = D then w i else 0) = fun i => w i * (if ω i - D = 0 then 1 else 0) := by
    funext i; by_cases h : ω i = D <;> simp [h, sub_eq_zero]
  rw [target]
  have lim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun T i => w i * expMean (ω i - D) T)
    (g := fun i => w i * (if ω i - D = 0 then 1 else 0)) hw
    (fun i => (expMean_tendsto (ω i - D)).const_mul (w i))
    (by filter_upwards [eventually_gt_atTop 0] with T hT i
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_expMean_le _ hT))
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have each (i : ι) (t : ℝ) : w i * cexp2 (ω i * t) * cexp2 (-(D * t)) = w i * cexp2 ((ω i - D) * t) := by
    rw [mul_assoc, ← cexp2_add]; congr 2; ring
  have inner (t : ℝ) : (∑' i, w i * cexp2 (ω i * t)) * cexp2 (-(D * t)) = ∑' i, w i * cexp2 ((ω i - D) * t) := by
    rw [← tsum_mul_right]; exact tsum_congr fun i => each i t
  simp_rw [inner]
  -- interchange the integral and the sum
  have swap : ∫ t in (0:ℝ)..T, ∑' i, w i * cexp2 ((ω i - D) * t) =
      ∑' i, ∫ t in (0:ℝ)..T, w i * cexp2 ((ω i - D) * t) := by
    rw [intervalIntegral.integral_of_le hT.le]
    rw [integral_tsum]
    · congr 1; funext i; rw [intervalIntegral.integral_of_le hT.le]
    · intro i
      exact ((continuous_const.mul (continuous_cexp2.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · have e (i : ι) : ∫⁻ t in Ioc 0 T, ‖w i * cexp2 ((ω i - D) * t)‖ₑ = ‖w i‖ₑ * ENNReal.ofReal T := by
        simp_rw [enorm_mul, show ∀ t, ‖cexp2 ((ω i - D) * t)‖ₑ = 1 from fun t => by
          rw [← ofReal_norm_eq_enorm, norm_cexp2, ENNReal.ofReal_one], mul_one]
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero]
      simp_rw [e]
      rw [ENNReal.tsum_mul_right]
      apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
      have : ∑' i, ‖w i‖ₑ = ENNReal.ofReal (∑' i, ‖w i‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) hw]
        congr 1; funext i; rw [ofReal_norm_eq_enorm]
      rw [this]; exact ENNReal.ofReal_ne_top
  rw [swap, ← tsum_mul_left]
  apply tsum_congr; intro i
  simp only [expMean, intervalIntegral.integral_const_mul]
  ring

end Takagi
