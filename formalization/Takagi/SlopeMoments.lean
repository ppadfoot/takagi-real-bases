import Takagi.SliceGain
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Lemma B.2 of the preprint (moments of the slope law), uniform scalar case.
Small balls for sums of independent copies of a law organized by a ternary tree
whose nodes have comparable diameter and spread at every level. The estimates use
characteristic functions and Gaussian smoothing; conditioning on the tree levels
is expressed through finite averages of convolutions. Only Mathlib is used. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open MeasureTheory ProbabilityTheory Complex Set Filter Metric
open scoped ENNReal NNReal Topology ComplexConjugate

/-! ### Gaussian integrals -/

theorem gaussianPDF_mul_exp {v : ℝ≥0} (hv : (v:ℝ) ≠ 0) (κ u : ℝ) :
    gaussianPDFReal 0 v u * Real.exp (-κ * u ^ 2) =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(κ + 1 / (2 * v)) * u ^ 2) := by
  rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
  congr 2; field_simp; ring

theorem integrable_exp_neg_mul_sq_gaussianReal {v : ℝ≥0} (hv : (v:ℝ) ≠ 0) {κ : ℝ}
    (hκ : 0 < 1 + 2 * κ * v) :
    Integrable (fun u => Real.exp (-κ * u ^ 2)) (gaussianReal 0 v) := by
  have hv' : v ≠ 0 := fun h => hv (by simp [h])
  have vp : 0 < (v:ℝ) := lt_of_le_of_ne v.2 (Ne.symm hv)
  have b0 : 0 < κ + 1 / (2 * v) := by
    have : κ + 1 / (2 * v) = (1 + 2 * κ * v) / (2 * v) := by field_simp; ring
    rw [this]; positivity
  rw [gaussianReal_of_var_ne_zero 0 hv', integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 v) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDF_mul_exp hv]
  exact (integrable_exp_neg_mul_sq b0).const_mul _

theorem integral_exp_neg_mul_sq_gaussianReal {v : ℝ≥0} (hv : (v:ℝ) ≠ 0) {κ : ℝ}
    (hκ : 0 < 1 + 2 * κ * v) :
    ∫ u, Real.exp (-κ * u ^ 2) ∂gaussianReal 0 v = (1 + 2 * κ * v) ^ (-(1/2 : ℝ)) := by
  have hv' : v ≠ 0 := fun h => hv (by simp [h])
  have vp : 0 < (v:ℝ) := lt_of_le_of_ne v.2 (Ne.symm hv)
  rw [integral_gaussianReal_eq_integral_smul hv']
  simp_rw [smul_eq_mul, gaussianPDF_mul_exp hv]
  rw [integral_const_mul, integral_gaussian]
  set b := κ + 1 / (2 * v)
  have hb : 2 * v * b = 1 + 2 * κ * v := by simp only [b]; field_simp; ring
  have b0 : 0 < b := by
    have : b = (1 + 2 * κ * v) / (2 * v) := by rw [← hb]; field_simp
    rw [this]; positivity
  rw [mul_comm, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity),
    show Real.pi / b / (2 * Real.pi * v) = 1 / (1 + 2 * κ * v) by
      rw [← hb]; field_simp; ring,
    Real.sqrt_eq_rpow, one_div, Real.inv_rpow hκ.le, ← Real.rpow_neg hκ.le]

/-- Tail of a centred Gaussian. -/
theorem gaussianReal_tail_le {v : ℝ≥0} (hv : 0 < (v:ℝ)) {c : ℝ} (hc : 0 ≤ c) :
    (gaussianReal 0 v).real {u | c ≤ |u|} ≤ Real.sqrt 2 * Real.exp (-c ^ 2 / (4 * v)) := by
  have meas : MeasurableSet {u : ℝ | c ≤ |u|} := measurableSet_le measurable_const (by fun_prop)
  have hk : 0 < 1 + 2 * (-1 / (4 * (v:ℝ))) * v := by field_simp; norm_num
  have int := integrable_exp_neg_mul_sq_gaussianReal hv.ne' hk
  rw [← integral_indicator_one meas]
  calc ∫ u, {u : ℝ | c ≤ |u|}.indicator 1 u ∂gaussianReal 0 v
      ≤ ∫ u, Real.exp (-c ^ 2 / (4 * v)) * Real.exp (-(-1 / (4 * v)) * u ^ 2) ∂gaussianReal 0 v := by
        apply integral_mono ((integrable_const 1).indicator meas) (int.const_mul _)
        intro u
        by_cases h : c ≤ |u|
        · rw [indicator_of_mem (show u ∈ {u : ℝ | c ≤ |u|} from h)]
          show (1:ℝ) ≤ Real.exp (-c ^ 2 / (4 * v)) * Real.exp (-(-1 / (4 * v)) * u ^ 2)
          rw [← Real.exp_add]
          apply Real.one_le_exp_iff.2
          have h2 : c ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ hc h 2
          rw [show -c ^ 2 / (4 * (v:ℝ)) + -(-1 / (4 * v)) * u ^ 2 = (u ^ 2 - c ^ 2) / (4 * v) by
            field_simp; ring]
          exact div_nonneg (by linarith) (by positivity)
        · rw [indicator_of_not_mem (show u ∉ {u : ℝ | c ≤ |u|} from h)]; positivity
    _ = Real.sqrt 2 * Real.exp (-c ^ 2 / (4 * v)) := by
        rw [integral_const_mul, integral_exp_neg_mul_sq_gaussianReal hv.ne' hk, mul_comm]
        congr 1
        rw [show 1 + 2 * (-1 / (4 * (v:ℝ))) * v = 1 / 2 by field_simp; ring, Real.sqrt_eq_rpow,
          one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        norm_num


/-! ### Convolutions and characteristic functions -/

instance conv_isFiniteMeasure (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (μ.conv ν) := by
  unfold Measure.conv; infer_instance

instance conv_isProbabilityMeasure (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (μ.conv ν) := by
  unfold Measure.conv; exact isProbabilityMeasure_map (by fun_prop)

theorem integral_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℂ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x ∂(μ.conv ν) = ∫ w, f (w.1 + w.2) ∂(μ.prod ν) := by
  unfold Measure.conv
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem charFun_conv (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    charFun (μ.conv ν) t = charFun μ t * charFun ν t := by
  rw [charFun_apply_real, integral_conv (Continuous.measurable (by fun_prop))
    ⟨1, fun x => by rw [show (t:ℂ) * x * I = ((t * x : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]⟩, charFun_apply_real, charFun_apply_real, ← integral_prod_mul]
  congr 1; funext w
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Convolution of a list of measures. -/
def listConv : List (Measure ℝ) → Measure ℝ
  | [] => Measure.dirac 0
  | μ :: l => μ.conv (listConv l)

/-- A list of probability measures. -/
def AllProb (l : List (Measure ℝ)) : Prop := ∀ μ ∈ l, IsProbabilityMeasure μ

theorem listConv_prob : ∀ l : List (Measure ℝ), AllProb l → IsProbabilityMeasure (listConv l)
  | [], _ => by unfold listConv; infer_instance
  | μ :: l, h => by
    haveI := h μ (List.mem_cons_self ..)
    haveI := listConv_prob l (fun ν hν => h ν (List.mem_cons_of_mem _ hν))
    unfold listConv; infer_instance

theorem charFun_listConv : ∀ l : List (Measure ℝ), AllProb l → ∀ t : ℝ,
    charFun (listConv l) t = (l.map fun μ => charFun μ t).prod
  | [], _, t => by simp [listConv, charFun_apply_real]
  | μ :: l, h, t => by
    haveI := h μ (List.mem_cons_self ..)
    have hl : AllProb l := fun ν hν => h ν (List.mem_cons_of_mem _ hν)
    haveI := listConv_prob l hl
    simp only [listConv, List.map_cons, List.prod_cons]
    rw [charFun_conv, charFun_listConv l hl t]

theorem listConv_append : ∀ l₁ l₂ : List (Measure ℝ), AllProb l₁ → AllProb l₂ →
    listConv (l₁ ++ l₂) = (listConv l₁).conv (listConv l₂)
  | [], l₂, _, h₂ => by
    haveI := listConv_prob l₂ h₂
    simp [listConv]
  | μ :: l, l₂, h₁, h₂ => by
    haveI := h₁ μ (List.mem_cons_self ..)
    have hl : AllProb l := fun ν hν => h₁ ν (List.mem_cons_of_mem _ hν)
    haveI := listConv_prob l hl
    haveI := listConv_prob l₂ h₂
    simp only [List.cons_append, listConv]
    rw [listConv_append l l₂ hl h₂, Measure.conv_assoc]

/-! ### Characteristic functions of spread laws -/

theorem norm_sq_charFun_eq_integral_cos (ν : Measure ℝ) [IsFiniteMeasure ν] (u : ℝ) :
    ‖charFun ν u‖ ^ 2 = ∫ w, Real.cos (u * (w.1 - w.2)) ∂(ν.prod ν) := by
  have int : Integrable (fun w : ℝ × ℝ => cexp ((u * (w.1 - w.2) : ℝ) * I)) (ν.prod ν) :=
    integrable_of_norm_le (Continuous.aestronglyMeasurable (by fun_prop)) 1
      fun w => by rw [norm_exp_ofReal_mul_I]
  have e : ((‖charFun ν u‖ ^ 2 : ℝ) : ℂ) = ∫ w, cexp ((u * (w.1 - w.2) : ℝ) * I) ∂(ν.prod ν) := by
    rw [ofReal_pow, ← Complex.mul_conj', charFun_apply_real, ← integral_conj, ← integral_prod_mul]
    congr 1; funext w
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring
  have := congrArg Complex.re e
  rw [ofReal_re] at this
  have hre := integral_re int
  simp only [RCLike.re_to_complex] at hre
  rw [this, ← hre]
  simp only [exp_ofReal_mul_I_re]

/-- Spread at scale `a` with mass fraction `p0` around every point. -/
def Spread (ν : Measure ℝ) (a p0 : ℝ) : Prop := ∀ z : ℝ, p0 ≤ ν.real {x | a ≤ |x - z|}

/-- A quadratic decrease of the characteristic function at low frequencies
for a law of bounded support and spread. -/
theorem norm_sq_charFun_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {m D a p0 : ℝ} (hD : 0 < D)
    (supp : ∀ᵐ x ∂ν, |x - m| ≤ D) (ha : 0 ≤ a) (esc : Spread ν a p0) {u : ℝ}
    (hu : |u| ≤ 1 / (2 * D)) :
    ‖charFun ν u‖ ^ 2 ≤ 1 - p0 * a ^ 2 * u ^ 2 / 3 := by
  rw [norm_sq_charFun_eq_integral_cos]
  have suppP : ∀ᵐ w ∂(ν.prod ν), |w.1 - w.2| ≤ 2 * D := by
    have h1 : ∀ᵐ w ∂(ν.prod ν), |w.1 - m| ≤ D := Measure.quasiMeasurePreserving_fst.ae supp
    have h2 : ∀ᵐ w ∂(ν.prod ν), |w.2 - m| ≤ D := Measure.quasiMeasurePreserving_snd.ae supp
    filter_upwards [h1, h2] with w a b
    calc |w.1 - w.2| = |(w.1 - m) - (w.2 - m)| := by ring_nf
      _ ≤ |w.1 - m| + |w.2 - m| := abs_sub _ _
      _ ≤ 2 * D := by linarith
  have intsq : Integrable (fun w : ℝ × ℝ => (w.1 - w.2) ^ 2) (ν.prod ν) :=
    (integrable_const (4 * D ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (suppP.mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (w.1 - w.2)])
  have pt : ∀ᵐ w ∂(ν.prod ν), Real.cos (u * (w.1 - w.2)) ≤ 1 - u ^ 2 * (w.1 - w.2) ^ 2 / 3 := by
    filter_upwards [suppP] with w hw
    have hy : |u * (w.1 - w.2)| ≤ 1 := by
      rw [abs_mul]
      calc |u| * |w.1 - w.2| ≤ 1 / (2 * D) * (2 * D) := mul_le_mul hu hw (abs_nonneg _) (by positivity)
        _ = 1 := by field_simp
    have cb := Real.cos_bound hy
    have y4 : |u * (w.1 - w.2)| ^ 4 ≤ (u * (w.1 - w.2)) ^ 2 := by
      have h0 := abs_nonneg (u * (w.1 - w.2))
      have h2 : |u * (w.1 - w.2)| ^ 2 ≤ 1 := pow_le_one₀ h0 hy
      rw [← sq_abs (u * (w.1 - w.2))]
      nlinarith [sq_nonneg (|u * (w.1 - w.2)| ^ 2)]
    have := (abs_le.1 cb).2
    nlinarith [sq_nonneg (u * (w.1 - w.2))]
  have spread : p0 * a ^ 2 ≤ ∫ w, (w.1 - w.2) ^ 2 ∂(ν.prod ν) := by
    rw [integral_prod _ intsq]
    have inner : ∀ x : ℝ, p0 * a ^ 2 ≤ ∫ y, (x - y) ^ 2 ∂ν := by
      intro x
      have mS : MeasurableSet {y : ℝ | a ≤ |y - x|} := measurableSet_le measurable_const (by fun_prop)
      have iy : Integrable (fun y : ℝ => (x - y) ^ 2) ν :=
        (integrable_const ((|x - m| + D) ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (supp.mono fun y hy => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have : |x - y| ≤ |x - m| + D := by
              calc |x - y| = |(x - m) - (y - m)| := by ring_nf
                _ ≤ |x - m| + |y - m| := abs_sub _ _
                _ ≤ |x - m| + D := by linarith
            exact pow_le_pow_left₀ (abs_nonneg _) this 2)
      calc p0 * a ^ 2 ≤ a ^ 2 * ν.real {y | a ≤ |y - x|} := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (esc x) (sq_nonneg a)
        _ = ∫ y, {y : ℝ | a ≤ |y - x|}.indicator (fun _ => a ^ 2) y ∂ν := by
            rw [integral_indicator_const _ mS, smul_eq_mul, mul_comm]
        _ ≤ ∫ y, (x - y) ^ 2 ∂ν := by
            apply integral_mono ((integrable_const _).indicator mS) iy
            intro y
            by_cases h : a ≤ |y - x|
            · rw [indicator_of_mem (show y ∈ {y : ℝ | a ≤ |y - x|} from h)]
              show a ^ 2 ≤ (x - y) ^ 2
              rw [← sq_abs (x - y), abs_sub_comm]
              exact pow_le_pow_left₀ ha h 2
            · rw [indicator_of_not_mem (show y ∉ {y : ℝ | a ≤ |y - x|} from h)]; positivity
    calc p0 * a ^ 2 = ∫ _x, p0 * a ^ 2 ∂ν := by simp
      _ ≤ _ := integral_mono (integrable_const _) intsq.integral_prod_left inner
  calc ∫ w, Real.cos (u * (w.1 - w.2)) ∂(ν.prod ν)
      ≤ ∫ w, (1 - u ^ 2 * (w.1 - w.2) ^ 2 / 3) ∂(ν.prod ν) :=
        integral_mono_ae (integrable_of_norm_le (Continuous.aestronglyMeasurable (by fun_prop)) 1
          fun w => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
          ((integrable_const 1).sub ((intsq.const_mul (u ^ 2)).div_const 3)) pt
    _ = 1 - u ^ 2 * (∫ w, (w.1 - w.2) ^ 2 ∂(ν.prod ν)) / 3 := by
        rw [integral_sub (integrable_const 1) ((intsq.const_mul (u ^ 2)).div_const 3), integral_div,
          integral_const_mul]
        simp
    _ ≤ _ := by nlinarith [sq_nonneg u]


/-- A probability of bounded support and fixed spread. -/
structure Node (ν : Measure ℝ) (D a p0 : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  center : ∃ m, ∀ᵐ x ∂ν, |x - m| ≤ D
  spread : Spread ν a p0

theorem norm_charFun_listConv_le {D a p0 : ℝ} (hD : 0 < D) (ha : 0 ≤ a) :
    ∀ l : List (Measure ℝ), (∀ ν ∈ l, Node ν D a p0) → ∀ u : ℝ, |u| ≤ 1 / (2 * D) →
      ‖charFun (listConv l) u‖ ≤ Real.exp (-(l.length * (p0 * a ^ 2 / 6)) * u ^ 2)
  | [], _, u, _ => by simp [listConv, charFun_apply_real]
  | ν :: l, h, u, hu => by
    have hν := h ν (List.mem_cons_self ..)
    haveI := hν.prob
    have hl : ∀ μ ∈ l, Node μ D a p0 := fun μ hμ => h μ (List.mem_cons_of_mem _ hμ)
    haveI := listConv_prob l (fun μ hμ => (hl μ hμ).prob)
    simp only [listConv, List.length_cons]
    rw [charFun_conv, norm_mul]
    obtain ⟨m, hm⟩ := hν.center
    have q := norm_sq_charFun_le ν hD hm ha hν.spread hu
    have one : ‖charFun ν u‖ ≤ Real.exp (-(p0 * a ^ 2 / 6) * u ^ 2) := by
      have e : Real.exp (-(p0 * a ^ 2 / 6) * u ^ 2) ^ 2 = Real.exp (-(p0 * a ^ 2 * u ^ 2 / 3)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have := Real.add_one_le_exp (-(p0 * a ^ 2 * u ^ 2 / 3))
      apply pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (two_ne_zero) |>.1
      rw [e]; linarith
    calc ‖charFun ν u‖ * ‖charFun (listConv l) u‖
        ≤ Real.exp (-(p0 * a ^ 2 / 6) * u ^ 2) * Real.exp (-(l.length * (p0 * a ^ 2 / 6)) * u ^ 2) :=
          mul_le_mul one (norm_charFun_listConv_le hD ha l hl u hu) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Gaussian smoothing bounds the mass of a ball by an average of the
characteristic function. -/
theorem measure_ball_le_charFun (ν : Measure ℝ) [IsFiniteMeasure ν] (z : ℝ) {b : ℝ} (hb : 0 < b) :
    ν.real (ball z b) ≤
      Real.exp (1/2) * ∫ u, ‖charFun ν u‖ ∂gaussianReal 0 ⟨b⁻¹ ^ 2, by positivity⟩ := by
  set N := gaussianReal 0 ⟨b⁻¹ ^ 2, by positivity⟩
  let F (x u : ℝ) : ℂ := cexp ((u * (x - z) : ℝ) * I)
  have mF : Measurable (Function.uncurry F) := Continuous.measurable (by fun_prop)
  have iF : Integrable (Function.uncurry F) (ν.prod N) :=
    integrable_of_norm_le mF.aestronglyMeasurable 1 fun x => by
      simp only [Function.uncurry, F, norm_exp_ofReal_mul_I]; rfl
  have kernel : ∀ x : ℝ, ∫ u, F x u ∂N = ((Real.exp (-(b⁻¹ ^ 2 * (x - z) ^ 2) / 2) : ℝ) : ℂ) := by
    intro x
    have h := charFun_gaussianReal (μ := 0) (v := ⟨b⁻¹ ^ 2, by positivity⟩) (x - z)
    rw [charFun_apply_real] at h
    simp only [F]
    rw [show (fun u : ℝ => cexp ((u * (x - z) : ℝ) * I)) =
      fun u : ℝ => cexp (((x - z : ℝ) : ℂ) * u * I) by funext u; push_cast; ring_nf, h]
    rw [ofReal_exp]; congr 1; push_cast; ring
  have smooth : ν.real (ball z b) ≤
      Real.exp (1/2) * ∫ x, Real.exp (-(b⁻¹ ^ 2 * (x - z) ^ 2) / 2) ∂ν := by
    rw [← integral_const_mul, ← integral_indicator_one measurableSet_ball]
    apply integral_mono ((integrable_const 1).indicator measurableSet_ball)
      (integrable_of_norm_le (Continuous.aestronglyMeasurable (by fun_prop)) (Real.exp (1/2)) fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by norm_num))))
    intro x
    by_cases h : x ∈ ball z b
    · rw [indicator_of_mem h]
      show (1:ℝ) ≤ Real.exp (1/2) * Real.exp (-(b⁻¹ ^ 2 * (x - z) ^ 2) / 2)
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.2
      rw [mem_ball, Real.dist_eq] at h
      have h2 : (x - z) ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
      have : b⁻¹ ^ 2 * (x - z) ^ 2 ≤ 1 := by rw [inv_pow, inv_mul_le_iff₀ (by positivity)]; linarith
      linarith
    · rw [indicator_of_not_mem h]; positivity
  refine smooth.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have e1 : ∫ x, Real.exp (-(b⁻¹ ^ 2 * (x - z) ^ 2) / 2) ∂ν = (∫ x, ∫ u, F x u ∂N ∂ν).re := by
    simp_rw [kernel]
    rw [integral_complex_ofReal, ofReal_re]
  have sw : ∫ x, ∫ u, F x u ∂N ∂ν = ∫ u, ∫ x, F x u ∂ν ∂N := integral_integral_swap iF
  rw [e1, sw]
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
  congr 1; funext u
  have : ∫ x, F x u ∂ν = cexp (-(u * z : ℝ) * I) * charFun ν u := by
    rw [charFun_apply_real, ← integral_const_mul]
    congr 1; funext x
    show cexp ((u * (x - z) : ℝ) * I) = cexp (-(u * z : ℝ) * I) * cexp (u * x * I)
    rw [← Complex.exp_add]
    apply congrArg cexp
    push_cast; ring
  rw [this, norm_mul, show (-(u * z : ℝ) : ℂ) * I = ((-(u * z) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]

/-- Small balls for a convolution of spread laws. -/
theorem listConv_ball_le {D a p0 : ℝ} (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0)
    (l : List (Measure ℝ)) (hl : ∀ ν ∈ l, Node ν D a p0) (hlen : 0 < l.length) (z : ℝ) {b : ℝ}
    (hb : 0 < b) :
    haveI := listConv_prob l (fun ν hν => (hl ν hν).prob)
    (listConv l).real (ball z b) ≤
      Real.exp (1/2) * (b * Real.sqrt (3 / (l.length * p0 * a ^ 2)) +
        Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * D ^ 2))) := by
  haveI := listConv_prob l (fun ν hν => (hl ν hν).prob)
  set N := gaussianReal 0 ⟨b⁻¹ ^ 2, by positivity⟩
  set κ := l.length * (p0 * a ^ 2 / 6)
  have κp : 0 < κ := by positivity
  have vpos : (0:ℝ) < (⟨b⁻¹ ^ 2, by positivity⟩ : ℝ≥0) := by simp; positivity
  have hk : 0 < 1 + 2 * κ * (⟨b⁻¹ ^ 2, by positivity⟩ : ℝ≥0) := by positivity
  have mS : MeasurableSet {u : ℝ | 1 / (2 * D) ≤ |u|} := measurableSet_le measurable_const (by fun_prop)
  refine (measure_ball_le_charFun _ z hb).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have pt : ∀ u, ‖charFun (listConv l) u‖ ≤ Real.exp (-κ * u ^ 2) + {u : ℝ | 1 / (2 * D) ≤ |u|}.indicator 1 u := by
    intro u
    by_cases h : 1 / (2 * D) ≤ |u|
    · rw [indicator_of_mem (show u ∈ {u : ℝ | 1 / (2 * D) ≤ |u|} from h), Pi.one_apply]
      exact (norm_charFun_le_one u).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [indicator_of_not_mem (show u ∉ {u : ℝ | 1 / (2 * D) ≤ |u|} from h), add_zero]
      exact norm_charFun_listConv_le hD ha.le l hl u (le_of_not_le h)
  have i1 := integrable_exp_neg_mul_sq_gaussianReal vpos.ne' hk
  have i2 : Integrable ({u : ℝ | 1 / (2 * D) ≤ |u|}.indicator (1 : ℝ → ℝ)) N :=
    (integrable_const 1).indicator mS
  calc ∫ u, ‖charFun (listConv l) u‖ ∂N
      ≤ ∫ u, (Real.exp (-κ * u ^ 2) + {u : ℝ | 1 / (2 * D) ≤ |u|}.indicator 1 u) ∂N :=
        integral_mono (integrable_of_norm_le (measurable_charFun.norm.aestronglyMeasurable) 1
          fun u => by rw [norm_norm]; exact norm_charFun_le_one u) (i1.add i2) pt
    _ = (1 + 2 * κ * (⟨b⁻¹ ^ 2, by positivity⟩ : ℝ≥0)) ^ (-(1/2 : ℝ)) + N.real {u | 1 / (2 * D) ≤ |u|} := by
        rw [integral_add i1 i2, integral_exp_neg_mul_sq_gaussianReal vpos.ne' hk,
          integral_indicator_one mS]; rfl
    _ ≤ _ := by
        apply add_le_add
        · set v : ℝ := ((⟨b⁻¹ ^ 2, by positivity⟩ : ℝ≥0) : ℝ)
          have hv : v = b⁻¹ ^ 2 := rfl
          have y0 : 0 < 2 * κ * v := by positivity
          refine (Real.rpow_le_rpow_of_nonpos y0 (by linarith) (by norm_num)).trans (le_of_eq ?_)
          have e : (2 * κ * v)⁻¹ = b ^ 2 * (3 / (l.length * p0 * a ^ 2)) := by
            simp only [κ, hv]; field_simp; ring
          rw [Real.rpow_neg y0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, e,
            Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
        · refine (gaussianReal_tail_le vpos (by positivity)).trans (le_of_eq ?_)
          congr 2; simp only [NNReal.coe_mk]; field_simp; ring

end Takagi
