import Takagi.SliceGain
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Lemma D.2 of the preprint (moments of the slope law), uniform scalar case.
Small balls for sums of independent copies of a law organized by a tree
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


/-! ### Means and variances of convolutions -/

/-- Mean of a law on the line. -/
def lawMean (ν : Measure ℝ) : ℝ := ∫ x, x ∂ν

/-- Second moment about the mean. -/
def lawVar (ν : Measure ℝ) : ℝ := ∫ x, (x - lawMean ν) ^ 2 ∂ν

theorem integrable_of_bdd {ν : Measure ℝ} [IsFiniteMeasure ν] {C : ℝ} (h : ∀ᵐ x ∂ν, |x| ≤ C)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const M).mono' hf.aestronglyMeasurable (h.mono fun x hx => hM x (abs_le.1 hx))

theorem integrable_prod_of_bdd {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C₁ C₂ : ℝ}
    (h₁ : ∀ᵐ x ∂μ, |x| ≤ C₁) (h₂ : ∀ᵐ x ∂ν, |x| ≤ C₂) {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Integrable F (μ.prod ν) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -C₁) (b := C₁)).prod
    (isCompact_Icc (a := -C₂) (b := C₂))).exists_bound_of_continuousOn hF.continuousOn
  refine (integrable_const M).mono' hF.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁, Measure.quasiMeasurePreserving_snd.ae h₂]
    with w a b
  exact hM w ⟨abs_le.1 a, abs_le.1 b⟩

theorem conv_bdd {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C₁ C₂ : ℝ}
    (h₁ : ∀ᵐ x ∂μ, |x| ≤ C₁) (h₂ : ∀ᵐ x ∂ν, |x| ≤ C₂) : ∀ᵐ x ∂(μ.conv ν), |x| ≤ C₁ + C₂ := by
  unfold Measure.conv
  rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁, Measure.quasiMeasurePreserving_snd.ae h₂]
    with w a b
  exact (abs_add _ _).trans (add_le_add a b)

theorem integral_conv_real {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ x, f x ∂(μ.conv ν) = ∫ w, f (w.1 + w.2) ∂(μ.prod ν) := by
  unfold Measure.conv
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem lawMean_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C₁ C₂ : ℝ}
    (h₁ : ∀ᵐ x ∂μ, |x| ≤ C₁) (h₂ : ∀ᵐ x ∂ν, |x| ≤ C₂) :
    lawMean (μ.conv ν) = lawMean μ + lawMean ν := by
  unfold lawMean
  rw [integral_conv_real (f := fun x => x) measurable_id]
  have j1 := integrable_prod_of_bdd h₁ h₂ (F := fun w => w.1) continuous_fst
  have j2 := integrable_prod_of_bdd h₁ h₂ (F := fun w => w.2) continuous_snd
  rw [integral_add j1 j2, integral_prod _ j1, integral_prod _ j2]
  simp

theorem lawVar_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C₁ C₂ : ℝ}
    (h₁ : ∀ᵐ x ∂μ, |x| ≤ C₁) (h₂ : ∀ᵐ x ∂ν, |x| ≤ C₂) :
    lawVar (μ.conv ν) = lawVar μ + lawVar ν := by
  unfold lawVar
  rw [lawMean_conv h₁ h₂, integral_conv_real (f := fun x => (x - (lawMean μ + lawMean ν)) ^ 2)
    (by fun_prop)]
  set a := lawMean μ
  set c := lawMean ν
  have i1 : ∀ f : ℝ → ℝ, Continuous f → Integrable f μ := fun f hf => integrable_of_bdd h₁ hf
  have e : ∀ w : ℝ × ℝ, (w.1 + w.2 - (a + c)) ^ 2 =
      (w.1 - a) ^ 2 + (w.2 - c) ^ 2 + 2 * ((w.1 - a) * (w.2 - c)) := fun w => by ring
  simp_rw [e]
  have j1 := integrable_prod_of_bdd h₁ h₂ (F := fun w => (w.1 - a) ^ 2) (by fun_prop)
  have j2 := integrable_prod_of_bdd h₁ h₂ (F := fun w => (w.2 - c) ^ 2) (by fun_prop)
  have j12 := integrable_prod_of_bdd h₁ h₂ (F := fun w => (w.1 - a) ^ 2 + (w.2 - c) ^ 2) (by fun_prop)
  have j3 := integrable_prod_of_bdd h₁ h₂ (F := fun w => 2 * ((w.1 - a) * (w.2 - c))) (by fun_prop)
  have s1 := integral_add j12 j3
  have s2 := integral_add j1 j2
  simp only at s1 s2
  rw [s1, s2, integral_const_mul, integral_prod _ j1, integral_prod _ j2,
    integral_prod_mul (fun x => x - a) (fun x => x - c)]
  have z : ∫ x, (x - a) ∂μ = 0 := by
    have := integral_sub (i1 (fun x => x) continuous_id) (integrable_const a)
    simp only at this
    rw [this]; simp [a, lawMean]
  simp [z]

theorem lawVar_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {m D : ℝ} (h : ∀ᵐ x ∂ν, |x - m| ≤ D) :
    lawVar ν ≤ D ^ 2 := by
  have hb : ∀ᵐ x ∂ν, |x| ≤ |m| + D := h.mono fun x hx => by
    calc |x| = |(x - m) + m| := by ring_nf
      _ ≤ |x - m| + |m| := abs_add _ _
      _ ≤ |m| + D := by linarith
  have i : ∀ f : ℝ → ℝ, Continuous f → Integrable f ν := fun f hf => integrable_of_bdd hb hf
  unfold lawVar
  set M := lawMean ν
  have hM : ∫ x, x ∂ν = M := rfl
  have e : ∫ x, (x - M) ^ 2 ∂ν = ∫ x, (x - m) ^ 2 ∂ν - (M - m) ^ 2 := by
    have : ∀ x : ℝ, (x - M) ^ 2 = (x - m) ^ 2 - 2 * (M - m) * x + (M ^ 2 - m ^ 2) := fun x => by ring
    simp_rw [this]
    rw [integral_add (f := fun x => (x - m) ^ 2 - 2 * (M - m) * x) (g := fun _ => M ^ 2 - m ^ 2)
        (i _ (by fun_prop)) (integrable_const _),
      integral_sub (f := fun x => (x - m) ^ 2) (g := fun x => 2 * (M - m) * x)
        (i _ (by fun_prop)) (i _ (by fun_prop)),
      integral_const_mul, hM]
    simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul]
    ring
  rw [e]
  have : ∫ x, (x - m) ^ 2 ∂ν ≤ D ^ 2 := by
    calc ∫ x, (x - m) ^ 2 ∂ν ≤ ∫ _x, D ^ 2 ∂ν :=
          integral_mono_ae (i (fun x => (x - m) ^ 2) (by fun_prop)) (integrable_const _) (h.mono fun x hx => by
            show (x - m) ^ 2 ≤ D ^ 2
            rw [← sq_abs (x - m)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
      _ = D ^ 2 := by simp
  nlinarith [sq_nonneg (M - m)]

/-- Chebyshev's inequality about the mean. -/
theorem chebyshev_law {ν : Measure ℝ} [IsProbabilityMeasure ν] {C : ℝ} (hb : ∀ᵐ x ∂ν, |x| ≤ C)
    {y : ℝ} (hy : 0 < y) : ν.real {x | y ≤ |x - lawMean ν|} ≤ lawVar ν / y ^ 2 := by
  have i : ∀ f : ℝ → ℝ, Continuous f → Integrable f ν := fun f hf => integrable_of_bdd hb hf
  have mS : MeasurableSet {x : ℝ | y ≤ |x - lawMean ν|} := measurableSet_le measurable_const (by fun_prop)
  rw [le_div_iff₀ (by positivity)]
  rw [show ν.real {x | y ≤ |x - lawMean ν|} * y ^ 2 =
    ∫ x, {x : ℝ | y ≤ |x - lawMean ν|}.indicator (fun _ => y ^ 2) x ∂ν by
      rw [integral_indicator_const _ mS, smul_eq_mul]]
  unfold lawVar
  apply integral_mono ((integrable_const _).indicator mS) (i _ (by fun_prop))
  intro x
  by_cases h : y ≤ |x - lawMean ν|
  · rw [indicator_of_mem (show x ∈ {x : ℝ | y ≤ |x - lawMean ν|} from h)]
    show y ^ 2 ≤ (x - lawMean ν) ^ 2
    rw [← sq_abs (x - lawMean ν)]; exact pow_le_pow_left₀ hy.le h 2
  · rw [indicator_of_not_mem (show x ∉ {x : ℝ | y ≤ |x - lawMean ν|} from h)]; positivity


theorem listConv_facts {D : ℝ} (hD : 0 ≤ D) : ∀ l : List (Measure ℝ),
    (∀ ν ∈ l, IsProbabilityMeasure ν ∧ ∃ m, ∀ᵐ x ∂ν, |x - m| ≤ D) →
    ∃ hp : IsProbabilityMeasure (listConv l), (∃ C, ∀ᵐ x ∂(listConv l), |x| ≤ C) ∧
      lawVar (listConv l) ≤ l.length * D ^ 2
  | [], _ => by
    refine ⟨by unfold listConv; infer_instance, ⟨0, ?_⟩, ?_⟩
    · simp [listConv]
    · simp [listConv, lawVar, lawMean]
  | ν :: l, h => by
    obtain ⟨hν, m, hm⟩ := h ν (List.mem_cons_self ..)
    haveI := hν
    obtain ⟨hp, ⟨C, hC⟩, hV⟩ := listConv_facts hD l (fun μ hμ => h μ (List.mem_cons_of_mem _ hμ))
    haveI := hp
    have hb : ∀ᵐ x ∂ν, |x| ≤ |m| + D := hm.mono fun x hx => by
      calc |x| = |(x - m) + m| := by ring_nf
        _ ≤ |x - m| + |m| := abs_add _ _
        _ ≤ |m| + D := by linarith
    refine ⟨by simp only [listConv]; infer_instance, ⟨|m| + D + C, ?_⟩, ?_⟩
    · simp only [listConv]; exact conv_bdd hb hC
    · simp only [listConv, List.length_cons]
      rw [lawVar_conv hb hC]
      have := lawVar_le hm
      push_cast; nlinarith

/-- Splitting a hit of a convolution between its two factors. -/
theorem conv_ball_split (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C₁ C₂ : ℝ} (h₁ : ∀ᵐ x ∂μ, |x| ≤ C₁) (h₂ : ∀ᵐ x ∂ν, |x| ≤ C₂) {β b : ℝ} (hβ : 0 ≤ β)
    (hμ : ∀ z, μ.real (ball z b) ≤ β) (hν : ∀ z, ν.real (ball z b) ≤ β) (z : ℝ) :
    (μ.conv ν).real (ball z b) ≤ β ∧
    ∀ x : ℝ, 0 < x → 2 * x + b ≤ |z - (lawMean μ + lawMean ν)| →
      (μ.conv ν).real (ball z b) ≤ β * ((lawVar μ + lawVar ν) / x ^ 2) := by
  have mB : MeasurableSet {w : ℝ × ℝ | w.1 + w.2 ∈ ball z b} := measurableSet_ball.preimage (by fun_prop)
  have hconv : (μ.conv ν) (ball z b) = (μ.prod ν) {w : ℝ × ℝ | w.1 + w.2 ∈ ball z b} := by
    unfold Measure.conv; rw [Measure.map_apply (by fun_prop) measurableSet_ball]; rfl
  have sec : ∀ a : ℝ, Prod.mk a ⁻¹' {w : ℝ × ℝ | w.1 + w.2 ∈ ball z b} = ball (z - a) b := by
    intro a; ext c
    simp only [mem_preimage, mem_setOf_eq, mem_ball, Real.dist_eq]
    rw [show a + c - z = c - (z - a) by ring]
  have hβν : ∀ a, ν (ball (z - a) b) ≤ ENNReal.ofReal β := fun a => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]; exact ENNReal.ofReal_le_ofReal (hν _)
  constructor
  · rw [measureReal_def, hconv, Measure.prod_apply mB]
    apply ENNReal.toReal_le_of_le_ofReal hβ
    calc ∫⁻ a, ν (Prod.mk a ⁻¹' {w : ℝ × ℝ | w.1 + w.2 ∈ ball z b}) ∂μ
        ≤ ∫⁻ _a, ENNReal.ofReal β ∂μ := lintegral_mono fun a => by rw [sec]; exact hβν a
      _ = ENNReal.ofReal β := by simp
  · intro x hx far
    set Mμ := lawMean μ
    set Mν := lawMean ν
    set hit := {w : ℝ × ℝ | w.1 + w.2 ∈ ball z b}
    set F1 := {a : ℝ | x ≤ |a - Mμ|}
    set F2 := {c : ℝ | x ≤ |c - Mν|}
    have mF1 : MeasurableSet F1 := measurableSet_le measurable_const (by fun_prop)
    have mF2 : MeasurableSet F2 := measurableSet_le measurable_const (by fun_prop)
    set A1 := (F1 ×ˢ univ) ∩ hit
    set A2 := (univ ×ˢ F2) ∩ hit
    have cover : hit ⊆ A1 ∪ A2 := by
      intro w hw
      by_contra hn
      simp only [A1, A2, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true, true_and, not_or,
        not_and] at hn
      have n1 : |w.1 - Mμ| < x := lt_of_not_le fun h => hn.1 h hw
      have n2 : |w.2 - Mν| < x := lt_of_not_le fun h => hn.2 h hw
      have hw' : |w.1 + w.2 - z| < b := by simpa [hit, mem_ball, Real.dist_eq] using hw
      have : |z - (Mμ + Mν)| < 2 * x + b := by
        calc |z - (Mμ + Mν)| = |(w.1 - Mμ) + (w.2 - Mν) - (w.1 + w.2 - z)| := by ring_nf
          _ ≤ |(w.1 - Mμ) + (w.2 - Mν)| + |w.1 + w.2 - z| := abs_sub _ _
          _ ≤ |w.1 - Mμ| + |w.2 - Mν| + |w.1 + w.2 - z| := by linarith [abs_add (w.1 - Mμ) (w.2 - Mν)]
          _ < 2 * x + b := by linarith
      linarith
    have mA1 : MeasurableSet A1 := (mF1.prod MeasurableSet.univ).inter mB
    have mA2 : MeasurableSet A2 := (MeasurableSet.univ.prod mF2).inter mB
    have e1 : (μ.prod ν) A1 ≤ ENNReal.ofReal β * μ F1 := by
      rw [Measure.prod_apply mA1, ← lintegral_indicator_const mF1]
      apply lintegral_mono; intro a
      by_cases ha : a ∈ F1
      · rw [indicator_of_mem ha]
        refine (measure_mono fun c hc => ?_).trans (hβν a)
        have := hc.2
        rw [← sec a]; exact this
      · rw [indicator_of_not_mem ha]
        apply le_of_eq; convert measure_empty (μ := ν)
        ext c; simp [A1, ha]
    have hβμ : ∀ c, μ (ball (z - c) b) ≤ ENNReal.ofReal β := fun c => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal (hμ _)
    have e2 : (μ.prod ν) A2 ≤ ENNReal.ofReal β * ν F2 := by
      rw [Measure.prod_apply_symm mA2, ← lintegral_indicator_const mF2]
      apply lintegral_mono; intro c
      by_cases hc : c ∈ F2
      · rw [indicator_of_mem hc]
        refine (measure_mono fun a ha => ?_).trans (hβμ c)
        have := ha.2
        simp only [hit, mem_setOf_eq, mem_ball, Real.dist_eq] at this ⊢
        rwa [show a - (z - c) = a + c - z by ring]
      · rw [indicator_of_not_mem hc]
        apply le_of_eq; convert measure_empty (μ := μ)
        ext a; simp [A2, hc]
    have c1 := chebyshev_law h₁ hx
    have c2 := chebyshev_law h₂ hx
    have r1 : (μ.prod ν).real A1 ≤ β * (lawVar μ / x ^ 2) := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (by finiteness) e1).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ]
      exact mul_le_mul_of_nonneg_left c1 hβ
    have r2 : (μ.prod ν).real A2 ≤ β * (lawVar ν / x ^ 2) := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (by finiteness) e2).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ]
      exact mul_le_mul_of_nonneg_left c2 hβ
    rw [measureReal_def, hconv, ← measureReal_def]
    calc (μ.prod ν).real hit ≤ (μ.prod ν).real (A1 ∪ A2) := measureReal_mono cover (measure_ne_top _ _)
      _ ≤ (μ.prod ν).real A1 + (μ.prod ν).real A2 := measureReal_union_le _ _
      _ ≤ _ := by rw [add_div, mul_add]; linarith


/-! ### Spread trees -/

/-- A tree of laws with `K` branches: each node is the equal-weight average of its
children, has diameter `D r^k` and spread `a r^k` at level `k`. -/
structure SpreadTree (K : ℕ) (D a p0 r : ℝ) where
  K_pos : 0 < K
  node : (k : ℕ) → (Fin k → Fin K) → Measure ℝ
  prob : ∀ k f, IsProbabilityMeasure (node k f)
  center : ∀ k f, ∃ m, ∀ᵐ x ∂node k f, |x - m| ≤ D * r ^ k
  spread : ∀ k f, Spread (node k f) (a * r ^ k) p0
  branch : ∀ k f, node k f = (K:ℝ≥0∞)⁻¹ • ∑ j : Fin K, node (k+1) (Fin.snoc f j)

namespace SpreadTree
variable {K : ℕ} {D a p0 r : ℝ} (T : SpreadTree K D a p0 r)

/-- The law at the root. -/
def root : Measure ℝ := T.node 0 Fin.elim0

instance (k : ℕ) (f : Fin k → Fin K) : IsProbabilityMeasure (T.node k f) := T.prob k f

theorem root_eq_level (k : ℕ) :
    T.root = ((K:ℝ≥0∞) ^ k)⁻¹ • ∑ f : Fin k → Fin K, T.node k f := by
  induction k with
  | zero =>
    simp only [pow_zero, inv_one, one_smul]
    rw [Fintype.sum_unique]; rfl
  | succ k ih =>
    rw [ih]
    have : ∑ f : Fin k → Fin K, T.node k f =
        (K:ℝ≥0∞)⁻¹ • ∑ g : Fin (k+1) → Fin K, T.node (k+1) g := by
      simp_rw [T.branch k]
      rw [← Finset.smul_sum]
      congr 1
      rw [← (Fin.snocEquiv (fun _ : Fin (k+1) => Fin K)).sum_comp, Fintype.sum_prod_type_right]
      rfl
    rw [this, smul_smul, pow_succ, ENNReal.mul_inv (by simp) (by simp)]

/-- Convolution of the laws at a tuple of nodes. -/
def tupleConv {n k : ℕ} (P : Fin n → (Fin k → Fin K)) : Measure ℝ :=
  listConv (List.ofFn fun i => T.node k (P i))

theorem tupleConv_allProb {n k : ℕ} (P : Fin n → (Fin k → Fin K)) :
    AllProb (List.ofFn fun i => T.node k (P i)) := by
  intro μ hμ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hμ
  infer_instance

theorem conv_apply_eq_lintegral (μ ν : Measure ℝ) [SFinite ν] {S : Set ℝ} (hS : MeasurableSet S) :
    (μ.conv ν) S = ∫⁻ x, ν ((x + ·) ⁻¹' S) ∂μ := by
  rw [← lintegral_indicator_one hS, Measure.lintegral_conv (measurable_one.indicator hS)]
  congr 1; funext x
  rw [← lintegral_indicator_one (measurable_const_add x hS)]
  rfl

/-- The `n`-fold convolution of the root is the average of the tuple convolutions
at any level. -/
theorem replicate_eq_tuples (k : ℕ) : ∀ n : ℕ, ∀ S : Set ℝ, MeasurableSet S →
    listConv (List.replicate n T.root) S =
      ((K:ℝ≥0∞) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), T.tupleConv P S
  | 0, S, hS => by
    simp [tupleConv, listConv]
  | n+1, S, hS => by
    have hP : ∀ P : Fin n → (Fin k → Fin K), IsProbabilityMeasure (T.tupleConv P) :=
      fun P => listConv_prob _ (T.tupleConv_allProb P)
    haveI : IsProbabilityMeasure (listConv (List.replicate n T.root)) := by
      apply listConv_prob
      intro μ hμ
      rw [List.eq_of_mem_replicate hμ]
      exact T.prob 0 _
    simp only [List.replicate_succ, listConv]
    rw [conv_apply_eq_lintegral _ _ hS]
    have inner : ∀ x : ℝ, listConv (List.replicate n T.root) ((x + ·) ⁻¹' S) =
        ((K:ℝ≥0∞) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), T.tupleConv P ((x + ·) ⁻¹' S) :=
      fun x => replicate_eq_tuples k n _ (measurable_const_add x hS)
    simp_rw [inner]
    rw [T.root_eq_level k, lintegral_smul_measure, lintegral_finset_sum_measure]
    have meas : ∀ P : Fin n → (Fin k → Fin K), Measurable fun x : ℝ => T.tupleConv P ((x + ·) ⁻¹' S) :=
      fun P => measurable_measure_prodMk_left (s := {w : ℝ × ℝ | w.1 + w.2 ∈ S}) (measurable_add hS)
    have each : ∀ f : Fin k → Fin K, ∫⁻ x, ((K:ℝ≥0∞) ^ (k * n))⁻¹ *
        ∑ P : Fin n → (Fin k → Fin K), T.tupleConv P ((x + ·) ⁻¹' S) ∂T.node k f =
        ((K:ℝ≥0∞) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          T.tupleConv (Fin.cons f P) S := by
      intro f
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun P _ => meas P),
        lintegral_finset_sum _ (fun P _ => meas P)]
      congr 1; apply Finset.sum_congr rfl; intro P _
      haveI : IsProbabilityMeasure (listConv (List.ofFn fun i => T.node k (P i))) := hP P
      simp only [tupleConv, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, listConv]
      rw [conv_apply_eq_lintegral _ _ hS]
    simp_rw [each]
    rw [← Finset.mul_sum, smul_eq_mul, ← mul_assoc, ← ENNReal.mul_inv (by simp) (by simp), ← pow_add,
      show k + k * n = k * (n + 1) by ring]
    congr 1
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin k → Fin K)).sum_comp, Fintype.sum_prod_type]
    rfl


theorem node_spec (k : ℕ) (f : Fin k → Fin K) : Node (T.node k f) (D * r ^ k) (a * r ^ k) p0 :=
  ⟨T.prob k f, T.center k f, T.spread k f⟩

/-- Small balls of a tuple convolution, with decay away from its mean. -/
theorem tuple_ball_bound (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (hr : 0 < r) {h k : ℕ}
    (hh : 0 < h) (P : Fin (h + h) → (Fin k → Fin K)) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    haveI := listConv_prob _ (T.tupleConv_allProb P)
    (T.tupleConv P).real (ball z b) ≤
        Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * r ^ k) ^ 2))) ∧
    ∀ x : ℝ, 0 < x → 2 * x + b ≤ |z - lawMean (T.tupleConv P)| →
      (T.tupleConv P).real (ball z b) ≤
        Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * r ^ k) ^ 2))) *
        (((h + h : ℕ) : ℝ) * (D * r ^ k) ^ 2 / x ^ 2) := by
  set β := Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * r ^ k) ^ 2)))
  set l1 := List.ofFn fun i : Fin h => T.node k (P (Fin.castAdd h i))
  set l2 := List.ofFn fun j : Fin h => T.node k (P (Fin.natAdd h j))
  have hsplit : (List.ofFn fun i => T.node k (P i)) = l1 ++ l2 := List.ofFn_add _
  have nodes1 : ∀ ν ∈ l1, Node ν (D * r ^ k) (a * r ^ k) p0 := fun ν hν => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hν; exact T.node_spec k _
  have nodes2 : ∀ ν ∈ l2, Node ν (D * r ^ k) (a * r ^ k) p0 := fun ν hν => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hν; exact T.node_spec k _
  have Dk : 0 ≤ D * r ^ k := by positivity
  obtain ⟨hp1, ⟨C1, hC1⟩, hV1⟩ := listConv_facts Dk l1 (fun ν hν => ⟨(nodes1 ν hν).prob, (nodes1 ν hν).center⟩)
  obtain ⟨hp2, ⟨C2, hC2⟩, hV2⟩ := listConv_facts Dk l2 (fun ν hν => ⟨(nodes2 ν hν).prob, (nodes2 ν hν).center⟩)
  haveI := hp1; haveI := hp2
  have len1 : l1.length = h := List.length_ofFn
  have len2 : l2.length = h := List.length_ofFn
  have β1 : ∀ z', (listConv l1).real (ball z' b) ≤ β := fun z' => by
    have := listConv_ball_le (by positivity) (by positivity) hp0 l1 nodes1 (by rw [len1]; exact hh) z' hb
    simp only [len1] at this; exact this
  have β2 : ∀ z', (listConv l2).real (ball z' b) ≤ β := fun z' => by
    have := listConv_ball_le (by positivity) (by positivity) hp0 l2 nodes2 (by rw [len2]; exact hh) z' hb
    simp only [len2] at this; exact this
  have hconv : T.tupleConv P = (listConv l1).conv (listConv l2) := by
    unfold tupleConv; rw [hsplit, listConv_append l1 l2 (fun ν hν => (nodes1 ν hν).prob)
      (fun ν hν => (nodes2 ν hν).prob)]
  have hmean : lawMean (T.tupleConv P) = lawMean (listConv l1) + lawMean (listConv l2) := by
    rw [hconv, lawMean_conv hC1 hC2]
  have sp := conv_ball_split (listConv l1) (listConv l2) hC1 hC2 (by positivity) β1 β2 z
  rw [hconv]
  refine ⟨sp.1, fun x hx far => ?_⟩
  rw [lawMean_conv hC1 hC2] at far
  refine (sp.2 x hx far).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [len1] at hV1; rw [len2] at hV2
  push_cast; linarith


/-- Covering a ball by balls of a fixed radius. -/
theorem ball_le_cover (m : Measure ℝ) [IsFiniteMeasure m] {R q : ℝ} (hR : 0 < R)
    (hq : ∀ z, m.real (ball z R) ≤ q) (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    m.real (ball c ρ) ≤ (⌈2 * ρ / R⌉₊ + 1 : ℕ) * q := by
  set N := ⌈2 * ρ / R⌉₊ + 1
  have cover : ball c ρ ⊆ ⋃ i ∈ Finset.range N, ball (c - ρ + i * R) R := by
    intro y hy
    rw [mem_ball, Real.dist_eq, abs_lt] at hy
    set t := (y - (c - ρ)) / R
    have t0 : 0 ≤ t := div_nonneg (by linarith) hR.le
    have t1 : t < 2 * ρ / R := by
      rw [div_lt_div_iff_of_pos_right hR]; linarith
    refine mem_iUnion₂.2 ⟨⌊t⌋₊, Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.floor_le t0
      have h2 : (⌊t⌋₊ : ℝ) < ⌈2 * ρ / R⌉₊ + 1 := by
        have := Nat.le_ceil (2 * ρ / R); linarith
      exact_mod_cast h2
    · rw [mem_ball, Real.dist_eq, abs_lt]
      have f1 := Nat.floor_le t0
      have f2 := Nat.lt_floor_add_one t
      have ht : y = c - ρ + t * R := by simp only [t]; field_simp
      constructor <;> nlinarith
  calc m.real (ball c ρ) ≤ m.real (⋃ i ∈ Finset.range N, ball (c - ρ + i * R) R) :=
        measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ i ∈ Finset.range N, m.real (ball (c - ρ + i * R) R) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, q := Finset.sum_le_sum fun i _ => hq _
    _ = N * q := by simp


theorem inv_sq_partial (n : ℕ) : ∑ j ∈ Finset.range n, (1 : ℝ) / ((j:ℝ) + 1) ^ 2 ≤ 2 := by
  have tel : ∀ j : ℕ, (1 : ℝ) / ((j:ℝ) + 1) ^ 2 ≤ 2 * (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) := by
    intro j
    have e : 2 * (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) = 2 / (((j:ℝ) + 1) * ((j:ℝ) + 2)) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ j ∈ Finset.range n, (1 : ℝ) / ((j:ℝ) + 1) ^ 2
      ≤ ∑ j ∈ Finset.range n, 2 * (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) := Finset.sum_le_sum fun j _ => tel j
    _ = 2 * (1 - 1 / ((n:ℝ) + 1)) := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_range_sub (fun j : ℕ => -(1 / ((j:ℝ) + 1))) n
        simp only [Nat.cast_add, Nat.cast_one, neg_sub_neg, Nat.cast_zero, zero_add, div_one] at this
        rw [show ∑ j ∈ Finset.range n, (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) =
          ∑ j ∈ Finset.range n, (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 1 + 1)) by
            apply Finset.sum_congr rfl; intro j _; ring_nf, this]
    _ ≤ 2 := by have : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
                linarith

theorem inv_sq_summable : Summable fun j : ℕ => (1 : ℝ) / ((j:ℝ) + 1) ^ 2 :=
  summable_of_sum_range_le (fun j => by positivity) inv_sq_partial

theorem inv_sq_tsum_le : ∑' j : ℕ, (1 : ℝ) / ((j:ℝ) + 1) ^ 2 ≤ 2 :=
  Real.tsum_le_of_sum_range_le (fun j => by positivity) inv_sq_partial


theorem replicate_prob (n : ℕ) : IsProbabilityMeasure (listConv (List.replicate n T.root)) := by
  apply listConv_prob
  intro μ hμ
  rw [List.eq_of_mem_replicate hμ]
  exact T.prob 0 _

theorem replicate_real (k n : ℕ) (S : Set ℝ) (hS : MeasurableSet S) :
    (listConv (List.replicate n T.root)).real S =
      ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), (T.tupleConv P).real S := by
  haveI := T.replicate_prob n
  have hP : ∀ P : Fin n → (Fin k → Fin K), IsProbabilityMeasure (T.tupleConv P) :=
    fun P => listConv_prob _ (T.tupleConv_allProb P)
  rw [measureReal_def, T.replicate_eq_tuples k n S hS, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun P _ => measure_ne_top _ _)]
  congr 1
  simp

set_option maxHeartbeats 1000000 in
/-- Propagation of small-ball bounds for the `2h`-fold convolution across `L` levels. -/
theorem propagate (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (hr0 : 0 < r) (hr1 : r ≤ 1) {h : ℕ}
    (hh : 0 < h) (k L : ℕ) {q : ℝ}
    (hq : ∀ z, (listConv (List.replicate (h + h) T.root)).real
      (ball z (Real.sqrt ((h + h : ℕ) : ℝ) * r ^ k)) ≤ q) (z : ℝ) :
    (listConv (List.replicate (h + h) T.root)).real (ball z (Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (k + L))) ≤
      Real.exp (1/2) * (Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (k + L) * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (k + L)) ^ 2 / (16 * (D * r ^ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2)) * q) := by
  haveI := T.replicate_prob (h + h)
  set n := h + h
  set W := listConv (List.replicate n T.root)
  set R := Real.sqrt (n : ℝ) * r ^ k
  set b := Real.sqrt (n : ℝ) * r ^ (k + L)
  set β := Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * r ^ k) ^ 2)))
  set N := ⌈2 * (2 * D + 1)⌉₊ + 1
  have npos : (0:ℝ) < n := by positivity
  have Rpos : 0 < R := by positivity
  have bpos : 0 < b := by positivity
  have bR : b ≤ R := by
    simp only [b, R, pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0.le hr1))
      (by positivity)
  have R2 : R ^ 2 = n * r ^ (2 * k) := by
    simp only [R]; rw [mul_pow, Real.sq_sqrt npos.le, ← pow_mul, mul_comm k 2]
  have β0 : 0 ≤ β := by positivity
  have q0 : 0 ≤ q := measureReal_nonneg.trans (hq 0)
  have hP : ∀ P : Fin n → (Fin k → Fin K), IsProbabilityMeasure (T.tupleConv P) :=
    fun P => listConv_prob _ (T.tupleConv_allProb P)
  -- covering
  have cov : ∀ c, W.real (ball c ((2 * D + 1) * R)) ≤ N * q := by
    intro c
    have := ball_le_cover W Rpos hq c (ρ := (2 * D + 1) * R) (by positivity)
    rwa [show 2 * ((2 * D + 1) * R) / R = 2 * (2 * D + 1) by field_simp; ring] at this
  -- per tuple facts
  have Dk : 0 ≤ D * r ^ k := by positivity
  have facts : ∀ P : Fin n → (Fin k → Fin K), (∃ C, ∀ᵐ x ∂T.tupleConv P, |x| ≤ C) ∧
      lawVar (T.tupleConv P) ≤ n * (D * r ^ k) ^ 2 := by
    intro P
    obtain ⟨_, hC, hV⟩ := listConv_facts Dk (List.ofFn fun i => T.node k (P i)) (fun ν hν => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hν; exact ⟨T.prob k _, T.center k _⟩)
    refine ⟨hC, ?_⟩
    simpa [List.length_ofFn] using hV
  have cheb : ∀ (P : Fin n → (Fin k → Fin K)) (c : ℝ), |lawMean (T.tupleConv P) - c| < R →
      3/4 ≤ (T.tupleConv P).real (ball c ((2 * D + 1) * R)) := by
    intro P c hc
    obtain ⟨⟨C, hC⟩, hV⟩ := facts P
    have y0 : 0 < 2 * D * R := by positivity
    have ch := chebyshev_law hC y0
    have quarter : lawVar (T.tupleConv P) / (2 * D * R) ^ 2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity), mul_pow, R2]
      have : (D * r ^ k) ^ 2 = D ^ 2 * r ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
      rw [this] at hV
      nlinarith
    have sub : {x : ℝ | 2 * D * R ≤ |x - lawMean (T.tupleConv P)|}ᶜ ⊆ ball c ((2 * D + 1) * R) := by
      intro x hx
      simp only [mem_compl_iff, mem_setOf_eq, not_le] at hx
      rw [mem_ball, Real.dist_eq]
      calc |x - c| = |(x - lawMean (T.tupleConv P)) + (lawMean (T.tupleConv P) - c)| := by ring_nf
        _ ≤ |x - lawMean (T.tupleConv P)| + |lawMean (T.tupleConv P) - c| := abs_add _ _
        _ < 2 * D * R + R := by linarith
        _ = (2 * D + 1) * R := by ring
    have mS : MeasurableSet {x : ℝ | 2 * D * R ≤ |x - lawMean (T.tupleConv P)|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hc' := measureReal_mono (μ := T.tupleConv P) sub (measure_ne_top _ _)
    rw [measureReal_compl mS, measureReal_univ_eq_one] at hc'
    linarith
  -- counting tuples whose mean is near a point
  have count : ∀ c, ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
      (if |lawMean (T.tupleConv P) - c| < R then (1:ℝ) else 0) ≤ (4/3) * (N * q) := by
    intro c
    calc ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          (if |lawMean (T.tupleConv P) - c| < R then (1:ℝ) else 0)
        ≤ ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          (4/3) * (T.tupleConv P).real (ball c ((2 * D + 1) * R)) := by
          gcongr with P
          split_ifs with hc
          · have := cheb P c hc; linarith
          · positivity
      _ = (4/3) * W.real (ball c ((2 * D + 1) * R)) := by
          rw [T.replicate_real k n _ measurableSet_ball, ← Finset.mul_sum]; ring
      _ ≤ (4/3) * (N * q) := by gcongr; exact cov c
  -- weights
  let Φ (y : ℝ) : ℝ := if |z - y| < 3 * R then 1 else 9 * D ^ 2 * R ^ 2 / |z - y| ^ 2
  have tupleB : ∀ P : Fin n → (Fin k → Fin K),
      (T.tupleConv P).real (ball z b) ≤ β * Φ (lawMean (T.tupleConv P)) := by
    intro P
    have tb := T.tuple_ball_bound hD ha hp0 hr0 hh P bpos z
    simp only [Φ]
    split_ifs with hnear
    · rw [mul_one]; exact tb.1
    · push_neg at hnear
      set y := |z - lawMean (T.tupleConv P)|
      have y0 : 0 < y := by linarith
      have hx : 0 < y / 3 := by positivity
      have far : 2 * (y / 3) + b ≤ y := by linarith
      refine (tb.2 (y / 3) hx far).trans (le_of_eq ?_)
      congr 1
      have : (D * r ^ k) ^ 2 = D ^ 2 * r ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
      rw [this, R2]; field_simp; simp only [n, Nat.cast_add]; ring
  let ψ (j : ℕ) : ℝ := 16 * (1 + 9 * D ^ 2) / ((j:ℝ) + 1) ^ 2
  let I (j : ℕ) (y : ℝ) : ℝ := (if |y - (z + j * R)| < R then 1 else 0) + (if |y - (z - j * R)| < R then 1 else 0)
  have I02 : ∀ j y, 0 ≤ I j y ∧ I j y ≤ 2 := fun j y => by
    simp only [I]; constructor <;> split_ifs <;> norm_num
  have ψsum : Summable ψ :=
    (inv_sq_summable.mul_left (16 * (1 + 9 * D ^ 2))).congr fun j => by simp only [ψ]; ring
  have ψ0 : ∀ j, 0 ≤ ψ j := fun j => by positivity
  have sumI : ∀ y, Summable fun j => ψ j * I j y := fun y =>
    (ψsum.mul_right 2).of_nonneg_of_le (fun j => mul_nonneg (ψ0 j) (I02 j y).1)
      (fun j => mul_le_mul_of_nonneg_left (I02 j y).2 (ψ0 j))
  have major : ∀ y, Φ y ≤ ∑' j, ψ j * I j y := by
    intro y
    set j0 := ⌊|z - y| / R⌋₊
    have f1 : (j0 : ℝ) ≤ |z - y| / R := Nat.floor_le (by positivity)
    have f2 : |z - y| / R < j0 + 1 := Nat.lt_floor_add_one _
    have f1' : j0 * R ≤ |z - y| := by rwa [le_div_iff₀ Rpos] at f1
    have f2' : |z - y| < (j0 + 1) * R := by rwa [div_lt_iff₀ Rpos] at f2
    have Ij : 1 ≤ I j0 y := by
      simp only [I]
      rcases le_or_lt z y with hzy | hzy
      · rw [abs_of_nonpos (show z - y ≤ 0 by linarith)] at f1' f2'
        have : |y - (z + j0 * R)| < R := by rw [abs_lt]; constructor <;> linarith
        rw [if_pos this]; split_ifs <;> norm_num
      · rw [abs_of_pos (show 0 < z - y by linarith)] at f1' f2'
        have : |y - (z - j0 * R)| < R := by rw [abs_lt]; constructor <;> linarith
        rw [if_pos this]; split_ifs <;> norm_num
    have Φψ : Φ y ≤ ψ j0 := by
      simp only [Φ, ψ]
      split_ifs with hn
      · have j2 : (j0 : ℝ) + 1 ≤ 3 := by
          have : (j0 : ℝ) * R < 3 * R := lt_of_le_of_lt f1' hn
          have := lt_of_mul_lt_mul_right this Rpos.le
          have : j0 < 3 := by exact_mod_cast this
          have : (j0 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 this
          linarith
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg D, pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (j0:ℝ) + 1) j2 2]
      · push_neg at hn
        have j3 : (3:ℝ) ≤ j0 + 1 := by
          have := lt_of_le_of_lt hn f2'
          have := lt_of_mul_lt_mul_right this Rpos.le
          linarith [this]
        have j0pos : (0:ℝ) < j0 := by linarith
        have yy : (j0 * R) ^ 2 ≤ |z - y| ^ 2 := pow_le_pow_left₀ (by positivity) f1' 2
        have yp : 0 < |z - y| := lt_of_lt_of_le (by positivity) hn
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hj : ((j0:ℝ) + 1) ^ 2 ≤ 4 * (j0:ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg D, mul_le_mul_of_nonneg_left yy (sq_nonneg D), sq_nonneg R,
          mul_le_mul_of_nonneg_left hj (mul_nonneg (sq_nonneg D) (sq_nonneg R))]
    calc Φ y ≤ ψ j0 := Φψ
      _ ≤ ψ j0 * I j0 y := le_mul_of_one_le_right (ψ0 j0) Ij
      _ ≤ ∑' j, ψ j * I j y := (sumI y).le_tsum j0 (fun j _ => mul_nonneg (ψ0 j) (I02 j y).1)
  -- assemble
  rw [T.replicate_real k n _ measurableSet_ball]
  have Kp : (0:ℝ) < K := by exact_mod_cast T.K_pos
  have c3 : (0:ℝ) < ((K:ℝ) ^ (k * n))⁻¹ := by positivity
  calc ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), (T.tupleConv P).real (ball z b)
      ≤ ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          β * ∑' j, ψ j * I j (lawMean (T.tupleConv P)) := by
        gcongr with P
        exact (tupleB P).trans (mul_le_mul_of_nonneg_left (major _) β0)
    _ = β * ∑' j, ψ j * (((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          I j (lawMean (T.tupleConv P))) := by
        have ex : ∑ P : Fin n → (Fin k → Fin K), ∑' j, ψ j * I j (lawMean (T.tupleConv P)) =
            ∑' j, ∑ P : Fin n → (Fin k → Fin K), ψ j * I j (lawMean (T.tupleConv P)) :=
          (Summable.tsum_finsetSum (fun P _ => sumI _)).symm
        calc ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
              β * ∑' j, ψ j * I j (lawMean (T.tupleConv P))
            = β * (((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
                ∑' j, ψ j * I j (lawMean (T.tupleConv P))) := by rw [← Finset.mul_sum]; ring
          _ = β * (((K:ℝ) ^ (k * n))⁻¹ * ∑' j, ∑ P : Fin n → (Fin k → Fin K),
                ψ j * I j (lawMean (T.tupleConv P))) := by rw [ex]
          _ = β * ∑' j, ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
                ψ j * I j (lawMean (T.tupleConv P)) := by rw [tsum_mul_left]
          _ = _ := by
            congr 1; apply tsum_congr; intro j; rw [← Finset.mul_sum]; ring
    _ ≤ β * ∑' j, ψ j * (2 * ((4/3) * (N * q))) := by
        have bound : ∀ j, ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
            I j (lawMean (T.tupleConv P)) ≤ 2 * ((4/3) * (N * q)) := by
          intro j
          have e : ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), I j (lawMean (T.tupleConv P)) =
              ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
                (if |lawMean (T.tupleConv P) - (z + j * R)| < R then (1:ℝ) else 0) +
              ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
                (if |lawMean (T.tupleConv P) - (z - j * R)| < R then (1:ℝ) else 0) := by
            rw [← mul_add, ← Finset.sum_add_distrib]
          rw [e]
          have h1 := count (z + j * R)
          have h2 := count (z - j * R)
          linarith
        have nonneg : ∀ j, 0 ≤ ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
            I j (lawMean (T.tupleConv P)) := fun j =>
          mul_nonneg c3.le (Finset.sum_nonneg fun P _ => (I02 j _).1)
        apply mul_le_mul_of_nonneg_left _ β0
        exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (bound j) (ψ0 j))
          ((ψsum.mul_right (2 * ((4/3) * (N * q)))).of_nonneg_of_le
            (fun j => mul_nonneg (ψ0 j) (nonneg j)) (fun j => mul_le_mul_of_nonneg_left (bound j) (ψ0 j)))
          (ψsum.mul_right _)
    _ = β * ((8/3) * N * q * ∑' j, ψ j) := by rw [tsum_mul_right]; ring
    _ ≤ β * ((8/3) * N * q * (16 * (1 + 9 * D ^ 2) * 2)) := by
        apply mul_le_mul_of_nonneg_left _ β0
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have e : ∑' j, ψ j = 16 * (1 + 9 * D ^ 2) * ∑' j : ℕ, (1 : ℝ) / ((j:ℝ) + 1) ^ 2 := by
          rw [← tsum_mul_left]; congr 1; funext j; simp only [ψ]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left inv_sq_tsum_le (by positivity)
    _ = _ := by ring


/-- Iterated propagation: small balls of the `2h`-fold convolution at the scales
`√(2h) r^{jL}` decay geometrically. -/
theorem iterate_scales (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (hr0 : 0 < r) (hr1 : r ≤ 1) {h : ℕ}
    (hh : 0 < h) (L : ℕ) {A : ℝ}
    (hA : ∀ k : ℕ, Real.exp (1/2) * (Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (k + L) *
          Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (k + L)) ^ 2 / (16 * (D * r ^ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2))) ≤ A) (hA0 : 0 ≤ A) :
    ∀ j : ℕ, ∀ z, (listConv (List.replicate (h + h) T.root)).real
      (ball z (Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (j * L))) ≤ A ^ j := by
  haveI := T.replicate_prob (h + h)
  intro j
  induction j with
  | zero => intro z; simpa using measureReal_le_one
  | succ j ih =>
    intro z
    have step := T.propagate hD ha hp0 hr0 hr1 hh (j * L) L ih z
    rw [show j * L + L = (j + 1) * L by ring] at step
    refine step.trans ?_
    rw [pow_succ]
    have := hA (j * L)
    have q0 : 0 ≤ A ^ j := pow_nonneg hA0 j
    calc _ = (Real.exp (1/2) * (Real.sqrt ((h + h : ℕ) : ℝ) * r ^ ((j + 1) * L) *
          Real.sqrt (3 / (h * p0 * (a * r ^ (j * L)) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * r ^ ((j + 1) * L)) ^ 2 /
            (16 * (D * r ^ (j * L)) ^ 2))) *
          ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2)))) * A ^ j := by ring
      _ ≤ A * A ^ j := by
          apply mul_le_mul_of_nonneg_right _ q0
          rw [show (j + 1) * L = j * L + L by ring]; exact this
      _ = A ^ j * A := by ring


theorem first_term (hr0 : 0 < r) (ha : 0 < a) (hp0 : 0 < p0) {h : ℕ} (hh : 0 < h) (k L : ℕ) :
    Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (k + L) * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) =
      r ^ L * Real.sqrt (6 / (p0 * a ^ 2)) := by
  have hpos : (0:ℝ) < h := by exact_mod_cast hh
  rw [mul_comm (Real.sqrt _) (r ^ (k + L)), mul_assoc, ← Real.sqrt_mul (by positivity)]
  have e : ((h + h : ℕ) : ℝ) * (3 / (h * p0 * (a * r ^ k) ^ 2)) =
      (6 / (p0 * a ^ 2)) * ((r ^ k)⁻¹) ^ 2 := by
    push_cast; field_simp; ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), pow_add]
  field_simp
  ring

theorem second_term (hD : 0 < D) (hr0 : 0 < r) (h k L : ℕ) :
    Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (k + L)) ^ 2 / (16 * (D * r ^ k) ^ 2)) =
      Real.exp (-((h + h : ℕ) : ℝ) * (r ^ L) ^ 2 / (16 * D ^ 2)) := by
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity), pow_add]
  field_simp; ring

/-- **Small balls for convolution powers of a spread tree.** -/
theorem frostman (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (hr0 : 0 < r) (hr1 : r < 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 0 < C ∧ ∀ z s, 0 < s →
      (listConv (List.replicate n T.root)).real (ball z s) ≤ C * s ^ (1 - ρ) := by
  set N := ⌈2 * (2 * D + 1)⌉₊ + 1
  set S6 := Real.sqrt (6 / (p0 * a ^ 2))
  have S6p : 0 < S6 := Real.sqrt_pos.2 (by positivity)
  set K0 := 2 * Real.exp (1/2) * S6 * ((8/3) * N * (32 * (1 + 9 * D ^ 2)))
  have K0p : 0 < K0 := by positivity
  -- choice of L
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ K0 * (r ^ L) ^ ρ ≤ 1 := by
    have lim : Tendsto (fun L : ℕ => K0 * (r ^ L) ^ ρ) atTop (𝓝 0) := by
      have t := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
      have := ((Real.continuousAt_rpow_const 0 ρ (Or.inr hρ0.le)).tendsto.comp t).const_mul K0
      simpa [Real.zero_rpow hρ0.ne'] using this
    obtain ⟨L, hL⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1))
    exact ⟨L, (hL L le_rfl).2, (hL L le_rfl).1.le⟩
  set t := r ^ L
  have t0 : 0 < t := by positivity
  have t1 : t < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  -- choice of h
  set H0 := 16 * Real.sqrt 2 * D ^ 2 / (2 * t ^ 3 * S6)
  set h := ⌈H0⌉₊ + 1
  have hpos : 0 < h := Nat.succ_pos _
  have hge : H0 ≤ h := by have := Nat.le_ceil H0; push_cast [h]; linarith
  have expo : Real.sqrt 2 * Real.exp (-((h + h : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2)) ≤ t * S6 := by
    set x := ((h + h : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2)
    have xp : 0 < x := by positivity
    have ex : Real.exp (-x) ≤ x⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ xp (by linarith [Real.add_one_le_exp x])
    have e2 : -((h + h : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2) = -x := by simp only [x]; ring
    rw [e2]
    calc Real.sqrt 2 * Real.exp (-x) ≤ Real.sqrt 2 * x⁻¹ := mul_le_mul_of_nonneg_left ex (by positivity)
      _ ≤ t * S6 := by
        simp only [x]
        rw [inv_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have : H0 * (2 * t ^ 3 * S6) = 16 * Real.sqrt 2 * D ^ 2 := by
          simp only [H0]; field_simp
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hge (show (0:ℝ) ≤ 2 * t ^ 3 * S6 by positivity)]
  -- the per-step constant
  have hA : ∀ k : ℕ, Real.exp (1/2) * (Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (k + L) *
          Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * r ^ (k + L)) ^ 2 / (16 * (D * r ^ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2))) ≤ K0 * t := by
    intro k
    rw [first_term hr0 ha hp0 hpos k L, second_term hD hr0 h k L]
    simp only [K0]
    have : Real.exp (1/2) * (t * S6 + Real.sqrt 2 * Real.exp (-((h + h : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2))) ≤
        Real.exp (1/2) * (2 * t * S6) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le; linarith
    calc _ ≤ Real.exp (1/2) * (2 * t * S6) * ((8/3) * (N:ℝ) * (32 * (1 + 9 * D ^ 2))) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have iter := T.iterate_scales hD ha hp0 hr0 hr1.le hpos L hA (by positivity)
  have At : K0 * t ≤ t ^ (1 - ρ) := by
    rw [Real.rpow_sub t0, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos t0 _)]
    calc K0 * t * t ^ ρ = t * (K0 * t ^ ρ) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hL t0.le
      _ = t := mul_one t
  set n := h + h
  have npos : (0:ℝ) < n := by positivity
  refine ⟨n, by omega, (Real.sqrt n * t) ^ (-(1 - ρ)), by positivity, fun z s hs => ?_⟩
  haveI := T.replicate_prob n
  by_cases big : Real.sqrt n ≤ s
  · refine measureReal_le_one.trans ?_
    rw [Real.mul_rpow (by positivity) t0.le, Real.rpow_neg (by positivity), Real.rpow_neg t0.le]
    have h1 : (Real.sqrt n) ^ (1 - ρ) ≤ s ^ (1 - ρ) := Real.rpow_le_rpow (by positivity) big (by linarith)
    have h2 : t ^ (1 - ρ) ≤ 1 := Real.rpow_le_one t0.le t1.le (by linarith)
    have p1 : 0 < (Real.sqrt n) ^ (1 - ρ) := by positivity
    have p2 : 0 < t ^ (1 - ρ) := by positivity
    rw [← mul_inv, le_inv_mul_iff₀ (by positivity), mul_one]
    calc (Real.sqrt n) ^ (1 - ρ) * t ^ (1 - ρ) ≤ (Real.sqrt n) ^ (1 - ρ) * 1 :=
          mul_le_mul_of_nonneg_left h2 p1.le
      _ ≤ s ^ (1 - ρ) := by rw [mul_one]; exact h1
  · push_neg at big
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (show 1 ≤ Real.sqrt n / s by
      rw [le_div_iff₀ hs]; linarith) (show 1 < t⁻¹ from one_lt_inv_iff₀.2 ⟨t0, t1⟩)
    have sqp : 0 < Real.sqrt n := Real.sqrt_pos.2 npos
    rw [inv_pow, inv_le_comm₀ (pow_pos t0 j) (by positivity), inv_div] at hj1
    rw [inv_pow, lt_inv_comm₀ (by positivity) (pow_pos t0 (j+1)), inv_div] at hj2
    have sle : s ≤ Real.sqrt n * t ^ j := by rwa [div_le_iff₀ sqp, mul_comm] at hj1
    have slt : Real.sqrt n * t ^ (j + 1) < s := by rwa [lt_div_iff₀ sqp, mul_comm] at hj2
    have rad : Real.sqrt n * r ^ (j * L) = Real.sqrt n * t ^ j := by
      simp only [t]; rw [← pow_mul, mul_comm L j]
    have bound := iter j z
    rw [rad] at bound
    have mono : (listConv (List.replicate n T.root)).real (ball z s) ≤
        (listConv (List.replicate n T.root)).real (ball z (Real.sqrt n * t ^ j)) :=
      measureReal_mono (ball_subset_ball sle) (measure_ne_top _ _)
    refine mono.trans (bound.trans ?_)
    have tj : t ^ j < s / (Real.sqrt n * t) := by
      rw [lt_div_iff₀ (by positivity)]; calc t ^ j * (Real.sqrt n * t) = Real.sqrt n * t ^ (j + 1) := by ring
        _ < s := slt
    calc (K0 * t) ^ j ≤ (t ^ (1 - ρ)) ^ j := pow_le_pow_left₀ (by positivity) At j
      _ = (t ^ j) ^ (1 - ρ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul t0.le, ← Real.rpow_mul t0.le,
            mul_comm]
      _ ≤ (s / (Real.sqrt n * t)) ^ (1 - ρ) := Real.rpow_le_rpow (by positivity) tj.le (by linarith)
      _ = (Real.sqrt n * t) ^ (-(1 - ρ)) * s ^ (1 - ρ) := by
          rw [Real.div_rpow hs.le (by positivity), Real.rpow_neg (by positivity), div_eq_inv_mul]


/-- **Lemma D.2, uniform scalar case, in the form used by Lemma D.1.** -/
theorem moment_bound (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (hr0 : 0 < r) (hr1 : r < 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ p Cω : ℝ, 1 < p ∧ 1 ≤ Cω ∧ ∀ e : ℝ, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
      ∫ ξ, ‖charFun T.root (ξ • e)‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2) := by
  obtain ⟨n, hn, C, hC, ball⟩ := T.frostman hD ha hp0 hr0 hr1 hρ0 hρ1
  haveI := T.replicate_prob n
  haveI : IsProbabilityMeasure T.root := T.prob 0 _
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨2 * n, max 1 (8 * C), by linarith, le_max_left _ _, fun e he w hw => ?_⟩
  set W := listConv (List.replicate n T.root)
  have hall : AllProb (List.replicate n T.root) := fun μ hμ => by
    rw [List.eq_of_mem_replicate hμ]; infer_instance
  have pt : ∀ ξ : ℝ, ‖charFun T.root (ξ • e)‖ ^ ((2 * n : ℕ) : ℝ) = ‖charFun W ξ‖ ^ 2 := by
    intro ξ
    have ee : e = 1 ∨ e = -1 := by
      rw [Real.norm_eq_abs] at he; rcases abs_eq (zero_le_one) |>.1 he with h | h <;> simp [h]
    have nm : ‖charFun T.root (ξ • e)‖ = ‖charFun T.root ξ‖ := by
      rcases ee with rfl | rfl
      · simp
      · rw [smul_eq_mul, mul_neg_one, charFun_neg, RCLike.norm_conj]
    rw [nm, Real.rpow_natCast, charFun_listConv _ hall, List.map_replicate, List.prod_replicate,
      norm_pow, ← pow_mul, mul_comm]
  have e2 : ∫ ξ, ‖charFun T.root (ξ • e)‖ ^ ((2 * n : ℕ) : ℝ) ∂gaussianReal 0 w = gaussEnergy w W := by
    unfold gaussEnergy; congr 1; funext ξ; exact pt ξ
  push_cast at e2
  rw [e2]
  have hb : ∀ᵐ z ∂W, ∀ r : ℝ, 0 < r → W (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ (1 - ρ)) :=
    ae_of_all _ fun z r hr => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top W _)]
      exact ENNReal.ofReal_le_ofReal (ball z r hr)
  have := gaussEnergy_le_of_ball W hC.le (by linarith) hb w (by linarith)
  rw [measureReal_univ_eq_one, mul_one] at this
  refine this.trans ?_
  rw [show -(1 - ρ) / 2 = -(1 - ρ) / 2 from rfl]
  apply mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SpreadTree

end Takagi
