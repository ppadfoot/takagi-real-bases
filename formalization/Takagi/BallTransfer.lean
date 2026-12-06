import Takagi.TransferExhaustion
import Takagi.Cancellation
import Takagi.MassDistribution

/-! From square estimates for the two-sided height to genuine Euclidean
balls for the original one-sided graph. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- The window length asymptotic converts the square bound to any power
strictly below its limiting exponent, absorbing both fixed constants. -/
theorem window_power_bound {A D β p u : ℝ} (hD : 0<D) (hDA : D<A) (hβ : 0<β)
    (hu : u < 1-p*Real.log β/Real.log 2*(1/D-1/A))
    {c C : ℝ} (hc : 0<c) (hC : 0≤C) :
    ∀ᶠ K : ℕ in atTop,
      let s := ((2:ℝ)^(K+1))⁻¹
      let M := windowStop D K-windowStart A K
      C*(s*β^(p*(M:ℝ))) ≤ (c*s)^u := by
  by_cases zero : C=0
  · subst C
    exact Eventually.of_forall (fun k => by dsimp; rw [zero_mul]; positivity)
  have cp := hC.lt_of_ne' zero
  let R := 1/D-1/A
  let M (k : ℕ) := windowStop D k-windowStart A k
  let h := Real.log 2
  have hpos : 0<h := Real.log_pos (by norm_num)
  let a := Real.log C-u*Real.log c+(u-1)*h
  have neg : (u-1)*h + p*Real.log β*R < 0 := by
    change u < 1-p*Real.log β/h*R at hu
    have H := mul_lt_mul_of_pos_right hu hpos
    rw [sub_mul,one_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hpos.ne'] at H
    linarith
  have rate := (physical_window_rates hD hDA).2.2.2.2.1
  have small := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop a
  have lim := (small.add_const ((u-1)*h)).add (rate.const_mul (p*Real.log β))
  have ev := lim.eventually (gt_mem_nhds (show 0+(u-1)*h+p*Real.log β*R<0 by simpa using neg))
  filter_upwards [ev,eventually_gt_atTop 0] with K below hk
  let s := ((2:ℝ)^(K+1))⁻¹
  have sp : 0<s := by dsimp [s]; positivity
  have powpos := Real.rpow_pos_of_pos hβ (p*(M K:ℝ))
  have kp : 0<(K:ℝ) := by exact_mod_cast hk
  change a/(K:ℝ)+(u-1)*h + p*Real.log β*((M K:ℝ)/K)<0 at below
  have H := mul_lt_mul_of_pos_right below kp
  field_simp [kp.ne'] at H
  change C*(s*β^(p*(M K:ℝ))) ≤ (c*s)^u
  apply (Real.log_le_log_iff (mul_pos cp (mul_pos sp powpos)) (Real.rpow_pos_of_pos (mul_pos hc sp) u)).mp
  rw [Real.log_mul cp.ne' (mul_pos sp powpos).ne',Real.log_mul sp.ne' powpos.ne',
    Real.log_rpow hβ,Real.log_rpow (mul_pos hc sp),Real.log_mul hc.ne' sp.ne']
  have ls : Real.log s = -((K:ℝ)+1)*h := by simp [s,h,Real.log_pow]; ring
  rw [ls]; dsimp [a] at H; linarith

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

end Takagi
