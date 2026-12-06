import Takagi.GeometricDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Extracting a countable closed-ball rate from an all-radii limit,
and comparing a positive interval component with the full probability. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

private theorem dilated_ball_rate (ν : Measure ℝ) (x : ℝ) {t q c : ℝ} (hc : 0<c) (hq : 0<q) (h1 : q<1)
    (lim : Tendsto (fun u : ℝ => Real.log (ν (ball x u)).toReal/Real.log u) (𝓝[>] 0) (𝓝 t)) :
    Tendsto (fun n : ℕ => -Real.log (ν (ball x (c*q^n))).toReal/(n:ℝ)) atTop (𝓝 (t*(-Real.log q))) := by
  let r (n : ℕ) := c*q^n
  have sm : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).const_mul c,
    Eventually.of_forall fun n => mul_pos hc (pow_pos hq n)⟩
  have scale : Tendsto (fun n : ℕ => -Real.log (r n)/(n:ℝ)) atTop (𝓝 (-Real.log q)) := by
    have H := (tendsto_const_nhds (x := -Real.log c)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    apply (show Tendsto (fun n : ℕ => -Real.log c/(n:ℝ)-Real.log q) _ _ from by simpa using H.sub_const (Real.log q)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [r]; rw [Real.log_mul hc.ne' (pow_pos hq n).ne',Real.log_pow]
    field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']; ring
  apply ((lim.comp sm).mul scale).congr'
  filter_upwards [sm.eventually (Ioo_mem_nhdsGT zero_lt_one),eventually_gt_atTop 0] with n hn np
  change _/Real.log (r n)*(-Real.log (r n)/(n:ℝ))=_
  change _/Real.log (r n)*(-Real.log (r n)/(n:ℝ))= -Real.log (ν (ball x (r n))).toReal/(n:ℝ)
  field_simp [(Real.log_neg hn.1 hn.2).ne,show (n:ℝ)≠0 by exact_mod_cast np.ne']; ring

theorem closed_rate_of_local_dimension (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) {t q : ℝ}
    (hq : 0<q) (h1 : q<1) (pos : ∀ u>0, 0<ν (ball x u))
    (lim : Tendsto (fun u : ℝ => Real.log (ν (ball x u)).toReal/Real.log u) (𝓝[>] 0) (𝓝 t)) :
    Tendsto (fun n : ℕ => -Real.log (ν (closedBall x (q^n))).toReal/(n:ℝ)) atTop (𝓝 (t*(-Real.log q))) := by
  have upper := dilated_ball_rate ν x zero_lt_one hq h1 lim
  simp only [one_mul] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (dilated_ball_rate ν x (by norm_num : (0:ℝ)<2) hq h1 lim) upper
  · intro n
    have small : q^n<2*q^n := by linarith [pow_pos hq n]
    have pm := (pos _ (pow_pos hq n)).trans_le (measure_mono ball_subset_closedBall)
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (ENNReal.toReal_pos pm.ne' (measure_ne_top _ _))
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (closedBall_subset_ball small))))) (Nat.cast_nonneg n)
  · intro n
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (ENNReal.toReal_pos (pos _ (pow_pos hq n)).ne' (measure_ne_top _ _))
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ball_subset_closedBall)))) (Nat.cast_nonneg n)

theorem local_dimension_of_interval_component (ν θ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure θ]
    (x : ℝ) {t c : ℝ} (tp : 0<t) (cp : 0<c) (pos : ∀ u>0, 0<ν (ball x u))
    (dom : ∀ u>0, c*(ν (ball x u)).toReal≤(θ (ball x u)).toReal)
    (lim : Tendsto (fun u : ℝ => Real.log (ν (ball x u)).toReal/Real.log u) (𝓝[>] 0) (𝓝 t))
    (lower : ∀ a, 0<a → a<t → ∀ᶠ u in 𝓝[>] (0:ℝ), θ (ball x u)≤ENNReal.ofReal (u^a)) :
    Tendsto (fun u : ℝ => Real.log (θ (ball x u)).toReal/Real.log u) (𝓝[>] 0) (𝓝 t) := by
  have p (u) (hu : 0<u) := ENNReal.toReal_pos (pos u hu).ne' (measure_ne_top _ _)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨v,hv,vt⟩ := exists_between (max_lt ha tp)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,lower v ((le_max_right ..).trans_lt hv) vt] with u hu small
    have H := Real.log_le_log ((mul_pos cp (p u hu.1)).trans_le (dom u hu.1))
      (ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hu.1.le _) small)
    rw [Real.log_rpow hu.1] at H
    exact ((le_max_left ..).trans_lt hv).trans_le ((le_div_iff_of_neg (Real.log_neg hu.1 hu.2)).2 H)
  · intro a ha
    have adj : Tendsto (fun u : ℝ => Real.log c/Real.log u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero
    have plus := adj.add lim
    rw [zero_add] at plus
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,plus.eventually_lt_const ha] with u hu upper
    have H := Real.log_le_log (mul_pos cp (p u hu.1)) (dom u hu.1)
    rw [Real.log_mul cp.ne' (p u hu.1).ne'] at H
    rw [←add_div] at upper
    exact (show _/_ ≤ _/_ from by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right H (inv_nonpos.2 (Real.log_neg hu.1 hu.2).le)).trans_lt upper

end Takagi
