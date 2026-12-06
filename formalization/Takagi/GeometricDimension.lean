import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Interpolating a stationary geometric ball-mass rate to every radius.
The input uses closed balls, while the conclusion uses open balls. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

theorem dimension_of_geometric_rate {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (z : E) {R q L : ℝ} (hR : 0<R) (hq : 0<q) (h1 : q<1)
    (pos : ∀ n : ℕ, 0<μ (closedBall z (R*q^n)))
    (rate : Tendsto (fun n : ℕ => -Real.log (μ (closedBall z (R*q^n))).toReal / n) atTop (𝓝 L)) :
    Tendsto (fun r : ℝ => Real.log (μ (ball z r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 (L/(-Real.log q))) := by
  classical
  have bracket (r : ℝ) (hr : 0<r ∧ r≤R) : ∃ n : ℕ, R*q^(n+1)<r ∧ r≤R*q^n := by
    obtain ⟨n,lo,hi⟩ := exists_nat_pow_near_of_lt_one (div_pos hr.1 hR) ((div_le_one hR).2 hr.2) hq h1
    exact ⟨n,by linarith [(lt_div_iff₀ hR).1 lo],by linarith [(div_le_iff₀ hR).1 hi]⟩
  let k (r : ℝ) := if h : 0<r ∧ r≤R then Nat.find (bracket r h) else 0
  have ok : ∀ᶠ r : ℝ in 𝓝[>] 0, R*q^(k r+1)<r ∧ r≤R*q^(k r) := by
    filter_upwards [Ioc_mem_nhdsGT hR] with r hr
    have h : 0<r ∧ r≤R := hr
    simpa only [k,dif_pos h] using Nat.find_spec (bracket r hr)
  have deep : Tendsto k (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [ok,Ioo_mem_nhdsGT (mul_pos hR (pow_pos hq n))] with r bounds hr
    by_contra! h
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le h1.le (Nat.succ_le_of_lt h)) hR.le
    exact (not_lt_of_ge (H.trans bounds.1.le)) hr.2
  let A (n : ℕ) := -Real.log (μ (closedBall z (R*q^n))).toReal
  have scale : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have H := (tendsto_natCast_div_add_atTop (1:ℝ)).inv₀ (one_ne_zero : (1:ℝ)≠0)
    simpa [inv_div] using H
  have next : Tendsto (fun n : ℕ => A (n+1)/n) atTop (𝓝 L) := by
    have H := (rate.comp (tendsto_add_atTop_nat 1)).mul scale
    rw [mul_one] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change A (n+1)/(n+1:ℕ)*(((n+1:ℕ):ℝ)/n) = _
    push_cast; field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne',show (n:ℝ)+1≠0 by positivity]
  have mass : Tendsto (fun r : ℝ => -Real.log (μ (ball z r)).toReal/(k r:ℝ)) (𝓝[>] 0) (𝓝 L) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (rate.comp deep) (next.comp deep)
    · filter_upwards [ok] with r hr
      have into : ball z r ⊆ closedBall z (R*q^k r) := ball_subset_closedBall.trans (closedBall_subset_closedBall hr.2)
      have good := (pos (k r+1)).trans_le (measure_mono (closedBall_subset_ball hr.1))
      exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
        (ENNReal.toReal_pos good.ne' (measure_ne_top μ _)) (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono into)))) (Nat.cast_nonneg _)
    · filter_upwards [ok] with r hr
      exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
        (ENNReal.toReal_pos (pos _).ne' (measure_ne_top μ _))
        (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (closedBall_subset_ball hr.1))))) (Nat.cast_nonneg _)
  have constzero : Tendsto (fun n : ℕ => Real.log R / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have logScale (i : ℕ) : Tendsto (fun n : ℕ => Real.log (R*q^(n+i))/(n:ℝ)) atTop (𝓝 (Real.log q)) := by
    have z := (tendsto_const_nhds (x := (i:ℝ)*Real.log q)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have L' := (constzero.add_const (Real.log q)).add z
    simp only [zero_add,add_zero] at L'
    apply L'.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.log_mul hR.ne' (pow_pos hq _).ne',Real.log_pow]
    push_cast; field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']; ring
  have rad : Tendsto (fun r : ℝ => Real.log r / (k r:ℝ)) (𝓝[>] 0) (𝓝 (Real.log q)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((logScale 1).comp deep) ((logScale 0).comp deep)
    · filter_upwards [ok] with r hr
      exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hR (pow_pos hq _)) hr.1.le) (Nat.cast_nonneg _)
    · filter_upwards [ok,(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with r hr posr
      simpa using div_le_div_of_nonneg_right (Real.log_le_log posr hr.2) (Nat.cast_nonneg (k r) : (0:ℝ)≤k r)
  apply (mass.div rad.neg (neg_ne_zero.2 (Real.log_neg hq h1).ne)).congr'
  filter_upwards [deep.eventually (eventually_gt_atTop 0)] with r h
  have nz : (k r:ℝ)≠0 := by exact_mod_cast h.ne'
  by_cases lr : Real.log r=0
  · simp [lr]
  · field_simp [nz,lr]; ring

end Takagi
