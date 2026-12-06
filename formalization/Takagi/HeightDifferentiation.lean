import Takagi.StationaryInformation
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Differentiation compares an interval-conditioned height with the full
height window at the same sampled point. Rational radii supply measurable
tests without dropping any real radius. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ProbabilityTheory Topology

private theorem rational_window_iff (f : ℝ → ℝ≥0∞) (mono : Monotone f) {a : ℝ} (ha : 0≤a) :
    (∀ᶠ r : ℝ in 𝓝[>] 0, f r≤ENNReal.ofReal (r^a)) ↔
      ∃ n : ℕ, ∀ q : ℚ, 0<(q:ℝ) → (q:ℝ)<1/((n:ℝ)+1) → f q≤ENNReal.ofReal ((q:ℝ)^a) := by
  constructor
  · intro H
    obtain ⟨δ,p,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 H
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show (0:ℝ)<δ from p)
    exact ⟨n,fun q hq hq' => h ⟨hq,hq'.trans hn⟩⟩
  · rintro ⟨n,h⟩
    let δ : ℝ := 1/((n:ℝ)+1)
    filter_upwards [Ioo_mem_nhdsGT (show 0<δ by dsimp [δ]; positivity)] with r hr
    apply ge_of_tendsto (x := 𝓝[>] r) ((ENNReal.continuous_ofReal.comp
      (Real.continuous_rpow_const ha)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT hr.2] with s hsr
    obtain ⟨q,rq,qs⟩ := exists_rat_btwn hsr.1
    exact ((mono rq.le).trans (h q (hr.1.trans rq) (qs.trans hsr.2))).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hr.1.trans rq).le qs.le ha))

theorem measurable_window_test {X : Type*} [MeasurableSpace X] (f : ℝ → X → ℝ≥0∞)
    (mf : ∀ q : ℚ, Measurable (f q)) (mono : ∀ x, Monotone (fun r => f r x)) {a : ℝ} (ha : 0≤a) :
    MeasurableSet {x | ∀ᶠ r : ℝ in 𝓝[>] 0, f r x≤ENNReal.ofReal (r^a)} := by
  simp_rw [rational_window_iff _ (mono _) ha]
  simp only [setOf_exists,setOf_forall]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (mf q) measurable_const

/-- At almost every centre for the sampled measure the mass of any
second finite measure is at most a finite multiple of the sampled
closed-ball mass at every sufficiently small rational radius. -/
theorem sampled_height_mass_ratio {S : Type*} [MeasurableSpace S] (ν θ : Kernel S ℝ) [IsMarkovKernel ν]
    [IsFiniteKernel θ] (m : Measure S) [IsFiniteMeasure m] :
    ∀ᵐ v ∂m ⊗ₘ ν, ∃ k n : ℕ, ∀ q : ℚ, 0<(q:ℝ) → (q:ℝ)<1/((n:ℝ)+1) →
      θ v.1 (closedBall v.2 q) ≤ (k:ℝ≥0∞)*ν v.1 (closedBall v.2 q) := by
  let G (v : S × ℝ) := ∃ k n : ℕ, ∀ q : ℚ, 0<(q:ℝ) → (q:ℝ)<1/((n:ℝ)+1) →
      θ v.1 (closedBall v.2 q) ≤ (k:ℝ≥0∞)*ν v.1 (closedBall v.2 q)
  have mG : MeasurableSet {v | G v} := by
    simp only [G,setOf_exists,setOf_forall]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_ball_kernel θ _) (measurable_const.mul (measurable_ball_kernel ν _))
  apply Measure.ae_compProd_of_ae_ae mG
  apply Eventually.of_forall; intro s
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (θ s) (ν s),Measure.rnDeriv_lt_top (θ s) (ν s)] with x lim fin
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt fin.ne
  obtain ⟨δ,hδ,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (lim.eventually_lt_const hk)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show (0:ℝ)<δ from hδ)
  refine ⟨k,n,fun q hp hq => ?_⟩
  exact (ENNReal.div_le_iff_le_mul (Or.inr (by simp)) (Or.inl (measure_ne_top _ _))).1
    ((H (show (q:ℝ) ∈ Ioo 0 δ from ⟨hp,hq.trans hn⟩)).le)

private theorem open_power_of_dimension (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) {a t : ℝ}
    (lt : a<t) (lim : Tendsto (fun r : ℝ => Real.log (ν (ball x r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (ball x r)).toReal ≤ r^a := by
  filter_upwards [lim.eventually (eventually_gt_nhds lt),Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r H hr
  by_cases z : (ν (ball x r)).toReal=0
  · rw [z]; exact Real.rpow_nonneg hr.1.le _
  · apply (Real.log_le_log_iff (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm z)) (Real.rpow_pos_of_pos hr.1 _)).1
    rw [Real.log_rpow hr.1]
    exact ((lt_div_iff_of_neg (Real.log_neg hr.1 hr.2)).1 H).le

theorem height_power_of_comparison (ν θ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure θ] (x : ℝ)
    {t : ℝ} (lim : Tendsto (fun r : ℝ => Real.log (ν (ball x r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t))
    (bound : ∃ k n : ℕ, ∀ q : ℚ, 0<(q:ℝ) → (q:ℝ)<1/((n:ℝ)+1) →
      θ (closedBall x q)≤(k:ℝ≥0∞)*ν (closedBall x q)) {a : ℝ} (ha : 0<a) (ht : a<t) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, θ (closedBall x r)≤ENNReal.ofReal (r^a) := by
  obtain ⟨k,n,H⟩ := bound
  obtain ⟨v,av,vt⟩ := exists_between ht
  have two : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have h : Continuous (fun r : ℝ => 2*r) := continuous_const.mul continuous_id
      simpa using (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hr
      exact mul_pos (by norm_num : (0:ℝ)<2) hr
  have cost : Tendsto (fun r : ℝ => ((k:ℝ)*2^v)*r^(v-a)) (𝓝[>] 0) (𝓝 0) := by
    have H := (Real.continuous_rpow_const (sub_nonneg.2 av.le)).continuousAt (x := (0:ℝ))
    simpa [Real.zero_rpow (sub_pos.2 av).ne'] using
      (H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).const_mul ((k:ℝ)*2^v)
  have ev := (two.eventually (open_power_of_dimension ν x vt lim)).and (cost.eventually_lt_const zero_lt_one)
  obtain ⟨δ,hδ,F⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (lt_min hδ (by positivity : 0<1/((n:ℝ)+1)))
  apply (rational_window_iff _ (fun r s h => measure_mono (closedBall_subset_closedBall h)) ha.le).2
  refine ⟨m,fun q hp hq => ?_⟩
  have small := hq.trans hm
  obtain ⟨step,c⟩ := F (show (q:ℝ) ∈ Ioo 0 δ from ⟨hp,small.trans_le (min_le_left ..)⟩)
  have vv := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (closedBall_subset_ball (by linarith : (q:ℝ)<2*q)) : ν (closedBall x q)≤_)).trans step
  have Θ := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) (H q hp (small.trans_le (min_le_right ..)))
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at Θ
  have factor : ((k:ℝ)*2^v)*(q:ℝ)^(v-a)*(q:ℝ)^a=(k:ℝ)*(2*(q:ℝ))^v := by
    rw [mul_assoc ((k:ℝ)*2^v),←Real.rpow_add hp,sub_add_cancel,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hp.le]; ring
  rw [←ENNReal.ofReal_toReal (measure_ne_top θ _)]
  apply ENNReal.ofReal_le_ofReal
  exact (Θ.trans (mul_le_mul_of_nonneg_left vv (Nat.cast_nonneg k))).trans
    (factor ▸ (mul_le_of_le_one_left (Real.rpow_nonneg hp.le a) c.le))

end Takagi
