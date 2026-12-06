import Takagi.PhaseHeightDimension

/-! A planar probability reconstructed from two scalar observations.
The two observations of a sampled point need not be independent.
The independent product is an auxiliary measure for differentiation. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

private theorem scale_to_zero {c : ℝ} (hc : 0<c) :
    Tendsto (fun r : ℝ => c*r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have H : Continuous (fun r : ℝ => c*r) := continuous_const.mul continuous_id
    simpa using (H.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hr
    exact mul_pos hc hr

private theorem scalar_mass_below (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) {a t : ℝ}
    (ht : t<a) (pos : ∀ r>0, 0<ν (ball x r))
    (lim : Tendsto (fun r : ℝ => Real.log (ν (ball x r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r^a ≤ (ν (ball x r)).toReal := by
  filter_upwards [lim.eventually_lt_const ht,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r H hr
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hr.1 _) (ENNReal.toReal_pos (pos _ hr.1).ne' (measure_ne_top _ _))).1
  rw [Real.log_rpow hr.1]
  exact ((div_lt_iff_of_neg (Real.log_neg hr.1 hr.2)).1 H).le

theorem upper_mass_of_lower_local (μ : Measure ℂ) (z : ℂ) {d s : ℝ}
    (localBound : ∀ s : ℝ, s<d → ∀ᶠ r : ℝ in 𝓝[>] 0, s ≤ Real.log (μ (ball z r)).toReal/Real.log r)
    (hs : s<d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (ball z r)).toReal≤r^s := by
  filter_upwards [localBound s hs,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r H hr
  by_cases zero : (μ (ball z r)).toReal=0
  · rw [zero]; exact Real.rpow_nonneg hr.1.le _
  · apply (Real.log_le_log_iff (ENNReal.toReal_nonneg.lt_of_ne' zero) (Real.rpow_pos_of_pos hr.1 _)).1
    rw [Real.log_rpow hr.1]
    exact (le_div_iff_of_neg (Real.log_neg hr.1 hr.2)).1 H

/-- At almost every centre for μ, any representation of the point by two
typical scalar coordinates through the fixed Lipschitz reconstruction gives
d ≤ 2t. This also applies when μ is singular to the image of the product. -/
theorem two_projection_bound (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ν η : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {K : ℝ≥0} {F : ℝ × ℝ → ℂ} (lip : LipschitzWith K F) :
    ∀ᵐ z ∂μ, ∀ (u v t d : ℝ), F (u,v)=z →
      (∀ r>0, 0<ν (ball u r)) → (∀ r>0, 0<η (ball v r)) →
      Tendsto (fun r : ℝ => Real.log (ν (ball u r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t) →
      Tendsto (fun r : ℝ => Real.log (η (ball v r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t) →
      (∀ s : ℝ, s<d → ∀ᶠ r : ℝ in 𝓝[>] 0, s≤Real.log (μ (ball z r)).toReal/Real.log r) → d≤2*t := by
  let θ := (ν.prod η).map F
  haveI : IsProbabilityMeasure θ := isProbabilityMeasure_map lip.continuous.measurable.aemeasurable
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv θ μ,Measure.rnDeriv_lt_top θ μ] with z ratio fin
  intro u v t d val pu pv lu lv lower
  by_contra! h
  let a := (t+d/2)/2
  have ta : t<a := by dsimp [a]; linarith
  obtain ⟨s,as',sd⟩ := exists_between (show 2*a<d by dsimp [a]; linarith)
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt fin.ne
  let c : ℝ := K+1
  have cp : 0<c := by dsimp [c]; positivity
  have c2 : 0<2*c := mul_pos (by norm_num) cp
  have comp : ∀ᶠ R : ℝ in 𝓝[>] 0, (θ (closedBall z R)).toReal≤(k:ℝ)*(μ (closedBall z R)).toReal := by
    filter_upwards [ratio.eventually_lt_const hk] with R H
    have H' := (ENNReal.div_le_iff_le_mul (Or.inr (by simp)) (Or.inl (measure_ne_top μ _))).1 H.le
    simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top μ _)) H'
  have cost : Tendsto (fun r : ℝ => ((k:ℝ)*(2*c)^s)*r^(s-2*a)) (𝓝[>] 0) (𝓝 0) := by
    have L := (Real.continuous_rpow_const (sub_nonneg.2 as'.le)).continuousAt (x := (0:ℝ))
    simpa [Real.zero_rpow (sub_pos.2 as').ne'] using
      (L.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).const_mul ((k:ℝ)*(2*c)^s)
  obtain ⟨r,hu,hv,comp',small,cheap,hr⟩ := ((scalar_mass_below ν u ta pu lu).and
    ((scalar_mass_below η v ta pv lv).and (((scale_to_zero cp).eventually comp).and
    (((scale_to_zero c2).eventually (upper_mass_of_lower_local μ z lower sd)).and
    ((cost.eventually_lt_const zero_lt_one).and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)))))).exists
  have rp : 0<r := hr
  have sub : ball u r ×ˢ ball v r ⊆ F ⁻¹' closedBall z (c*r) := by
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    rw [Set.mem_preimage,mem_closedBall,←val]
    apply (lip.dist_le_mul (i,j) (u,v)).trans
    have hh : dist (i,j) (u,v) ≤ r := max_le (mem_ball.1 hi).le (mem_ball.1 hj).le
    exact (mul_le_mul_of_nonneg_left hh K.2).trans (mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) rp.le)
  have inc : ν (ball u r)*η (ball v r) ≤ θ (closedBall z (c*r)) := by
    change _≤((ν.prod η).map F) _
    rw [Measure.map_apply lip.continuous.measurable measurableSet_closedBall,←Measure.prod_prod]
    exact measure_mono sub
  have prod := ENNReal.toReal_mono (measure_ne_top θ _) inc
  rw [ENNReal.toReal_mul] at prod
  have big := (mul_le_mul hu hv (Real.rpow_nonneg rp.le _) ENNReal.toReal_nonneg).trans (prod.trans comp')
  have incball : closedBall z (c*r) ⊆ ball z ((2*c)*r) :=
    closedBall_subset_ball (by nlinarith [mul_pos cp rp])
  have final := big.trans (mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono incball)).trans small) (Nat.cast_nonneg k))
  have eq : r^a*r^a=r^(2*a) := by rw [←Real.rpow_add rp]; congr 1; ring
  rw [eq,Real.mul_rpow c2.le rp.le] at final
  have split : r^s=r^(s-2*a)*r^(2*a) := by rw [←Real.rpow_add rp,sub_add_cancel]
  rw [split] at final
  have impossible := mul_lt_mul_of_pos_right cheap (Real.rpow_pos_of_pos rp (2*a))
  linarith only [show r^(2*a) ≤ (((k:ℝ)*(2*c)^s)*r^(s-2*a))*r^(2*a) by simpa only [mul_assoc] using final,
    show (((k:ℝ)*(2*c)^s)*r^(s-2*a))*r^(2*a)<r^(2*a) by simpa only [one_mul] using impossible]

end Takagi
