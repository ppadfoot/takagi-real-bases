import Takagi.ProjectionAverage

/-! Continuous projected information tests compare two adjacent dyadic
radii. This permits testing the actual marked weak limit at fixed slopes,
including directions whose projected measures have atoms. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem varying_law_integral {Z : Type*} [TopologicalSpace Z] (f : C(Z × ObservationCube 2, ℝ))
    {m : Z → PlanarLaw} (hm : Continuous m) : Continuous (fun z => ∫ y, f (z,y) ∂(m z).val) := by
  apply continuous_iff_continuousAt.2; intro z
  let g := f.curry
  have fixed := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact (g z))).comp hm).continuousAt (x := z)
  have var := tendsto_iff_dist_tendsto_zero.1 (g.continuous.continuousAt (x := z))
  have sys := tendsto_iff_dist_tendsto_zero.1 fixed
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall (fun u : Z => ?_)) (by simpa using var.add sys)
  calc
    _ ≤ dist (∫ y, (g u) y ∂(m u).val) (∫ y, (g z) y ∂(m u).val) +
        dist (∫ y, (g z) y ∂(m u).val) (∫ y, (g z) y ∂(m z).val) := dist_triangle _ _ _
    _ ≤ _ := add_le_add_right ((test_integral_lipschitz (m u).val).dist_le_mul (g u) (g z) |>.trans_eq (by simp)) _

private def bump (r : ℝ) (x y : ℝ) := min 1 (max 0 (2-dist y x/r))

private theorem bump_cont (r : ℝ) : Continuous (fun p : ℝ × ℝ => bump r p.1 p.2) := by unfold bump; fun_prop

private def innerMass (a r : ℝ) (p : PlanarPair) := ∫ y, bump r (scalarProjection a p.2) (scalarProjection a y) ∂p.1.val

private theorem innerMass_cont (a r : ℝ) : Continuous (innerMass a r) := by
  have c : Continuous (scalarProjection a) := by unfold scalarProjection; fun_prop
  exact varying_law_integral ⟨_,(bump_cont r).comp ((c.comp (continuous_snd.comp continuous_fst)).prodMk (c.comp continuous_snd))⟩ continuous_fst

def smoothProjectionScore (a r : ℝ) (η : PlanarLaw) := ∫ x, -Real.log (max r (innerMass a r (η,x))) ∂η.val

theorem smoothProjectionScore_continuous (a : ℝ) {r : ℝ} (hr : 0<r) : Continuous (smoothProjectionScore a r) := by
  let f : C(PlanarPair,ℝ) := ⟨_,((continuous_const.max (innerMass_cont a r)).log (fun p => (lt_of_lt_of_le hr (le_max_left ..)).ne')).neg⟩
  exact varying_law_integral f (m := id) continuous_id

/-- The direction and the law may vary together at every positive radius. -/
theorem continuous_smoothProjectionScore {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : ℝ × PlanarLaw => smoothProjectionScore p.1 r p.2) := by
  let Z := (ℝ × PlanarLaw) × ObservationCube 2
  have c : Continuous (fun p : ℝ × ObservationCube 2 => scalarProjection p.1 p.2) := by
    unfold scalarProjection
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x => (Real.sqrt_pos.2 (by positivity)).ne')
  have ih : Continuous (fun p : Z => innerMass p.1.1 r (p.1.2,p.2)) := by
    let f : C(Z × ObservationCube 2, ℝ) := ⟨_,(bump_cont r).comp
      ((c.comp (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))).prodMk
       (c.comp (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk continuous_snd)))⟩
    exact varying_law_integral f (continuous_snd.comp continuous_fst)
  let f : C(Z,ℝ) := ⟨_,((continuous_const.max ih).log (fun _ => (hr.trans_le (le_max_left ..)).ne')).neg⟩
  exact varying_law_integral f continuous_snd

private theorem mass_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] {r : ℝ} (hr : 0<r) (x : ℝ) :
    ν.real (ball x r) ≤ ∫ y, bump r x y ∂ν ∧ (∫ y, bump r x y ∂ν) ≤ ν.real (ball x (2*r)) := by
  have nn y : 0≤bump r x y := le_min zero_le_one (le_max_left ..)
  have it : Integrable (bump r x) ν :=
    (integrable_const 1).mono' ((bump_cont r).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (nn y)]; exact min_le_left ..)
  have I (u : ℝ) : (∫ y, (ball x u).indicator (fun _ => (1:ℝ)) y ∂ν)=ν.real (ball x u) := by
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]
  rw [←I,←I]
  constructor
  · apply integral_mono ((integrable_const _).indicator measurableSet_ball) it; intro y
    by_cases h : y∈ball x r
    · rw [indicator_of_mem h]; apply le_min le_rfl
      have := (div_lt_one hr).2 (mem_ball.1 h); exact (by linarith : 1≤2-dist y x/r).trans (le_max_right ..)
    · rw [indicator_of_not_mem h]; exact nn _
  · apply integral_mono it ((integrable_const _).indicator measurableSet_ball); intro y
    by_cases h : y∈ball x (2*r)
    · rw [indicator_of_mem h]; exact min_le_left ..
    · rw [indicator_of_not_mem h]; apply min_le_of_right_le; apply max_le le_rfl
      exact sub_nonpos.mpr ((le_div_iff₀ hr).2 (le_of_not_gt (fun e => h (mem_ball.2 e))))

private theorem smooth_scalar (η : PlanarLaw) (a r : ℝ) :
    let ν := projectionKernel (a,η)
    smoothProjectionScore a r η = ∫ x, -Real.log (max r (∫ y, bump r x y ∂ν)) ∂ν := by
  intro ν
  have pi : Measurable (scalarProjection a) := measurable_scalarProjection.comp (measurable_const.prodMk (measurable_id (α := ObservationCube 2)))
  have bm := (bump_cont r).measurable
  have mm : Measurable (fun x => ∫ y, bump r x y ∂ν) := bm.stronglyMeasurable.integral_prod_right'.measurable
  have m : Measurable (fun x => -Real.log (max r (∫ y, bump r x y ∂ν))) := (Real.measurable_log.comp (measurable_const.max mm)).neg
  change _ = ∫ x, -Real.log (max r (∫ y, bump r x y ∂ν)) ∂η.val.map (scalarProjection a)
  rw [integral_map pi.aemeasurable m.aestronglyMeasurable]
  apply integral_congr_ae; apply Eventually.of_forall; intro x
  have e := integral_map (μ := η.val) pi.aemeasurable (f := bump r (scalarProjection a x))
    ((bm.comp measurable_prodMk_left).aestronglyMeasurable)
  change -Real.log (max r _) = -Real.log (max r (∫ y, bump r (scalarProjection a x) y ∂η.val.map (scalarProjection a)))
  rw [e]; rfl

/-- At each probability, the continuous test at r lies between the
clipped projected informations in nats at radii 2r and r. -/
theorem smoothProjectionScore_sandwich (η : PlanarLaw) (a : ℝ) {r : ℝ} (hr : 0<r) (small : 2*r≤1) :
    let ν := projectionKernel (a,η)
    (∫ y, clippedBallInfo ν (2*r) y ∂ν) ≤ smoothProjectionScore a r η ∧
    smoothProjectionScore a r η ≤ ∫ y, clippedBallInfo ν r y ∂ν := by
  intro ν
  rw [smooth_scalar]
  let F (x : ℝ) := -Real.log (max r (∫ y, bump r x y ∂ν))
  have m : Measurable F := (Real.measurable_log.comp
    (measurable_const.max (bump_cont r).measurable.stronglyMeasurable.integral_prod_right'.measurable)).neg
  have bounds x : 0≤F x ∧ F x≤ -Real.log r := by
    have B := mass_bounds ν hr x
    have pos := hr.trans_le (le_max_left r (∫ y, bump r x y ∂ν))
    exact ⟨neg_nonneg.2 (Real.log_nonpos pos.le (max_le (by linarith) (B.2.trans ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)))),
      neg_le_neg (Real.log_le_log hr (le_max_left ..))⟩
  have it : Integrable F ν := (integrable_const (-Real.log r)).mono' m.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (bounds x).1] using (bounds x).2))
  constructor
  · apply integral_mono_ae (clippedBallInfo_integrable ν (by positivity) small) it
    filter_upwards [ae_positive_balls ν] with x hx
    have B := mass_bounds ν hr x
    by_cases h : r ≤ ∫ y, bump r x y ∂ν
    · exact (min_le_right ..).trans (by dsimp [F]; rw [max_eq_right h]; exact neg_le_neg (Real.log_le_log (hr.trans_le h) B.2))
    · exact (min_le_left ..).trans (by dsimp [F]; rw [max_eq_left (le_of_not_ge h)]; exact neg_le_neg (Real.log_le_log hr (by linarith)))
  · apply integral_mono_ae it (clippedBallInfo_integrable ν hr (by linarith))
    filter_upwards [ae_positive_balls ν] with x hx
    exact le_min (bounds x).2 (neg_le_neg (Real.log_le_log (ENNReal.toReal_pos (hx r hr).ne' (measure_ne_top _ _))
      ((mass_bounds ν hr x).1.trans (le_max_right ..))))

def depthCost (n : ℕ) := -Real.log (((2:ℝ)⁻¹)^(n+1))

theorem projected_nats (n : ℕ) (a : ℝ) (η : PlanarLaw) :
    projectedInformation n a η * depthCost n =
    ∫ y, clippedBallInfo (projectionKernel (a,η)) (((2:ℝ)⁻¹)^(n+1)) y ∂projectionKernel (a,η) := by
  have pos : 0<depthCost n := neg_pos.mpr (Real.log_neg (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))
  unfold projectedInformation; rw [integral_div]; exact div_mul_cancel₀ _ pos.ne'

private theorem projected_integrable (a : ℝ) {X : Type*} [MeasurableSpace X] (ξ : Measure X) [IsFiniteMeasure ξ] {v : X → PlanarLaw} (mv : Measurable v) (j : ℕ) :
      Integrable (fun x => projectedInformation j a (v x)*depthCost j) ξ := by
    apply Integrable.mul_const
    apply (integrable_const (1:ℝ)).mono' ((measurable_projectedInformation j).comp (measurable_const.prodMk mv)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      have h := projectedInformation_bounds j a (v x)
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

private theorem projection_test_integrable (f : PlanarPair →ᵇ ℝ) {X : Type*} [MeasurableSpace X] (ξ : Measure X) [IsFiniteMeasure ξ] {v : X → PlanarPair} (mv : Measurable v) :
      Integrable (fun x => f (v x)) ξ :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp mv).aestronglyMeasurable (Eventually.of_forall fun x => f.norm_coe_le_norm _)

/-- Transfer a finite projection bound to the very same marked limit on
any measurable mark event. Only one dyadic level is lost. No continuity
of the unsmoothed ball mass at its boundary is assumed. -/
theorem MarkedSampleLimit.projected_upper {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Y : ℕ → Ω → PlanarPair} (my : ∀ n, Measurable (Y n)) {k : ℕ → ℕ} {Q : Kernel Z PlanarPair} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Y k Q) {E : Set Z} (me : MeasurableSet E) (a : ℝ) (l : ℕ) {B : ℝ}
    (upper : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      (∫ x in z ⁻¹' E, projectedInformation (l+1) a (Y (k n) x).1 * (-Real.log (((2:ℝ)⁻¹)^(l+2))) ∂μ)≤B+ε) :
    (∫ p in Prod.fst ⁻¹' E, projectedInformation l a p.2.1 * (-Real.log (((2:ℝ)⁻¹)^(l+1))) ∂(μ.map z ⊗ₘ Q))≤B := by
  let r := ((2:ℝ)⁻¹)^(l+2)
  have rp : 0<r := by positivity
  have half : 2*r=((2:ℝ)⁻¹)^(l+1) := by dsimp [r]; rw [pow_succ]; ring
  have small : 2*r≤1 := half ▸ pow_le_one₀ (by norm_num) (by norm_num)
  let f : PlanarPair →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨_,(smoothProjectionScore_continuous a rp).comp continuous_fst⟩
  have bound (p : PlanarPair) :
      projectedInformation l a p.1*depthCost l≤f p ∧ f p≤projectedInformation (l+1) a p.1*depthCost (l+1) := by
    rw [projected_nats,projected_nats]; simpa only [half] using smoothProjectionScore_sandwich p.1 a rp small
  have conv := lim.map_event μ mz my measurable_id (ae_of_all _ fun _ => ae_of_all _ fun _ => continuousAt_id) me f
  let A := (μ.map z ⊗ₘ Q).restrict (Prod.fst ⁻¹' E)
  letI : IsProbabilityMeasure (μ.map z) := isProbabilityMeasure_map mz.aemeasurable
  have low := integral_mono (projected_integrable a A (v := fun p : Z × PlanarPair => p.2.1) measurable_snd.fst l) (projection_test_integrable f A (v := Prod.snd) measurable_snd) (fun p => (bound p.2).1)
  apply low.trans
  apply le_of_forall_pos_le_add; intro ε ep
  apply le_of_tendsto conv
  filter_upwards [upper ε ep] with n hn
  exact (integral_mono (projection_test_integrable f _ (my (k n))) (projected_integrable a _ (my (k n)).fst (l+1)) (fun x => (bound (Y (k n) x)).2)).trans hn

end Takagi
