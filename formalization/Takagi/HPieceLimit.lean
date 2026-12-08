import Takagi.HPieceWindow

/-! # Countable affine pieces in any dimension

Continuous projection tests compare two adjacent dyadic radii, so finite
window bounds pass to marked CP limits for directions selected measurably
by the mark. Revealing a countable piece label of the sampled center costs
asymptotically nothing in mean. Together with the recorded-direction window
bound this gives the projected entropy estimate of Lemma 3.1 for an
affine-piece model on the very same marked limit of the unrestricted cells. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology InnerProductSpace BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb weakLawNonempty

variable {a : ℕ}

local instance hTestMeas (Y : Type*) [MetricSpace Y] : MeasurableSpace C(Y,ℝ) := borel _
local instance hTestBorel (Y : Type*) [MetricSpace Y] : BorelSpace C(Y,ℝ) := ⟨rfl⟩

theorem h_varying_law_integral {d : ℕ} {Z : Type*} [TopologicalSpace Z] (f : C(Z × ObservationCube d, ℝ))
    {m : Z → ProbabilityMeasure (ObservationCube d)} (hm : Continuous m) :
    Continuous (fun z => ∫ y, f (z, y) ∂(m z).val) := by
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

/-- A Lipschitz bump of radius `r` and `2r`. -/
def hBump (r : ℝ) (x y : ℝ) := min 1 (max 0 (2 - dist y x / r))

theorem hBump_cont (r : ℝ) : Continuous (fun p : ℝ × ℝ => hBump r p.1 p.2) := by unfold hBump; fun_prop

theorem continuous_hScalarProjection :
    Continuous (fun p : HSpace a × ObservationCube (a+1) => hScalarProjection p.1 p.2) := by
  unfold hScalarProjection
  have hc : Continuous (cubeH (a := a)) := by
    unfold cubeH toH
    exact (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply _))
  have hv : Continuous (cubeV (a := a)) := continuous_subtype_val.comp (continuous_apply _)
  refine Continuous.div ?_ (by fun_prop) (fun x => (Real.sqrt_pos.2 (by positivity)).ne')
  exact (continuous_inner.comp (continuous_fst.prodMk (hc.comp continuous_snd))).add (hv.comp continuous_snd)

def hInnerMass (θ : HSpace a) (r : ℝ) (p : HPair a) :=
  ∫ y, hBump r (hScalarProjection θ p.2) (hScalarProjection θ y) ∂p.1.val

/-- Smooth projected score of a law in a direction. -/
def hSmoothProjectionScore (θ : HSpace a) (r : ℝ) (η : HLaw a) :=
  ∫ x, -Real.log (max r (hInnerMass θ r (η, x))) ∂η.val

/-- The direction and the law may vary together at every positive radius. -/
theorem continuous_hSmoothProjectionScore {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : HSpace a × HLaw a => hSmoothProjectionScore p.1 r p.2) := by
  let Z := (HSpace a × HLaw a) × ObservationCube (a+1)
  have c := continuous_hScalarProjection (a := a)
  have ih : Continuous (fun p : Z => hInnerMass p.1.1 r (p.1.2, p.2)) := by
    let f : C(Z × ObservationCube (a+1), ℝ) := ⟨_, (hBump_cont r).comp
      ((c.comp (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
          (continuous_snd.comp continuous_fst))).prodMk
       (c.comp (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk continuous_snd)))⟩
    exact h_varying_law_integral f (continuous_snd.comp continuous_fst)
  let f : C(Z, ℝ) := ⟨_, ((continuous_const.max ih).log (fun _ => (hr.trans_le (le_max_left ..)).ne')).neg⟩
  exact h_varying_law_integral f continuous_snd

private theorem h_mass_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ν.real (ball x r) ≤ ∫ y, hBump r x y ∂ν ∧ (∫ y, hBump r x y ∂ν) ≤ ν.real (ball x (2*r)) := by
  have nn y : 0 ≤ hBump r x y := le_min zero_le_one (le_max_left ..)
  have it : Integrable (hBump r x) ν :=
    (integrable_const 1).mono' ((hBump_cont r).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (nn y)]; exact min_le_left ..)
  have I (u : ℝ) : (∫ y, (ball x u).indicator (fun _ => (1:ℝ)) y ∂ν) = ν.real (ball x u) := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
  rw [← I, ← I]
  constructor
  · apply integral_mono ((integrable_const _).indicator measurableSet_ball) it; intro y
    by_cases h : y ∈ ball x r
    · rw [indicator_of_mem h]; apply le_min le_rfl
      have := (div_lt_one hr).2 (mem_ball.1 h); exact (by linarith : 1 ≤ 2 - dist y x / r).trans (le_max_right ..)
    · rw [indicator_of_not_mem h]; exact nn _
  · apply integral_mono it ((integrable_const _).indicator measurableSet_ball); intro y
    by_cases h : y ∈ ball x (2*r)
    · rw [indicator_of_mem h]; exact min_le_left ..
    · rw [indicator_of_not_mem h]; apply min_le_of_right_le; apply max_le le_rfl
      exact sub_nonpos.mpr ((le_div_iff₀ hr).2 (le_of_not_gt (fun e => h (mem_ball.2 e))))

theorem hProjectionKernel_apply (θ : HSpace a) (η : HLaw a) :
    hProjectionKernel (θ, η) = η.val.map (hScalarProjection θ) := rfl

private theorem h_smooth_scalar (η : HLaw a) (θ : HSpace a) (r : ℝ) :
    let ν := hProjectionKernel (θ, η)
    hSmoothProjectionScore θ r η = ∫ x, -Real.log (max r (∫ y, hBump r x y ∂ν)) ∂ν := by
  intro ν
  have pi : Measurable (hScalarProjection θ) := measurable_hScalarProjection_gen measurable_const measurable_id
  have bm := (hBump_cont r).measurable
  have mm : Measurable (fun x => ∫ y, hBump r x y ∂ν) := bm.stronglyMeasurable.integral_prod_right'.measurable
  have m : Measurable (fun x => -Real.log (max r (∫ y, hBump r x y ∂ν))) :=
    (Real.measurable_log.comp (measurable_const.max mm)).neg
  change _ = ∫ x, -Real.log (max r (∫ y, hBump r x y ∂ν)) ∂η.val.map (hScalarProjection θ)
  rw [integral_map pi.aemeasurable m.aestronglyMeasurable]
  apply integral_congr_ae; apply Eventually.of_forall; intro x
  have e := integral_map (μ := η.val) pi.aemeasurable (f := hBump r (hScalarProjection θ x))
    ((bm.comp measurable_prodMk_left).aestronglyMeasurable)
  change -Real.log (max r _) =
    -Real.log (max r (∫ y, hBump r (hScalarProjection θ x) y ∂η.val.map (hScalarProjection θ)))
  rw [e]; rfl

/-- At each probability, the continuous test at r lies between the
clipped projected informations in nats at radii 2r and r. -/
theorem hSmoothProjectionScore_sandwich (η : HLaw a) (θ : HSpace a) {r : ℝ} (hr : 0 < r) (small : 2*r ≤ 1) :
    let ν := hProjectionKernel (θ, η)
    (∫ y, clippedBallInfo ν (2*r) y ∂ν) ≤ hSmoothProjectionScore θ r η ∧
    hSmoothProjectionScore θ r η ≤ ∫ y, clippedBallInfo ν r y ∂ν := by
  intro ν
  rw [h_smooth_scalar]
  let F (x : ℝ) := -Real.log (max r (∫ y, hBump r x y ∂ν))
  have m : Measurable F := (Real.measurable_log.comp
    (measurable_const.max (hBump_cont r).measurable.stronglyMeasurable.integral_prod_right'.measurable)).neg
  have bounds x : 0 ≤ F x ∧ F x ≤ -Real.log r := by
    have B := h_mass_bounds ν hr x
    have pos := hr.trans_le (le_max_left r (∫ y, hBump r x y ∂ν))
    exact ⟨neg_nonneg.2 (Real.log_nonpos pos.le (max_le (by linarith)
      (B.2.trans ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)))),
      neg_le_neg (Real.log_le_log hr (le_max_left ..))⟩
  have it : Integrable F ν := (integrable_const (-Real.log r)).mono' m.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (bounds x).1] using (bounds x).2))
  constructor
  · apply integral_mono_ae (clippedBallInfo_integrable ν (by positivity) small) it
    filter_upwards [ae_positive_balls ν] with x hx
    have B := h_mass_bounds ν hr x
    by_cases h : r ≤ ∫ y, hBump r x y ∂ν
    · exact (min_le_right ..).trans (by
        dsimp [F]; rw [max_eq_right h]; exact neg_le_neg (Real.log_le_log (hr.trans_le h) B.2))
    · exact (min_le_left ..).trans (by
        dsimp [F]; rw [max_eq_left (le_of_not_ge h)]; exact neg_le_neg (Real.log_le_log hr (by linarith)))
  · apply integral_mono_ae it (clippedBallInfo_integrable ν hr (by linarith))
    filter_upwards [ae_positive_balls ν] with x hx
    exact le_min (bounds x).2 (neg_le_neg (Real.log_le_log (ENNReal.toReal_pos (hx r hr).ne' (measure_ne_top _ _))
      ((h_mass_bounds ν hr x).1.trans (le_max_right ..))))

theorem h_projected_nats (n : ℕ) (θ : HSpace a) (η : HLaw a) :
    hProjectedInformation n θ η * depthCost n =
    ∫ y, clippedBallInfo (hProjectionKernel (θ, η)) (((2:ℝ)⁻¹) ^ (n+1)) y ∂hProjectionKernel (θ, η) := by
  have pos : 0 < depthCost n := neg_pos.mpr (Real.log_neg (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))
  unfold hProjectedInformation; rw [integral_div]; exact div_mul_cancel₀ _ pos.ne'

private theorem hVariableInfoIntegrable {X : Type*} [MeasurableSpace X] (ξ : Measure X) [IsFiniteMeasure ξ]
    {θ : X → HSpace a} (mθ : Measurable θ) {v : X → HLaw a} (mv : Measurable v) (j : ℕ) :
    Integrable (fun x => hProjectedInformation j (θ x) (v x) * depthCost j) ξ := by
  apply Integrable.mul_const
  apply (integrable_const (1:ℝ)).mono' (measurable_hProjectedInformation_gen j mθ mv).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    have h := hProjectedInformation_bounds j (θ x) (v x)
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

private lemma h_testIntegr {Z Y : Type*} [MeasurableSpace Z] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {m : Measure Z} {X : Type*} [MeasurableSpace X] {ν : Measure X} {v : X → Y} {u : X → Z}
    (pa : MeasurePreserving u ν m) (mv : Measurable v) {F : Z → Y → ℝ}
    (mF : Measurable (fun p : Z × Y => F p.1 p.2)) {C : ℝ} (bd : ∀ z y, ‖F z y‖ ≤ C) [IsFiniteMeasure ν] :
    Integrable (fun x => F (u x) (v x)) ν :=
  (integrable_const C).mono' (mF.comp (pa.measurable.prodMk mv)).aestronglyMeasurable
    (Eventually.of_forall fun x => bd _ _)

/-- Upper bounds for finite cells pass to the identical marked limit for a
measurable direction selected by each mark, at a cost of one level. -/
theorem MarkedSampleLimit.h_variable_projected_upper {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Y : ℕ → Ω → HPair a} (my : ∀ n, Measurable (Y n)) {k : ℕ → ℕ} {Q : Kernel Z (HPair a)} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Y k Q) {θ : Z → HSpace a} (mθ : Measurable θ) (l : ℕ) {B : ℝ}
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ x, hProjectedInformation (l+1) (θ (z x)) (Y (k n) x).1 * depthCost (l+1) ∂μ) ≤ B + ε) :
    (∫ p, hProjectedInformation l (θ p.1) p.2.1 * depthCost l ∂(μ.map z ⊗ₘ Q)) ≤ B := by
  let r := ((2:ℝ)⁻¹) ^ (l+2)
  have rp : 0 < r := by positivity
  have half : 2*r = ((2:ℝ)⁻¹) ^ (l+1) := by dsimp [r]; rw [pow_succ]; ring
  have small : 2*r ≤ 1 := half ▸ pow_le_one₀ (by norm_num) (by norm_num)
  let f : C(HSpace a × HPair a, ℝ) := ⟨_, (continuous_hSmoothProjectionScore rp).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))⟩
  let F (u : Z) := f.curry (θ u)
  have mf : Measurable F := f.curry.continuous.measurable.comp mθ
  have bnd (u : Z) (p : HPair a) :
      hProjectedInformation l (θ u) p.1 * depthCost l ≤ F u p ∧
        F u p ≤ hProjectedInformation (l+1) (θ u) p.1 * depthCost (l+1) := by
    rw [h_projected_nats, h_projected_nats]
    simpa only [half] using hSmoothProjectionScore_sandwich p.1 (θ u) rp small
  have nn (j : ℕ) : 0 ≤ depthCost j :=
    neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  letI : IsProbabilityMeasure (μ.map z) := isProbabilityMeasure_map mz.aemeasurable
  have intF : Integrable F (μ.map z) := (integrable_const (depthCost (l+1))).mono' mf.aestronglyMeasurable
    (Eventually.of_forall fun u => (ContinuousMap.norm_le _ (nn _)).2 fun p => by
      have low := (mul_nonneg (hProjectedInformation_bounds l (θ u) p.1).1 (nn l)).trans (bnd u p).1
      rw [Real.norm_eq_abs, abs_of_nonneg low]
      exact (bnd u p).2.trans (mul_le_of_le_one_left (nn _) (hProjectedInformation_bounds _ _ _).2))
  have pz : MeasurePreserving z μ (μ.map z) := ⟨mz, rfl⟩
  have p1 : MeasurePreserving (Prod.fst : Z × HPair a → Z) (μ.map z ⊗ₘ Q) (μ.map z) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have mF2 : Measurable (fun p : Z × HPair a => F p.1 p.2) :=
    f.continuous.measurable.comp ((mθ.comp measurable_fst).prodMk measurable_snd)
  have Fb (u : Z) (p : HPair a) : ‖F u p‖ ≤ depthCost (l+1) := by
    have low := (mul_nonneg (hProjectedInformation_bounds l (θ u) p.1).1 (nn l)).trans (bnd u p).1
    rw [Real.norm_eq_abs, abs_of_nonneg low]
    exact (bnd u p).2.trans (mul_le_of_le_one_left (nn _) (hProjectedInformation_bounds _ _ _).2)
  have conv := lim.variable_test μ mz my mf intF
  apply (integral_mono (hVariableInfoIntegrable _ (mθ.comp measurable_fst) measurable_snd.fst l)
    (h_testIntegr p1 measurable_snd mF2 Fb) (fun p => (bnd p.1 p.2).1)).trans
  apply le_of_forall_pos_le_add; intro ε ep
  apply le_of_tendsto conv
  filter_upwards [upper ε ep] with n hn
  exact (integral_mono (h_testIntegr pz (my (k n)) mF2 Fb)
    (hVariableInfoIntegrable _ (mθ.comp mz) (my (k n)).fst (l+1))
    (fun x => (bnd (z x) (Y (k n) x)).2)).trans hn

/-- At fixed depth the unsmoothed projection test can be extended to every
direction approximated by good directions, at the cost of one level. -/
theorem h_projection_upper_of_approximating_slopes (Q : Measure (HLaw a)) [IsFiniteMeasure Q]
    (l : ℕ) {B : ℝ} {θ : HSpace a}
    (upper : ∃ᶠ v in 𝓝 θ, (∫ η, hProjectedInformation (l+1) v η * depthCost (l+1) ∂Q) ≤ B) :
    (∫ η, hProjectedInformation l θ η * depthCost l ∂Q) ≤ B := by
  let r := ((2:ℝ)⁻¹) ^ (l+2)
  have rp : 0 < r := by positivity
  have half : 2*r = ((2:ℝ)⁻¹) ^ (l+1) := by dsimp [r]; rw [pow_succ]; ring
  have small : 2*r ≤ 1 := half ▸ pow_le_one₀ (by norm_num) (by norm_num)
  let F (v : HSpace a) (η : HLaw a) := hSmoothProjectionScore v r η
  have sandwich (v : HSpace a) (η : HLaw a) :
      hProjectedInformation l v η * depthCost l ≤ F v η ∧
        F v η ≤ hProjectedInformation (l+1) v η * depthCost (l+1) := by
    rw [h_projected_nats, h_projected_nats]
    simpa only [half] using hSmoothProjectionScore_sandwich η v rp small
  have positive (j : ℕ) : 0 ≤ depthCost j :=
    neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have cap (v : HSpace a) (η : HLaw a) : ‖F v η‖ ≤ depthCost (l+1) := by
    have low := (mul_nonneg (hProjectedInformation_bounds l v η).1 (positive l)).trans (sandwich v η).1
    rw [Real.norm_eq_abs, abs_of_nonneg low]
    exact (sandwich v η).2.trans (mul_le_of_le_one_left (positive _) (hProjectedInformation_bounds _ _ _).2)
  have cs : Continuous (fun p : HSpace a × HLaw a => F p.1 p.2) := continuous_hSmoothProjectionScore rp
  have mf (v : HSpace a) : AEStronglyMeasurable (F v) Q :=
    (cs.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have ic (v : HSpace a) : Integrable (F v) Q := (integrable_const (depthCost (l+1))).mono' (mf v) (ae_of_all _ (cap v))
  have ip (j : ℕ) (v : HSpace a) : Integrable (fun η => hProjectedInformation j v η * depthCost j) Q := by
    apply Integrable.mul_const
    refine (integrable_const (1:ℝ)).mono'
      (measurable_hProjectedInformation_gen j measurable_const measurable_id).aestronglyMeasurable ?_
    exact ae_of_all _ fun η => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hProjectedInformation_bounds j v η).1]
        using (hProjectedInformation_bounds j v η).2
  have cont : Continuous (fun v => ∫ η, F v η ∂Q) :=
    continuous_of_dominated mf (fun v => ae_of_all _ (cap v)) (integrable_const _)
      (ae_of_all _ fun η => cs.comp (continuous_id.prodMk continuous_const))
  have everywhere : (∫ η, F θ η ∂Q) ≤ B := by
    exact le_of_tendsto_of_frequently cont.continuousAt (upper.mono fun v hv =>
      ((integral_mono (ic v) (ip _ v) (fun η => (sandwich v η).2)).trans hv))
  exact (integral_mono (ip l θ) (ic θ) (fun η => (sandwich θ η).1)).trans everywhere

/-! ### Revealing a countable piece label -/

/-- The same loss applies simultaneously to every direction of a cell. Here
the two laws are the actual conditional laws before and after revealing a
countable piece label at the sampled center. -/
theorem h_conditional_piece_projection_upper {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    {i : Ω → I} (mi : Measurable i) {v : Ω → ObservationCube (a+1)} (mv : Measurable v) :
    ∀ᵐ x ∂μ, let K := condDistrib (fun y => (i y, v y)) s μ (s x)
             let p := K.real (Prod.fst ⁻¹' {i x})
             let full : HLaw a := ⟨condDistrib v s μ (s x), inferInstance⟩
             let piece : HLaw a := ⟨condDistrib v (fun y => (s y, i y)) μ (s x, i x), inferInstance⟩
             ∀ (θ : HSpace a) (n : ℕ), hProjectedInformation n θ full * depthCost n ≤
               hProjectedInformation n θ piece * depthCost n + (1-p)*(1+depthCost n) := by
  let obs x := (i x, v x)
  let κ := condDistrib obs s μ
  have mo : Measurable obs := mi.prodMk mv
  have split := conditional_law_refine_cell μ ms mo measurable_fst (T := Prod.snd) measurable_snd
  have joint := observableKernel_joint μ (μ.map s) κ s obs ms mo (compProd_map_condDistrib mo.aemeasurable).symm
    (fun z => z.2.2) measurable_snd.snd
  have marginal := ae_of_ae_map ms.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd ms mv _ joint)
  filter_upwards [split, marginal] with x hx marg
  let K := κ (s x)
  let D : Set (I × ObservationCube (a+1)) := Prod.fst ⁻¹' {i x}
  have nz : K D ≠ 0 := hx.1
  have finite : K D ≠ ⊤ := measure_ne_top _ _
  have sub : K D • condDistrib v (fun y => (s y, i y)) μ (s x, i x) ≤ condDistrib v s μ (s x) := by
    change K D • condDistrib (Prod.snd ∘ obs) (fun y => (s y, (obs y).1)) μ (s x, (obs x).1) ≤ _
    rw [hx.2, smul_smul]
    change (K D * (K D)⁻¹) • (K.restrict D).map Prod.snd ≤ _
    rw [ENNReal.mul_inv_cancel nz finite, one_smul, ← marg]
    exact Measure.map_mono Measure.restrict_le_self measurable_snd
  intro K' p full piece θ n
  have pi : Measurable (hScalarProjection θ) := measurable_hScalarProjection_gen measurable_const measurable_id
  have mapped := Measure.map_mono sub pi
  rw [Measure.map_smul] at mapped
  have p1 : p ≤ 1 := (measureReal_mono (subset_univ D)).trans_eq (measureReal_univ_eq_one (μ := K))
  have pos : 0 < p := ENNReal.toReal_pos nz finite
  rw [h_projected_nats, h_projected_nats]
  apply clipped_information_piece_upper _ _ pos p1 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  change ENNReal.ofReal ((K D).toReal) • _ ≤ _
  rw [ENNReal.ofReal_toReal finite]
  exact mapped

/-- On a fixed affine-piece event, the projected information in the actual
unrestricted window cell is bounded by the information after revealing that
event, with a single error tending to zero in mean. -/
theorem h_translated_window_label_projection {Ω S T I : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace T]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {o u : Ω → Fin (a+1) → ℝ}
    (ms : Measurable s) (mo : Measurable o) (mu : Measurable u)
    {labelOf : ((S × (Fin (a+1) → ℝ)) × (Fin (a+1) → ℝ)) → I} (mlab : Measurable labelOf) (j : I)
    {ε : ℝ} (hε : 0 < ε) :
    let label x := labelOf ((s x, o x), u x)
    let E := label ⁻¹' {j}
    ∀ᶠ n in atTop, ∀ (w : Ω → T) (r : Ω → ℕ), Measurable w → Measurable r → (∀ x, n ≤ r x) →
      let data := dyadicWindowData s o u w r
      let v x := translatedCellPoint (o x) (u x) (r x)
      ∃ δ : Ω → ℝ, (∀ x, 0 ≤ δ x) ∧ Integrable δ μ ∧ (∫ x, δ x ∂μ) < ε ∧
        ∀ᵐ x ∂μ, x ∈ E →
          let full : HLaw a := ⟨condDistrib v data μ (data x), inferInstance⟩
          let piece : HLaw a := ⟨condDistrib v (fun y => (data y, label y)) μ (data x, label x), inferInstance⟩
          ∀ (θ : HSpace a) (l : ℕ), hProjectedInformation l θ full * depthCost l ≤
            hProjectedInformation l θ piece * depthCost l + δ x*(1+depthCost l) := by
  classical
  intro label E
  let A := labelOf ⁻¹' {j}
  have mA : MeasurableSet A := mlab (measurableSet_singleton _)
  let f (x : Ω) := A.indicator (fun _ => (1:ℝ)) ((s x, o x), u x)
  have mE : MeasurableSet E := ((ms.prodMk mo).prodMk mu) mA
  have it : Integrable f μ := (integrable_const (1:ℝ)).mono'
    (((measurable_const.indicator mA).comp ((ms.prodMk mo).prodMk mu)).aestronglyMeasurable)
    (Eventually.of_forall fun x => by by_cases h : ((s x, o x), u x) ∈ A <;> simp [f, h])
  filter_upwards [translated_window_piece_recovery (T := T) μ ms mo mu mA hε] with n hn
  intro w r mw mr nr data v
  let B := MeasurableSpace.comap data inferInstance
  letI : MeasurableSpace Ω := m
  have md : Measurable data := (ms.prodMk mo).prodMk ((mr.prodMk (measurable_translatedCell_at_depth mo mu mr)).prodMk mw)
  have mv : Measurable v := by
    apply measurable_pi_lambda; intro j; apply Measurable.subtype_mk
    exact measurable_fract.comp (((measurable_of_countable (f := fun k : ℕ => (2:ℝ)^k)).comp mr).mul
      (((measurable_pi_apply j).comp mu).sub ((measurable_pi_apply j).comp mo)))
  have ml : Measurable label := mlab.comp ((ms.prodMk mo).prodMk mu)
  let obs x := (label x, v x)
  let D : Set (I × ObservationCube (a+1)) := Prod.fst ⁻¹' {j}
  have mD : MeasurableSet D := measurable_fst (measurableSet_singleton j)
  let h := D.indicator (fun _ => (1:ℝ))
  have mh : Measurable h := measurable_const.indicator mD
  have eq : (fun x => h (obs x)) = f := by
    funext x; by_cases e : label x = j
    · have hD : obs x ∈ D := e
      have hA : ((s x, o x), u x) ∈ A := e
      simp only [h, f, Set.indicator_of_mem hD, Set.indicator_of_mem hA]
    · have hD : obs x ∉ D := e
      have hA : ((s x, o x), u x) ∉ A := e
      simp only [h, f, Set.indicator_of_not_mem hD, Set.indicator_of_not_mem hA]
  have ce := condExp_ae_eq_integral_condDistrib (μ := μ) md (ml.prodMk mv).aemeasurable mh.stronglyMeasurable
    (eq.symm ▸ it)
  rw [eq] at ce
  refine ⟨fun x => |f x - (μ[f|B]) x|, fun _ => abs_nonneg _, (it.sub integrable_condExp).abs, hn w r mw mr nr, ?_⟩
  filter_upwards [h_conditional_piece_projection_upper (a := a) μ md ml mv, ce] with x hx hce
  intro e full piece θ l
  have hA : ((s x, o x), u x) ∈ A := e
  have lab : label x = j := e
  let K := condDistrib obs data μ (data x)
  have vce : (μ[f|B]) x = K.real D := hce.trans (by
    change (∫ y, D.indicator (fun _ => (1:ℝ)) y ∂K) = _
    rw [integral_indicator mD, setIntegral_const, smul_eq_mul, mul_one])
  have p1 : K.real D ≤ 1 := (measureReal_mono (subset_univ D)).trans_eq (measureReal_univ_eq_one (μ := K))
  have eqδ : |f x - (μ[f|B]) x| = 1 - K.real D := by
    rw [vce, show f x = 1 from Set.indicator_of_mem hA _, abs_of_nonneg (sub_nonneg.2 p1)]
  rw [eqδ]
  have main := hx θ l
  change _ ≤ _ + (1 - K.real (Prod.fst ⁻¹' {label x})) * _ at main
  simpa only [full, piece, D, lab] using main

/-- At fixed relative depth the positive excess from forgetting the
piece label vanishes in mean. Directions may vary with the entire source. -/
theorem h_forget_window_label {Ω S T I : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace T] [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I]
    [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {o u : Ω → Fin (a+1) → ℝ}
    (ms : Measurable s) (mo : Measurable o) (mu : Measurable u)
    {w : ℕ → Ω → T} {r : ℕ → Ω → ℕ} (mw : ∀ n, Measurable (w n)) (mr : ∀ n, Measurable (r n))
    (deep : ∀ n x, n ≤ r n x) {labelOf : ((S × (Fin (a+1) → ℝ)) × (Fin (a+1) → ℝ)) → I}
    (mlab : Measurable labelOf) {θ : Ω → HSpace a} (mθ : Measurable θ) (l : ℕ) :
    let label x := labelOf ((s x, o x), u x)
    let data n := dyadicWindowData s o u (w n) (r n)
    let v n x := translatedCellPoint (o x) (u x) (r n x)
    let full n x : HLaw a := (conditionalWindowPair μ (data n) (v n) x).1
    let part n x : HLaw a := (conditionalWindowPair μ (fun y => (data n y, label y)) (v n) x).1
    Tendsto (fun n => ∫ x, max 0 ((hProjectedInformation l (θ x) (full n x) -
      hProjectedInformation l (θ x) (part n x)) * depthCost l) ∂μ) atTop (𝓝 0) := by
  classical
  intro label data v full part
  let L := depthCost l
  have lp : 0 < L := neg_pos.2 (Real.log_neg (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))
  let h n x := max 0 ((hProjectedInformation l (θ x) (full n x) - hProjectedInformation l (θ x) (part n x))*L)
  have ml : Measurable label := mlab.comp ((ms.prodMk mo).prodMk mu)
  have md n : Measurable (data n) :=
    (ms.prodMk mo).prodMk (((mr n).prodMk (measurable_translatedCell_at_depth mo mu (mr n))).prodMk (mw n))
  have mh n : Measurable (h n) := by
    have mF : Measurable (full n) := (kernelLaw_measurable _).comp (md n)
    have mP : Measurable (part n) := (kernelLaw_measurable _).comp ((md n).prodMk ml)
    exact measurable_const.max (((measurable_hProjectedInformation_gen l mθ mF).sub
      (measurable_hProjectedInformation_gen l mθ mP)).mul_const _)
  have nn n x : 0 ≤ h n x := le_max_left ..
  have cap n x : h n x ≤ L := by
    apply max_le lp.le
    have A := (hProjectedInformation_bounds l (θ x) (full n x)).2
    have B := (hProjectedInformation_bounds l (θ x) (part n x)).1
    exact mul_le_of_le_one_left lp.le (by linarith)
  have ih n : Integrable (h n) μ := (integrable_const L).mono' (mh n).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (nn n x)] using cap n x)
  let E (j : I) := label ⁻¹' {j}
  have me j : MeasurableSet (E j) := ml (measurableSet_singleton j)
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := fun i j neij =>
    Set.disjoint_left.2 fun x h1 h2 => neij ((show label x = i from h1).symm.trans h2)
  have allE : (⋃ j, E j) = univ := eq_univ_of_forall (fun x => mem_iUnion.2 ⟨label x, rfl⟩)
  let mass j := ∫ _ in E j, L ∂μ
  have msumm : Summable mass := (hasSum_integral_iUnion me hd ((integrable_const L).integrableOn)).summable
  have each (j : I) : Tendsto (fun n => ∫ x in E j, h n x ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2; intro ε ep
    have zp : 0 < ε/(1+L) := div_pos ep (by linarith)
    filter_upwards [h_translated_window_label_projection (a := a) (T := T) μ ms mo mu mlab j zp] with n hn
    obtain ⟨δ, d0, di, small, le⟩ := hn (w n) (r n) (mw n) (mr n) (deep n)
    have upper : (∫ x in E j, h n x ∂μ) ≤ ∫ x in E j, δ x*(1+L) ∂μ := by
      apply integral_mono_ae (ih n).integrableOn (di.mul_const _).integrableOn
      filter_upwards [ae_restrict_of_ae le, ae_restrict_mem (me j)] with x hy hx
      apply max_le (mul_nonneg (d0 x) (by linarith))
      have H := hy hx (θ x) l
      change hProjectedInformation l (θ x) (full n x)*L ≤ hProjectedInformation l (θ x) (part n x)*L + δ x*(1+L) at H
      linarith only [H]
    rw [integral_mul_const] at upper
    have lim : (∫ x in E j, δ x ∂μ) < ε/(1+L) :=
      (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall d0) di).trans_lt small
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (nn n))]
    exact upper.trans_lt ((lt_div_iff₀ (by linarith : 0 < 1+L)).1 lim)
  have capI n j : ‖∫ x in E j, h n x ∂μ‖ ≤ mass j := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (nn n))]
    exact integral_mono (ih n).integrableOn (integrable_const L) (cap n)
  have T := tendsto_tsum_of_dominated_convergence msumm each (Eventually.of_forall capI)
  simpa only [← integral_iUnion me hd (ih _).integrableOn, allE, Measure.restrict_univ, tsum_zero] using T

end Takagi
