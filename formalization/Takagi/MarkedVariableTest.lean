import Takagi.WeakProjectionTest
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Stable marked convergence for tests chosen measurably by the mark.
The error is estimated in the uniform test norm before integration. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

local instance testMeas (Y : Type*) [MetricSpace Y] : MeasurableSpace C(Y,ℝ) := borel _
local instance testBorel (Y : Type*) [MetricSpace Y] : BorelSpace C(Y,ℝ) := ⟨rfl⟩

private lemma testIntegr {Z Y : Type*} [MeasurableSpace Z] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {m : Measure Z} {X : Type*} [MeasurableSpace X] {ν : Measure X} {v : X → Y} {a : X → Z}
      (pa : MeasurePreserving a ν m) (mv : Measurable v) {G : Z → C(Y,ℝ)} (mg : Measurable G) (ig : Integrable G m) :
      Integrable (fun x => G (a x) (v x)) ν := by
    have norm := (pa.integrable_comp ig.norm.aestronglyMeasurable).2 ig.norm
    exact norm.mono' (continuous_eval.measurable.comp ((mg.comp pa.measurable).prodMk mv)).aestronglyMeasurable
      (Eventually.of_forall fun x => (G (a x)).norm_coe_le_norm _)

private lemma testSimple {Z Y : Type*} [MeasurableSpace Z] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (g : SimpleFunc Z C(Y,ℝ)) {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {v : X → Y} {a : X → Z}
        (ma : Measurable a) (mv : Measurable v) :
        (∫ x, g (a x) (v x) ∂ν) = ∑ c ∈ g.range, ∫ x, ((g ⁻¹' {c}).indicator (fun _ => (1:ℝ))) (a x)*c (v x) ∂ν := by
      classical
      have each c : Integrable (fun x => ((g ⁻¹' {c}).indicator (fun _ => (1:ℝ))) (a x)*c (v x)) ν := by
        have me : Measurable (fun x => ((g ⁻¹' {c}).indicator (fun _ => (1:ℝ))) (a x) * c (v x)) := ((measurable_const.indicator (g.measurableSet_fiber c)).comp ma).mul (c.continuous.measurable.comp mv)
        apply (integrable_const ‖c‖).mono' me.aestronglyMeasurable
        exact Eventually.of_forall fun x => by
          by_cases e : g (a x)=c
          · simpa [e] using c.norm_coe_le_norm (v x)
          · simp [e]
      rw [←integral_finset_sum _ (fun c _ => each c)]
      apply integral_congr_ae; apply Eventually.of_forall; intro x
      simp [Set.indicator,Finset.sum_ite_eq',g.mem_range_self]

private lemma testErr {Z Y : Type*} [MeasurableSpace Z] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {m : Measure Z} {F : Z → C(Y,ℝ)} (mf : Measurable F) (intF : Integrable F m) (g : SimpleFunc Z C(Y,ℝ)) (ig : Integrable (⇑g) m) {X : Type*} [MeasurableSpace X] {ν : Measure X} {v : X → Y} {a : X → Z}
      (pa : MeasurePreserving a ν m) (mv : Measurable v) :
      dist (∫ x, F (a x) (v x) ∂ν) (∫ x, g (a x) (v x) ∂ν) ≤ ∫ z, ‖(F-g) z‖ ∂m := by
    rw [dist_eq_norm,←integral_sub (testIntegr pa mv mf intF) (testIntegr pa mv g.measurable ig)]
    have iden := integral_map (μ := ν) pa.measurable.aemeasurable (f := fun z => ‖(F-g) z‖) ((mf.sub g.measurable).norm.aestronglyMeasurable)
    rw [pa.map_eq] at iden
    rw [iden]
    apply norm_integral_le_of_norm_le ((pa.integrable_comp (intF.sub ig).norm.aestronglyMeasurable).2 (intF.sub ig).norm)
    exact Eventually.of_forall fun x => ((F-g) (a x)).norm_coe_le_norm (v x)

/-- The mark may select an integrable continuous test, including a
projection direction. A single subsequence still works for all tests. -/
theorem MarkedSampleLimit.variable_test {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Yₙ : ℕ → Ω → Y} (my : ∀ n, Measurable (Yₙ n)) {k : ℕ → ℕ} {Q : Kernel Z Y} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Yₙ k Q) {F : Z → C(Y,ℝ)} (mf : Measurable F) (intF : Integrable F (μ.map z)) :
    Tendsto (fun n => ∫ x, F (z x) (Yₙ (k n) x) ∂μ) atTop (𝓝 (∫ p, F p.1 p.2 ∂(μ.map z ⊗ₘ Q))) := by
  classical
  let m := μ.map z
  letI : IsProbabilityMeasure m := isProbabilityMeasure_map mz.aemeasurable
  let P := m ⊗ₘ Q
  have pz : MeasurePreserving z μ m := ⟨mz,rfl⟩
  have p1 : MeasurePreserving (Prod.fst : Z × Y → Z) P m := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have simple (g : SimpleFunc Z C(Y,ℝ)) : Tendsto (fun n => ∫ x, g (z x) (Yₙ (k n) x) ∂μ) atTop
      (𝓝 (∫ p, g p.1 p.2 ∂P)) := by
    let A (c : C(Y,ℝ)) := g ⁻¹' {c}
    have mA c : MeasurableSet (A c) := g.measurableSet_fiber _
    let h (c : C(Y,ℝ)) := (A c).indicator (fun _ => (1:ℝ))
    have lc c := lim (h c) (measurable_const.indicator (mA c)) ((integrable_const _).indicator (mA c))
      (BoundedContinuousFunction.mkOfCompact c)
    simp_rw [testSimple g mz (my _),testSimple g measurable_fst measurable_snd]
    exact tendsto_finset_sum _ (fun c _ => lc c)
  apply Metric.tendsto_nhds.2; intro ε ep
  have pos : 0<ε/3 := by positivity
  obtain ⟨g,near,mg⟩ := (memLp_one_iff_integrable.2 intF).exists_simpleFunc_eLpNorm_sub_lt (by simp) (ENNReal.ofReal_pos.mpr pos).ne'
  have ig := memLp_one_iff_integrable.1 mg
  have small : (∫ z, ‖(F-g) z‖ ∂m)<ε/3 := by
    rw [integral_norm_eq_lintegral_enorm (intF.sub ig).aestronglyMeasurable,←eLpNorm_one_eq_lintegral_enorm]
    exact (ENNReal.toReal_lt_toReal ((memLp_one_iff_integrable.2 (intF.sub ig)).2.ne) ENNReal.ofReal_ne_top).2 near |>.trans_le (by simp [pos.le])
  filter_upwards [Metric.tendsto_nhds.1 (simple g) (ε/3) pos] with n hn
  have init := testErr mf intF g ig pz (my (k n))
  have final := testErr mf intF g ig p1 measurable_snd
  rw [dist_comm] at final
  apply (dist_triangle4 _ (∫ x, g (z x) (Yₙ (k n) x) ∂μ) (∫ p, g p.1 p.2 ∂P) _).trans_lt
  dsimp only [m] at small
  linarith only [init, final, hn, small]

private theorem variableInfoIntegrable {X : Type*} [MeasurableSpace X] (ξ : Measure X) [IsFiniteMeasure ξ]
    {a : X → ℝ} (ma : Measurable a) {v : X → PlanarLaw} (mv : Measurable v) (j : ℕ) :
    Integrable (fun x => projectedInformation j (a x) (v x) * depthCost j) ξ := by
  apply Integrable.mul_const
  apply (integrable_const (1:ℝ)).mono' ((measurable_projectedInformation j).comp (ma.prodMk mv)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    have h := projectedInformation_bounds j (a x) (v x)
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

/-- Upper bounds for finite cells pass to the identical marked limit for a
measurable direction selected by each mark, at a cost of one level. -/
theorem MarkedSampleLimit.variable_projected_upper {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Y : ℕ → Ω → PlanarPair} (my : ∀ n, Measurable (Y n)) {k : ℕ → ℕ} {Q : Kernel Z PlanarPair} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Y k Q) {a : Z → ℝ} (ma : Measurable a) (l : ℕ) {B : ℝ}
    (upper : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      (∫ x, projectedInformation (l+1) (a (z x)) (Y (k n) x).1 * depthCost (l+1) ∂μ)≤B+ε) :
    (∫ p, projectedInformation l (a p.1) p.2.1 * depthCost l ∂(μ.map z ⊗ₘ Q))≤B := by
  let r := ((2:ℝ)⁻¹)^(l+2)
  have rp : 0<r := by positivity
  have half : 2*r=((2:ℝ)⁻¹)^(l+1) := by dsimp [r]; rw [pow_succ]; ring
  have small : 2*r≤1 := half ▸ pow_le_one₀ (by norm_num) (by norm_num)
  let f : C(ℝ × PlanarPair,ℝ) := ⟨_,(continuous_smoothProjectionScore rp).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))⟩
  let F (u : Z) := f.curry (a u)
  have mf : Measurable F := f.curry.continuous.measurable.comp ma
  have bnd (u : Z) (p : PlanarPair) :
      projectedInformation l (a u) p.1 * depthCost l ≤ F u p ∧ F u p ≤ projectedInformation (l+1) (a u) p.1 * depthCost (l+1) := by
    rw [projected_nats,projected_nats]
    simpa only [half] using smoothProjectionScore_sandwich p.1 (a u) rp small
  have nn (j : ℕ) : 0 ≤ depthCost j := neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  letI : IsProbabilityMeasure (μ.map z) := isProbabilityMeasure_map mz.aemeasurable
  have intF : Integrable F (μ.map z) := (integrable_const (depthCost (l+1))).mono' mf.aestronglyMeasurable
    (Eventually.of_forall fun u => (ContinuousMap.norm_le _ (nn _)).2 fun p => by
      have low := (mul_nonneg (projectedInformation_bounds l (a u) p.1).1 (nn l)).trans (bnd u p).1
      rw [Real.norm_eq_abs,abs_of_nonneg low]
      exact (bnd u p).2.trans (mul_le_of_le_one_left (nn _) (projectedInformation_bounds _ _ _).2))
  have pz : MeasurePreserving z μ (μ.map z) := ⟨mz,rfl⟩
  have p1 : MeasurePreserving (Prod.fst : Z × PlanarPair → Z) (μ.map z ⊗ₘ Q) (μ.map z) := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  apply (integral_mono (variableInfoIntegrable _ (ma.comp measurable_fst) measurable_snd.fst l) (testIntegr p1 measurable_snd mf intF)
    (fun p => (bnd p.1 p.2).1)).trans
  apply le_of_forall_pos_le_add; intro ε ep
  apply le_of_tendsto (lim.variable_test μ mz my mf intF)
  filter_upwards [upper ε ep] with n hn
  exact (integral_mono (testIntegr pz (my (k n)) mf intF) (variableInfoIntegrable _ (ma.comp mz) (my (k n)).fst (l+1))
    (fun x => (bnd (z x) (Y (k n) x)).2)).trans hn

end Takagi
