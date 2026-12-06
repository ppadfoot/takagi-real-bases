import Takagi.PieceProjection
import Mathlib.Analysis.Normed.Group.Tannery

/-! Removing a countable piece label from the whole window. The piece
mass error is summed under the actual law of the sampled label. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- At fixed relative depth the positive excess from forgetting the
piece label vanishes in mean. Directions may vary with the entire source. -/
theorem forget_window_label {Ω S T I : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace T] [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {a u : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u)
    {w : ℕ → Ω → T} {r : ℕ → Ω → ℕ} (mw : ∀ n, Measurable (w n)) (mr : ∀ n, Measurable (r n))
    (deep : ∀ n x, n ≤ r n x) {labelOf : ((S × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) → I}
    (mlab : Measurable labelOf) {θ : Ω → ℝ} (mθ : Measurable θ) (l : ℕ) :
    let label x := labelOf ((s x,a x),u x)
    let data n := dyadicWindowData s a u (w n) (r n)
    let v n x := translatedCellPoint (a x) (u x) (r n x)
    let full n x := (conditionalWindowPair μ (data n) (v n) x).1
    let part n x := (conditionalWindowPair μ (fun y => (data n y,label y)) (v n) x).1
    Tendsto (fun n => ∫ x, max 0 ((projectedInformation l (θ x) (full n x) -
      projectedInformation l (θ x) (part n x)) * depthCost l) ∂μ) atTop (𝓝 0) := by
  classical
  intro label data v full part
  let L := depthCost l
  have lp : 0 < L := neg_pos.2 (Real.log_neg (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))
  let h n x := max 0 ((projectedInformation l (θ x) (full n x) - projectedInformation l (θ x) (part n x))*L)
  have ml : Measurable label := mlab.comp ((ms.prodMk ma).prodMk mu)
  have md n : Measurable (data n) := (ms.prodMk ma).prodMk (((mr n).prodMk (measurable_translatedCell_at_depth ma mu (mr n))).prodMk (mw n))
  have mh n : Measurable (h n) := by
    have mF : Measurable (full n) := (kernelLaw_measurable _).comp (md n)
    have mP : Measurable (part n) := (kernelLaw_measurable _).comp ((md n).prodMk ml)
    exact measurable_const.max ((((measurable_projectedInformation l).comp (mθ.prodMk mF)).sub
      ((measurable_projectedInformation l).comp (mθ.prodMk mP))).mul_const _)
  have nn n x : 0 ≤ h n x := le_max_left ..
  have cap n x : h n x ≤ L := by
    apply max_le lp.le
    have A := (projectedInformation_bounds l (θ x) (full n x)).2
    have B := (projectedInformation_bounds l (θ x) (part n x)).1
    exact mul_le_of_le_one_left lp.le (by linarith)
  have ih n : Integrable (h n) μ := (integrable_const L).mono' (mh n).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (nn n x)] using cap n x)
  let E (j : I) := label ⁻¹' {j}
  have me j : MeasurableSet (E j) := ml (measurableSet_singleton j)
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := fun i j neij =>
    Set.disjoint_left.2 fun x h1 h2 => neij ((show label x = i from h1).symm.trans h2)
  have allE : (⋃ j, E j) = univ := eq_univ_of_forall (fun x => mem_iUnion.2 ⟨label x,rfl⟩)
  let mass j := ∫ _ in E j, L ∂μ
  have msumm : Summable mass := (hasSum_integral_iUnion me hd ((integrable_const L).integrableOn)).summable
  have each (j : I) : Tendsto (fun n => ∫ x in E j, h n x ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2; intro ε ep
    have zp : 0 < ε/(1+L) := div_pos ep (by linarith)
    filter_upwards [translated_window_label_projection (T := T) μ ms ma mu mlab j zp] with n hn
    obtain ⟨δ,d0,di,small,le⟩ := hn (w n) (r n) (mw n) (mr n) (deep n)
    have upper : (∫ x in E j, h n x ∂μ) ≤ ∫ x in E j, δ x*(1+L) ∂μ := by
      apply integral_mono_ae (ih n).integrableOn (di.mul_const _).integrableOn
      filter_upwards [ae_restrict_of_ae le,ae_restrict_mem (me j)] with x hy hx
      apply max_le (mul_nonneg (d0 x) (by linarith))
      have H := hy hx (θ x) l
      change projectedInformation l (θ x) (full n x)*L ≤ projectedInformation l (θ x) (part n x)*L+δ x*(1+L) at H
      linarith only [H]
    rw [integral_mul_const] at upper
    have lim : (∫ x in E j, δ x ∂μ) < ε/(1+L) := (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall d0) di).trans_lt small
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (nn n))]
    exact upper.trans_lt ((lt_div_iff₀ (by linarith : 0<1+L)).1 lim)
  have capI n j : ‖∫ x in E j, h n x ∂μ‖ ≤ mass j := by
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (nn n))]
    exact integral_mono (ih n).integrableOn (integrable_const L) (cap n)
  have T := tendsto_tsum_of_dominated_convergence msumm each (Eventually.of_forall capI)
  simpa only [←integral_iUnion me hd (ih _).integrableOn,allE,Measure.restrict_univ,tsum_zero] using T

end Takagi
