import Takagi.SimilarityEntropy

/-! The entropy of the horizontal branch of an interval process follows
from its length ratio, even when the log of the interval length is
unbounded and has no finite mean. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A measurable coboundary with integrable difference has integral zero.
The individual transfer terms need not be integrable. -/
theorem integral_coboundary_zero {T : X → X} (pres : MeasurePreserving T μ μ)
    (u : X → ℝ) (mu : Measurable u) (hd : Integrable (fun x => u x-u (T x)) μ) :
    ∫ x, u x-u (T x) ∂μ = 0 := by
  let clip (n : ℕ) (v : ℝ) := min (max v (-(n:ℝ))) (n:ℝ)
  let F (n : ℕ) (x : X) := clip n (u x)-clip n (u (T x))
  have mc (n : ℕ) : Measurable (fun x => clip n (u x)) := (mu.max measurable_const).min measurable_const
  have ic (n : ℕ) : Integrable (fun x => clip n (u x)) μ := by
    refine (integrable_const (n:ℝ)).mono (mc n).aestronglyMeasurable (Eventually.of_forall (fun x => ?_))
    change |clip n (u x)| ≤ |(n:ℝ)|
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact abs_le.2 ⟨le_min (le_max_right ..) (by linarith [Nat.cast_nonneg (α := ℝ) n]),min_le_right ..⟩
  have zero (n : ℕ) : ∫ x, F n x ∂μ = 0 := by
    change ∫ x, clip n (u x)-clip n (u (T x)) ∂μ = 0
    have it : Integrable (fun x => clip n (u (T x))) μ := (pres.integrable_comp (mc n).aestronglyMeasurable).2 (ic n)
    rw [integral_sub (ic n) it]
    have eq : ∫ x, clip n (u (T x)) ∂μ = ∫ x, clip n (u x) ∂μ := by
      rw [←integral_map pres.measurable.aemeasurable (mc n).aestronglyMeasurable,pres.map_eq]
    rw [eq,sub_self]
  have bounded (n : ℕ) (x : X) : ‖F n x‖≤‖u x-u (T x)‖ := by
    simp only [F,clip,Real.norm_eq_abs]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      (abs_max_sub_max_le_abs ..) (by simp))
  have eventually_clip (v : ℝ) : ∀ᶠ n : ℕ in atTop, clip n v=v := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|v|:ℝ)] with n hn
    dsimp only [clip]
    rw [max_eq_left (by linarith [neg_abs_le v]),min_eq_left ((le_abs_self v).trans hn)]
  have lim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, u x-u (T x) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u x-u (T x)‖)
      (fun n => ((mc n).sub ((mc n).comp pres.measurable)).aestronglyMeasurable) hd.norm
      (fun n => Eventually.of_forall (bounded n))
    exact Eventually.of_forall (fun x => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_clip (u x),eventually_clip (u (T x))] with n a b
      simp only [F,Function.comp_apply,a,b]))
  symm
  simpa only [zero,tendsto_const_nhds_iff] using lim

/-- For a horizontal branch the mass is the child interval length divided
by the expanded parent length. Stationarity gives mean branch information
exactly log b, without an entropy assumption on the intervals. -/
theorem interval_branch_entropy {T : X → X} (pres : MeasurePreserving T μ μ)
    {b : ℝ} (hb : 0<b) (L w : X → ℝ) (mL : Measurable L) (iW : Integrable (fun x => -Real.log (w x)) μ)
    (pos : ∀ᵐ x ∂μ, 0<L x) (law : ∀ᵐ x ∂μ, w x=L (T x)/(b*L x)) :
    ∫ x, -Real.log (w x) ∂μ = Real.log b := by
  have eq : (fun x => -Real.log (w x)-Real.log b) =ᵐ[μ] (fun x => Real.log (L x)-Real.log (L (T x))) := by
    filter_upwards [pos,pres.quasiMeasurePreserving.ae pos,law] with x p p' h
    rw [h,Real.log_div p'.ne' (mul_pos hb p).ne',Real.log_mul hb.ne' p.ne']; ring
  have ic := (iW.sub (integrable_const (Real.log b))).congr eq
  have z := integral_coboundary_zero pres (fun x => Real.log (L x)) mL.log ic
  rw [←integral_congr_ae eq,integral_sub iW (integrable_const _)] at z
  simpa using sub_eq_zero.1 z

end Takagi
