import Takagi.MarkedInvariance
import Takagi.EmpiricalPhase
import Mathlib.Probability.ProductMeasure

/-! Independent selection of a depth in a finite window commutes with
taking its actual conditional law when the chosen depth is recorded. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

theorem measurable_selected {Ω J X : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace X]
    {j : J → ℕ} (mj : Measurable j) {v : ℕ → Ω → X} (mv : ∀ n, Measurable (v n)) :
    Measurable (fun p : J × Ω => v (j p.1) p.2) := by
  have H : Measurable (fun p : Ω × ℕ => v p.2 p.1) := measurable_from_prod_countable mv
  exact H.comp (measurable_snd.prodMk (mj.comp measurable_fst))

/-- The selected conditional probability is the conditional probability of
the selected observation given the recorded index and the data at that index. -/
theorem conditional_law_independent_index {Ω J S X : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    [MeasurableSpace S] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure J) [IsProbabilityMeasure ν]
    {j : J → ℕ} (mj : Measurable j) {s : ℕ → Ω → S} (ms : ∀ n, Measurable (s n))
    {v : ℕ → Ω → X} (mv : ∀ n, Measurable (v n)) :
    let data (p : J × Ω) := (s (j p.1) p.2,j p.1)
    let obs (p : J × Ω) := v (j p.1) p.2
    ∀ᵐ p ∂ν.prod μ, condDistrib obs data (ν.prod μ) (data p) =
      condDistrib (v (j p.1)) (s (j p.1)) μ (s (j p.1) p.2) := by
  intro data obs
  let K : Kernel (S × ℕ) X := {
    toFun := fun p => condDistrib (v p.2) (s p.2) μ p.1
    measurable' := measurable_from_prod_countable fun n => (condDistrib (v n) (s n) μ).measurable }
  letI : IsMarkovKernel K := ⟨fun p => by change IsProbabilityMeasure (condDistrib (v p.2) (s p.2) μ p.1); infer_instance⟩
  have md : Measurable data := (measurable_selected mj ms).prodMk (mj.comp measurable_fst)
  have mo : Measurable obs := measurable_selected mj mv
  have law : (ν.prod μ).map (fun p => (data p,obs p)) = (ν.prod μ).map data ⊗ₘ K := by
    ext E me
    have H := Kernel.measurable_kernel_prodMk_left (κ := K) me
    rw [Measure.map_apply (md.prodMk mo) me,Measure.prod_apply ((md.prodMk mo) me),
      Measure.compProd_apply me,lintegral_map H md,lintegral_prod (fun p : J × Ω => K (data p) (Prod.mk (data p) ⁻¹' E)) (H.comp md).aemeasurable]
    apply lintegral_congr; intro t
    let A : Set (S × X) := (fun p => ((p.1,j t),p.2)) ⁻¹' E
    have mA : MeasurableSet A := ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) me
    change μ ((fun x => (s (j t) x,v (j t) x)) ⁻¹' A) = _
    rw [←Measure.map_apply ((ms _).prodMk (mv _)) mA,←compProd_map_condDistrib (mv _).aemeasurable,
      Measure.compProd_apply mA,lintegral_map (Kernel.measurable_kernel_prodMk_left mA) (ms _)]
    rfl
  exact (ae_of_ae_map md.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd md mo K law)).mono fun _ h => h.symm

private def uniformIndex (l : ℕ) := PMF.uniformOfFinset (Finset.range (l+1))
  (show (Finset.range (l+1)).Nonempty from ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩)

/-- Realize all independently sampled window depths on one probability space. -/
def windowDepthLaw (length : ℕ → ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun n => (uniformIndex (length n)).toMeasure)

instance (length : ℕ → ℕ) : IsProbabilityMeasure (windowDepthLaw length) := by
  unfold windowDepthLaw; infer_instance

private theorem depth_coordinate (length : ℕ → ℕ) (n : ℕ) : MeasurePreserving (fun w : ℕ → ℕ => w n)
    (windowDepthLaw length) (uniformIndex (length n)).toMeasure := by
  refine ⟨measurable_pi_apply _,?_⟩
  ext A mA
  have coord : Measurable (fun w : ℕ → ℕ => w n) := measurable_pi_apply n
  rw [Measure.map_apply coord mA]
  have eq : (fun w : ℕ → ℕ => w n) ⁻¹' A = Set.pi (↑({n} : Finset ℕ)) (fun _ => A) := by
    ext w; simp [Set.mem_pi]
  rw [eq,windowDepthLaw,Measure.infinitePi_pi _ (fun _ _ => mA)]
  simp

theorem window_depth_average (length : ℕ → ℕ) (n : ℕ) (g : ℕ → ℝ)
    (c : ℝ) (bound : ∀ i, ‖g i‖ ≤ c) :
    (∫ w, g (w n) ∂windowDepthLaw length) =
      ((length n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (length n+1), g j := by
  let ρ := uniformIndex (length n)
  have mg : Measurable g := measurable_of_countable g
  have int : Integrable g ρ.toMeasure :=
    (integrable_const c).mono' mg.aestronglyMeasurable (Eventually.of_forall bound)
  rw [←integral_map (measurable_pi_apply n).aemeasurable mg.aestronglyMeasurable,(depth_coordinate length n).map_eq,
    PMF.integral_eq_tsum ρ g int,tsum_eq_sum (s := Finset.range (length n+1)),Finset.mul_sum]
  · apply Finset.sum_congr rfl; intro j hj
    simp [ρ,uniformIndex,PMF.uniformOfFinset_apply_of_mem _ hj,smul_eq_mul,ENNReal.toReal_add]
  · intro j hj; simp [ρ,uniformIndex,PMF.uniformOfFinset_apply_of_not_mem _ hj]

/-- Average a bounded measurable statistic over a separately sampled
window depth and the original source. -/
theorem integral_uniform_window_depth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (length : ℕ → ℕ) (n : ℕ) (g : ℕ → Ω → ℝ) (mg : ∀ j, Measurable (g j))
    (M : ℝ) (cap : ∀ j x, ‖g j x‖≤M) :
    (∫ p : (ℕ → ℕ) × Ω, g (p.1 n) p.2 ∂(windowDepthLaw length).prod μ) =
      ((length n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (length n+1), ∫ x, g j x ∂μ := by
  let F (p : (ℕ → ℕ) × Ω) := g (p.1 n) p.2
  have mF : Measurable F := measurable_selected (j := fun w : ℕ → ℕ => w n) (measurable_pi_apply n) mg
  have iF : Integrable F ((windowDepthLaw length).prod μ) := (integrable_const M).mono' mF.aestronglyMeasurable
    (Eventually.of_forall fun p => cap (p.1 n) p.2)
  have ig j : Integrable (g j) μ := (integrable_const M).mono' (mg j).aestronglyMeasurable
    (Eventually.of_forall fun x => cap j x)
  calc
    _ = ∫ x, ∫ w, F (w,x) ∂windowDepthLaw length ∂μ := integral_prod_symm F iF
    _ = ∫ x, ((length n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (length n+1), g j x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => window_depth_average length n (fun j => g j x) M (fun j => cap j x))
    _ = _ := by rw [integral_const_mul,integral_finset_sum _ (fun j _ => ig j)]

/-- At uniformly sampled depths, shifting a fixed-prefix window costs at
most two end tests divided by its length, even when restricting the
original sample to an arbitrary measurable event. -/
theorem uniform_window_shift_bound {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (length : ℕ → ℕ) (n : ℕ) (P : ℕ → Ω → Y) (mp : ∀ i, Measurable (P i))
    {T : Y → Y} (mt : Measurable T) (orbit : ∀ᵐ x ∂μ, ∀ j, T (P j x) = P (j+1) x)
    {A : Set Ω} (ma : MeasurableSet A) (f : Y →ᵇ ℝ) :
    let ν := (windowDepthLaw length).prod μ
    let obs (p : (ℕ → ℕ) × Ω) := P (n + p.1 n) p.2
    ‖(∫ p in Prod.snd ⁻¹' A, f (T (obs p)) ∂ν) - ∫ p in Prod.snd ⁻¹' A, f (obs p) ∂ν‖ ≤
      (2*‖f‖)/((length n+1:ℕ):ℝ) := by
  classical
  intro ν obs
  let M := length n + 1
  let D (j : ℕ) (x : Ω) := f (T (P (n+j) x)) - f (P (n+j) x)
  let H (p : (ℕ → ℕ) × Ω) := A.indicator (D (p.1 n)) p.2
  have mj : Measurable (fun w : ℕ → ℕ => n + w n) := measurable_const.add (measurable_pi_apply n)
  have mo : Measurable obs := measurable_selected mj mp
  have old := f.continuous.measurable.comp mo
  have new := f.continuous.measurable.comp (mt.comp mo)
  have iold : Integrable (fun p => f (obs p)) ν := (integrable_const ‖f‖).mono' old.aestronglyMeasurable
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have inew : Integrable (fun p => f (T (obs p))) ν := (integrable_const ‖f‖).mono' new.aestronglyMeasurable
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have cost (j : ℕ) (x : Ω) : ‖D j x‖ ≤ 2*‖f‖ :=
    (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (T (P (n+j) x)), f.norm_coe_le_norm (P (n+j) x)])
  have heq : H = (Prod.snd ⁻¹' A).indicator ((fun p => f (T (obs p))) - (fun p => f (obs p))) := by
    funext p; by_cases h : p.2 ∈ A <;> simp [H,obs,D,h]
  rw [←integral_sub inew.integrableOn iold.integrableOn,←integral_indicator (measurable_snd ma)]
  change ‖∫ p, ((Prod.snd ⁻¹' A).indicator ((fun p => f (T (obs p))) - (fun p => f (obs p)))) p ∂ν‖ ≤ _
  rw [←heq,integral_prod_symm H (heq ▸ (inew.sub iold).indicator (measurable_snd ma))]
  apply (norm_integral_le_of_norm_le_const (C := (2*‖f‖)/(M:ℝ)) _).trans_eq (by simp [M])
  filter_upwards [orbit] with x hx
  by_cases mem : x ∈ A
  · have eq : (fun w => H (w,x)) = (fun w => D (w n) x) := by funext w; simp [H,mem]
    rw [eq,window_depth_average length n (fun j => D j x) _ (fun j => cost j x)]
    have tel : (∑ j ∈ Finset.range M, D j x) = f (P (n+M) x)-f (P n x) := by
      simpa only [D,hx,Nat.add_assoc,Nat.add_zero] using Finset.sum_range_sub (fun j => f (P (n+j) x)) M
    change ‖(M:ℝ)⁻¹ * ∑ j ∈ Finset.range M, D j x‖ ≤ _
    rw [tel,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (M:ℝ)⁻¹),div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (P (n+M) x),f.norm_coe_le_norm (P n x)])
  · simp [H,mem]; positivity

end Takagi
