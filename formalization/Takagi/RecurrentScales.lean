import Takagi.ErgodicAverages
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Data.Nat.Nth

/-! Interpolating a stationary estimate observed at a changing phase and
a changing scale. A positive measure set of uniform convergence has
return times with asymptotically unit consecutive ratios. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

private theorem dense_visit_times (P : ℕ → Prop) [DecidablePred P] {p : ℝ} (pos : 0<p)
    (freq : Tendsto (fun n : ℕ => (Nat.count P n:ℝ)/n) atTop (𝓝 p)) :
    let k := Nat.nth P
    (∀ n, P (k n)) ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => (k (n+1):ℝ)/(k n:ℝ)) atTop (𝓝 1) := by
  intro k
  have inf : {n | P n}.Infinite := by
    intro fin
    have H := (tendsto_const_nhds (x := (fin.toFinset.card:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (not_le_of_gt pos) (le_of_tendsto_of_tendsto freq H (Eventually.of_forall (fun n =>
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card fin n) (Nat.cast_nonneg n))))
  have kt : Tendsto k atTop atTop := (Nat.nth_strictMono inf).tendsto_atTop
  have invRate : Tendsto (fun n : ℕ => (n:ℝ)/(k n:ℝ)) atTop (𝓝 p) := by
    simpa only [k,Function.comp_def,Nat.count_nth_of_infinite inf] using freq.comp kt
  have rate : Tendsto (fun n : ℕ => (k n:ℝ)/(n:ℝ)) atTop (𝓝 p⁻¹) := by simpa using invRate.inv₀ pos.ne'
  have step : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    simpa [inv_div] using (tendsto_natCast_div_add_atTop (1:ℝ)).inv₀ (one_ne_zero : (1:ℝ)≠0)
  have lim := ((rate.comp (tendsto_add_atTop_nat 1)).mul step).mul invRate
  rw [mul_one,inv_mul_cancel₀ pos.ne'] at lim
  refine ⟨Nat.nth_mem_of_infinite inf,kt,lim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0,kt.eventually (eventually_gt_atTop 0)] with n np kp
  change (k (n+1):ℝ)/(n+1:ℕ)*((n+1:ℕ)/ (n:ℝ))*((n:ℝ)/(k n:ℝ))=_
  push_cast; field_simp [show (n:ℝ)≠0 by exact_mod_cast np.ne',show (n:ℝ)+1≠0 by positivity,
    show (k n:ℝ)≠0 by exact_mod_cast kp.ne']

/-- At almost every starting point an ergodic orbit visits a positive-mass
set with asymptotically unit ratios of consecutive visit indices. -/
theorem ergodic_positive_visits {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (erg : Ergodic T μ) {A : Set X} (mA : MeasurableSet A) (pos : 0<μ A) :
    ∀ᵐ x ∂μ, ∃ k : ℕ → ℕ, (∀ n, T^[k n] x ∈ A) ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => (k (n+1):ℝ)/(k n:ℝ)) atTop (𝓝 1) := by
  classical
  have pa := ENNReal.toReal_pos pos.ne' (measure_ne_top μ _)
  let g : X → ℝ := A.indicator (fun _ => 1)
  have mg : Measurable g := measurable_const.indicator mA
  have ig : Integrable g μ := (integrable_const (1:ℝ)).indicator mA
  filter_upwards [ergodic_timeMean erg mg ig] with x H
  let P (n : ℕ) := T^[n] x∈A
  have eq (n : ℕ) : timeMean T g n x=(Nat.count P n:ℝ)/n := by
    unfold timeMean
    congr 1
    induction n with
    | zero => simp [birkhoffSum]
    | succ n ih =>
      rw [birkhoffSum_succ,Nat.count_succ,ih]
      by_cases yes : P n
      · simp [g,Set.indicator,P] at yes ⊢
      · simp [g,Set.indicator,P] at yes ⊢
  have mean : (∫ x, g x ∂μ)=(μ A).toReal := by
    rw [show g=A.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator mA]
    simp [Measure.real]
  simp_rw [eq,mean] at H
  obtain ⟨visits,kt,gap⟩ := dense_visit_times P pa H
  exact ⟨Nat.nth P,visits,kt,gap⟩

/-- If the rate converges at almost every fixed phase, then its diagonal
values along typical orbits converge on a sequence with relative gaps
tending to zero. This single sequence works for every error tolerance. -/
theorem ergodic_diagonal_good_times {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (erg : Ergodic T μ) (F : ℕ → X → ℝ) (mf : ∀ n, Measurable (F n)) {L : ℝ}
    (conv : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 L)) :
    ∀ᵐ x ∂μ, ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => (k (n+1):ℝ)/(k n:ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => F (k n) (T^[k n] x)) atTop (𝓝 L) := by
  classical
  obtain ⟨B,mB,hB,unif⟩ := tendstoUniformlyOn_of_ae_tendsto' (fun n => (mf n).stronglyMeasurable)
    (stronglyMeasurable_const (b := L)) conv (by norm_num : (0:ℝ)<1/2)
  let A := Bᶜ
  have half : μ B<1 := hB.trans_lt (by norm_num)
  have pa : 0<(μ A).toReal := ENNReal.toReal_pos (by rw [show A=Bᶜ from rfl,measure_compl mB (measure_ne_top μ _),measure_univ]; exact (tsub_pos_of_lt half).ne') (measure_ne_top μ _)
  filter_upwards [ergodic_positive_visits erg mB.compl (ENNReal.toReal_pos_iff.1 pa).1] with x times
  obtain ⟨k,visits,kt,gap⟩ := times
  refine ⟨k,kt,gap,Metric.tendsto_nhds.2 ?_⟩
  intro ε hp
  have h := (Metric.tendstoUniformlyOn_iff.1 unif) ε hp
  filter_upwards [kt.eventually h] with n hn
  simpa only [dist_comm] using hn _ (visits n)

/-- A monotone negative logarithm of the actual ball mass interpolates a
geometric rate from these good times to every integer scale. -/
theorem interpolate_return_rate {k : ℕ → ℕ} (kt : Tendsto k atTop atTop)
    (gap : Tendsto (fun n : ℕ => (k (n+1):ℝ)/(k n:ℝ)) atTop (𝓝 1))
    (u : ℕ → ℝ) (mono : Monotone u) {L : ℝ}
    (rate : Tendsto (fun n : ℕ => u (k n)/(k n:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => u n/n) atTop (𝓝 L) := by
  apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div u L mono
  intro a ha
  refine ⟨k,?_,kt,rate⟩
  filter_upwards [gap.eventually_lt_const ha,kt.eventually (eventually_gt_atTop 0)] with n hn kp
  exact ((div_lt_iff₀ (show 0<(k n:ℝ) by exact_mod_cast kp)).1 hn).le

end Takagi
