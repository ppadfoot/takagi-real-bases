import Takagi.ScalarLocalDimension
import Takagi.PlanarProjection

/-! Exact scalar dimension passes to normalized, absolutely continuous
pieces, including singular source measures on the line. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

private theorem dyadic_mass_comparison (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂ν, ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      μ.real (closedBall x (((2:ℝ)⁻¹)^n)) ≤ c * ν.real (closedBall x (((2:ℝ)⁻¹)^n)) := by
  let r (n : ℕ) := ((2:ℝ)⁻¹)^n
  have sm : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),Eventually.of_forall fun n => (show 0<r n from pow_pos (by norm_num) n)⟩
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ ν,Measure.rnDeriv_lt_top μ ν,ae_positive_balls ν] with x lim fin pos
  let c := (μ.rnDeriv ν x).toReal+1
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  have small := ((ENNReal.continuousAt_toReal fin.ne).tendsto.comp (lim.comp sm)).eventually_lt_const
    (show (μ.rnDeriv ν x).toReal < c by dsimp [c]; linarith)
  filter_upwards [small] with n hn
  change (μ (closedBall x (r n))/ν (closedBall x (r n))).toReal < c at hn
  rw [ENNReal.toReal_div] at hn
  have nz := ENNReal.toReal_pos ((pos _ (show 0<r n by positivity)).trans_le (measure_mono ball_subset_closedBall)).ne' (measure_ne_top ν _)
  exact ((div_lt_iff₀ nz).1 hn).le

/-- An absolutely continuous scalar probability inherits exact local
dimension from its reference law. Both ball ratios are compared on the
same dyadic sequence at points sampled from the piece. -/
theorem localProjectionRate_of_absolutelyContinuous (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ac : ν ≪ μ) {t : ℝ} (dim : localProjectionRate μ t) : localProjectionRate ν t := by
  let q := (2:ℝ)⁻¹
  have qp : 0<q := by norm_num [q]
  have q1 : q<1 := by norm_num [q]
  have lp : -Real.log q ≠ 0 := (neg_pos.2 (Real.log_neg qp q1)).ne'
  filter_upwards [ac.ae_le dim,ac.ae_le (ae_positive_balls μ),ae_positive_balls ν,
    dyadic_mass_comparison μ ν,ac.ae_le (dyadic_mass_comparison ν μ)] with x hd pm pn h1 h2
  obtain ⟨A,Ap,aa⟩ := h1
  obtain ⟨B,Bp,bb⟩ := h2
  let M n := μ.real (closedBall x (q^n))
  let N n := ν.real (closedBall x (q^n))
  have pos (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (p : ∀ r>0, 0<ξ (ball x r)) (n : ℕ) :
      0 < ξ.real (closedBall x (q^n)) := ENNReal.toReal_pos
    ((p _ (pow_pos qp n)).trans_le (measure_mono ball_subset_closedBall)).ne' (measure_ne_top _ _)
  have rate := closed_rate_of_local_dimension μ x qp q1 pm hd
  have upper := rate.add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log A))
  have lower := rate.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log B))
  rw [add_zero] at upper; rw [sub_zero] at lower
  have limit : Tendsto (fun n : ℕ => -Real.log (N n)/n) atTop (𝓝 (t*(-Real.log q))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    · filter_upwards [bb,eventually_gt_atTop (0:ℕ)] with n hn hp
      have h := Real.log_le_log (pos ν pn n) hn
      rw [Real.log_mul Bp.ne' (pos μ pm n).ne'] at h
      change -Real.log (M n)/n - Real.log B/n ≤ _
      rw [←sub_div]; exact div_le_div_of_nonneg_right (by change _ ≤ -Real.log (N n); change _ ≤ Real.log B + Real.log (M n) at h; linarith) (Nat.cast_nonneg _)
    · filter_upwards [aa,eventually_gt_atTop (0:ℕ)] with n hn hp
      have h := Real.log_le_log (pos μ pm n) hn
      rw [Real.log_mul Ap.ne' (pos ν pn n).ne'] at h
      change _ ≤ -Real.log (M n)/n + Real.log A/n
      rw [←add_div]; exact div_le_div_of_nonneg_right (by change -Real.log (N n) ≤ _; change Real.log (M n) ≤ Real.log A + Real.log (N n) at h; linarith) (Nat.cast_nonneg _)
  have H := dimension_of_geometric_rate ν x zero_lt_one qp q1
    (fun n => (pn _ (mul_pos zero_lt_one (pow_pos qp n))).trans_le (measure_mono ball_subset_closedBall))
    (by simpa only [one_mul] using limit)
  simpa only [mul_div_cancel_right₀ _ lp] using H

/-- The affine chart used by the normalized scalar projection preserves
the local dimension at the corresponding individual point. -/
theorem affine_scalar_dimension_at (ν : Measure ℝ) [IsProbabilityMeasure ν] (x c : ℝ) {D t : ℝ} (dp : 0<D)
    (pos : ∀ r>0, 0<ν (ball x r))
    (rate : Tendsto (fun r : ℝ => Real.log (ν.real (ball x r))/Real.log r) (𝓝[>] 0) (𝓝 t)) :
    let T (y : ℝ) := (y-c)/D
    Tendsto (fun r : ℝ => Real.log ((ν.map T).real (ball (T x) r))/Real.log r) (𝓝[>] 0) (𝓝 t) := by
  intro T
  have mt : Measurable T := (measurable_id.sub_const _).div_const _
  letI : IsProbabilityMeasure (ν.map T) := isProbabilityMeasure_map mt.aemeasurable
  let q := (2:ℝ)⁻¹
  have qp : 0<q := by norm_num [q]
  have q1 : q<1 := by norm_num [q]
  have eq (r : ℝ) : (ν.map T) (closedBall (T x) (D⁻¹*r)) = ν (closedBall x r) := by
    rw [Measure.map_apply mt measurableSet_closedBall]
    congr 1; ext y
    change |(y-c)/D-(x-c)/D| ≤ D⁻¹*r ↔ |y-x| ≤ r
    rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos dp,(div_le_iff₀ dp)]
    field_simp [dp.ne']
  have lim := closed_rate_of_local_dimension ν x qp q1 pos rate
  have H := dimension_of_geometric_rate (ν.map T) (T x) (inv_pos.mpr dp) qp q1
    (fun n => (eq (q^n)).symm ▸ (pos _ (pow_pos qp n)).trans_le (measure_mono ball_subset_closedBall))
    (by simpa only [eq] using lim)
  simpa only [mul_div_cancel_right₀ _ (neg_pos.2 (Real.log_neg qp q1)).ne'] using H

/-- Componentwise exact scalar dimension gives the local rate and positive
balls at the realized output of a joint conditional law. The event used
for disintegration involves only countably many radii. -/
theorem sample_of_scalar_dimension {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {y : Ω → ℝ} (ms : Measurable s) (my : Measurable y)
    (κ : Kernel S ℝ) [IsMarkovKernel κ] (joint : μ.map (fun x => (s x,y x)) = μ.map s ⊗ₘ κ)
    {t : ℝ} (typ : ∀ᵐ u ∂μ.map s, localProjectionRate (κ u) t) :
    ∀ᵐ x ∂μ, (∀ r>0, 0<κ (s x) (ball (y x) r)) ∧
      Tendsto (fun r : ℝ => Real.log ((κ (s x)).real (ball (y x) r))/Real.log r) (𝓝[>] 0) (𝓝 t) := by
  let q := (2:ℝ)⁻¹
  have qp : 0<q := by norm_num [q]
  have q1 : q<1 := by norm_num [q]
  let F (n : ℕ) (p : S × ℝ) := -Real.log ((κ p.1).real (closedBall p.2 (q^n)))/(n:ℝ)
  let A (p : S × ℝ) := (∀ n : ℕ, 0<κ p.1 (closedBall p.2 (q^n))) ∧ Tendsto (fun n => F n p) atTop (𝓝 (t*(-Real.log q)))
  have mf n : Measurable (F n) := (measurable_ball_kernel κ (q^n)).ennreal_toReal.log.neg.div_const _
  have mem : MeasurableSet {p : S × ℝ | ∀ n : ℕ, 0<κ p.1 (closedBall p.2 (q^n))} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun n : ℕ => measurableSet_lt measurable_const (measurable_ball_kernel κ (q^n))
  have meas : MeasurableSet {p | A p} := mem.inter (measurableSet_tendsto _ mf)
  have pA : ∀ᵐ p ∂μ.map s ⊗ₘ κ, A p := by
    apply Measure.ae_compProd_of_ae_ae meas
    filter_upwards [typ] with u hu
    filter_upwards [hu,ae_positive_balls (κ u)] with x hx pos
    exact ⟨fun n => (pos _ (pow_pos qp n)).trans_le (measure_mono ball_subset_closedBall),closed_rate_of_local_dimension _ x qp q1 pos hx⟩
  rw [←joint] at pA
  filter_upwards [ae_of_ae_map (ms.prodMk my).aemeasurable pA] with x hx
  have lim := dimension_of_geometric_rate (κ (s x)) (y x) zero_lt_one qp q1
    (by simpa only [one_mul] using hx.1) (by simpa only [one_mul] using hx.2)
  refine ⟨?_,by simpa only [mul_div_cancel_right₀ _ (neg_pos.2 (Real.log_neg qp q1)).ne'] using lim⟩
  intro r rp
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one qp.le q1).eventually_lt_const rp).exists
  exact (hx.1 n).trans_le (measure_mono (closedBall_subset_ball hn))

/-- Exact dimension of a scalar kernel is a measurable predicate on its
state. It is enough to test the countable dyadic closed-ball sequence. -/
theorem measurableSet_localProjectionRate {S : Type*} [MeasurableSpace S]
    (κ : Kernel S ℝ) [IsMarkovKernel κ] (t : ℝ) : MeasurableSet {v | localProjectionRate (κ v) t} := by
  let q := (2:ℝ)⁻¹
  have qp : 0<q := by norm_num [q]
  have q1 : q<1 := by norm_num [q]
  let F (n : ℕ) (p : S × ℝ) := -Real.log ((κ p.1).real (closedBall p.2 (q^n)))/(n:ℝ)
  let A := {p : S × ℝ | Tendsto (fun n => F n p) atTop (𝓝 (t*(-Real.log q)))}
  have mf n : Measurable (F n) := (measurable_ball_kernel κ (q^n)).ennreal_toReal.log.neg.div_const _
  have mem : MeasurableSet A := measurableSet_tendsto _ mf
  have eq : {v | localProjectionRate (κ v) t} = {v | κ v ((Prod.mk v) ⁻¹' Aᶜ) = 0} := by
    ext v; change localProjectionRate (κ v) t ↔ κ v ((Prod.mk v) ⁻¹' Aᶜ) = 0
    rw [←show (∀ᵐ y ∂κ v, (v,y)∈A) ↔ κ v ((Prod.mk v) ⁻¹' Aᶜ) = 0 from ae_iff]
    apply Filter.eventually_congr
    filter_upwards [ae_positive_balls (κ v)] with y h
    constructor
    · exact closed_rate_of_local_dimension _ _ qp q1 h
    · intro p
      have H := dimension_of_geometric_rate (κ v) y zero_lt_one qp q1
        (fun n => (h _ (mul_pos zero_lt_one (pow_pos qp n))).trans_le (measure_mono ball_subset_closedBall))
        (by simpa only [one_mul] using p)
      simpa only [mul_div_cancel_right₀ _ (neg_pos.2 (Real.log_neg qp q1)).ne'] using H
  rw [eq]
  exact (Kernel.measurable_kernel_prodMk_left (κ := κ) mem.compl) (measurableSet_singleton 0)

end Takagi
