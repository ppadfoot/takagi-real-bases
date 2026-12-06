import Takagi.SimilarityEntropy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The ambient dimension bound for a scalar stationary observable. The
centres are sampled from a possibly singular branch law. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ProbabilityTheory Topology

private theorem ae_scalar_mass_lower (ν : Measure ℝ) [IsProbabilityMeasure ν] {R q : ℝ}
    (hR : 0<R) (hq : 0<q) (h1 : q<1) :
    ∀ᵐ z ∂ν, ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      R*q^n ≤ (k:ℝ)*(ν (closedBall z (R*q^n))).toReal := by
  let r (n : ℕ) := R*q^n
  have pos (n : ℕ) : 0<r n := mul_pos hR (pow_pos hq n)
  have small : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).const_mul R,
      Eventually.of_forall pos⟩
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume ν,Measure.rnDeriv_lt_top volume ν,
    ae_positive_balls ν] with z lim fin balls
  have h := (ENNReal.continuousAt_toReal fin.ne).tendsto.comp (lim.comp small)
  obtain ⟨k,hk⟩ := exists_nat_gt ((volume.rnDeriv ν z).toReal)
  refine ⟨k,?_⟩
  filter_upwards [h.eventually_lt_const hk] with n hn
  change (volume (closedBall z (r n))/ν (closedBall z (r n))).toReal < (k:ℝ) at hn
  rw [ENNReal.toReal_div,Real.volume_closedBall,ENNReal.toReal_ofReal (by linarith [pos n])] at hn
  have p := ENNReal.toReal_pos ((balls _ (pos n)).trans_le (measure_mono ball_subset_closedBall)).ne' (measure_ne_top ν _)
  have H := (div_lt_iff₀ p).1 hn
  change r n≤_
  linarith [pos n]

/-- Every common scalar geometric mass rate in a properly sampled branch
process lies between zero and log(1/q). -/
theorem scalar_rate_bounds {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} [IsProbabilityMeasure μ] (m : Measure S) [IsFiniteMeasure m]
    (ρ ν : Kernel S ℝ) [IsFiniteKernel ρ] [IsMarkovKernel ν] (dom : ∀ a, ρ a≤ν a)
    (s : X → S) (Z : X → ℝ) (ms : Measurable s) (mz : Measurable Z)
    (joint : μ.map (fun x => (s x,Z x))=m ⊗ₘ ρ)
    {R q L : ℝ} (hR : 0<R) (hq : 0<q) (h1 : q<1)
    (rate : ∀ᵐ x ∂μ, (∀ n : ℕ, 0<ν (s x) (closedBall (Z x) (R*q^n))) ∧
      Tendsto (fun n : ℕ => -Real.log (ν (s x) (closedBall (Z x) (R*q^n))).toReal/n) atTop (𝓝 L)) :
    0≤L ∧ L≤ -Real.log q := by
  let v (n : ℕ) (z : S × ℝ) := (ν z.1 (closedBall z.2 (R*q^n))).toReal
  let A (z : S × ℝ) := ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, R*q^n≤(k:ℝ)*v n z
  have mA : MeasurableSet {z | A z} := by
    simp only [A,eventually_atTop,setOf_exists,setOf_forall]
    exact MeasurableSet.iUnion (fun k => MeasurableSet.iUnion (fun N =>
      MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun _ : N≤n => measurableSet_le
        measurable_const (measurable_const.mul (measurable_ball_kernel ν _).ennreal_toReal)))))
  have each (a : S) : ∀ᵐ z ∂ρ a, A (a,z) := (Measure.absolutelyContinuous_of_le (dom a)).ae_le
    (ae_scalar_mass_lower (ν a) hR hq h1)
  have H := Measure.ae_compProd_of_ae_ae (μ := m) mA (Eventually.of_forall each)
  rw [←joint,ae_map_iff (ms.prodMk mz).aemeasurable mA] at H
  obtain ⟨x,⟨k,ev⟩,hp,lim⟩ := (H.and rate).exists
  let v' (n : ℕ) := v n (s x,Z x)
  have vp (n : ℕ) : 0<v' n := ENNReal.toReal_pos (hp n).ne' (measure_ne_top _ _)
  have vk (n : ℕ) : v' n≤1 := (ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (by simpa using (prob_le_one : ν (s x) (closedBall (Z x) (R*q^n))≤1)))
  change Tendsto (fun n : ℕ => -Real.log (v' n)/n) atTop (𝓝 L) at lim
  refine ⟨ge_of_tendsto lim (Eventually.of_forall (fun n => div_nonneg
    (neg_nonneg.2 (Real.log_nonpos (vp n).le (vk n))) (Nat.cast_nonneg n))),?_⟩
  have hk : 0<(k:ℝ) := by
    obtain ⟨n,hn⟩ := ev.exists
    exact pos_of_mul_pos_left ((mul_pos hR (pow_pos hq n)).trans_le hn) (vp n).le
  have lim' : Tendsto (fun n : ℕ => (Real.log k-Real.log R)/n-Real.log q) atTop (𝓝 (-Real.log q)) := by
    simpa using (tendsto_const_nhds (x := Real.log (k:ℝ)-Real.log R)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.sub_const (Real.log q)
  apply le_of_tendsto_of_tendsto lim lim'
  filter_upwards [ev,eventually_gt_atTop 0] with n hn npos
  have logle := Real.log_le_log (mul_pos hR (pow_pos hq n)) hn
  change Real.log (R*q^n)≤Real.log ((k:ℝ)*v' n) at logle
  rw [Real.log_mul hR.ne' (pow_pos hq n).ne',Real.log_pow,Real.log_mul hk.ne' (vp n).ne'] at logle
  have np : 0<(n:ℝ) := by exact_mod_cast npos
  apply (div_le_iff₀ np).2
  rw [sub_mul,div_mul_cancel₀ _ np.ne']; linarith only [logle]

end Takagi
