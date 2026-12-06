import Takagi.RandomPrefixInformation
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! A probability kernel used to predict a finite observation can improve
its realised log score over the true conditional law by at most one nat
in mean positive part. The bound is independent of the alphabet size. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem subprobability_likelihood_bound {Ω S J : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {j : Ω → J} (ms : Measurable s) (mj : Measurable j)
    (κ q : Kernel S J) [IsMarkovKernel κ] [IsFiniteKernel q] (cap : ∀ a, q a univ≤1)
    (joint : μ.map (fun x => (s x,j x))=μ.map s ⊗ₘ κ) :
    let ratio (x : Ω) := (q (s x) {j x})/(κ (s x) {j x})
    Integrable (fun x => (ratio x).toReal) μ ∧ (∫ x, (ratio x).toReal ∂μ)≤1 := by
  intro ratio
  letI : IsProbabilityMeasure (μ.map s) := isProbabilityMeasure_map ms.aemeasurable
  let f (z : S × J) := q z.1 {z.2}/κ z.1 {z.2}
  have mf : Measurable f := measurable_from_prod_countable fun i =>
    (q.measurable_coe (measurableSet_singleton i)).div (κ.measurable_coe (measurableSet_singleton i))
  have mr : Measurable ratio := mf.comp (ms.prodMk mj)
  have cost (a : S) : (∫⁻ i, f (a,i) ∂κ a) ≤ 1 := by
    rw [lintegral_countable']
    calc
      _ ≤ ∑' i : J, q a {i} := ENNReal.tsum_le_tsum fun i => by
        dsimp [f]
        by_cases h : κ a {i}=0
        · simp [h]
        · exact (ENNReal.div_mul_cancel h (measure_ne_top _ _)).le
      _ ≤ 1 := by
        have e := lintegral_countable' (μ := q a) (fun _ => (1:ℝ≥0∞))
        exact (by simpa using e.symm : (∑' i : J, q a {i})=q a univ).le.trans (cap a)
  have bound : (∫⁻ x, ratio x ∂μ) ≤ 1 := by
    change (∫⁻ x, f (s x,j x) ∂μ) ≤ 1
    rw [←lintegral_map mf (ms.prodMk mj),joint,Measure.lintegral_compProd mf]
    exact (lintegral_mono cost).trans_eq (by simp)
  have fin := bound.trans_lt (by simp : (1:ℝ≥0∞)<⊤)
  refine ⟨integrable_toReal_of_lintegral_ne_top mr.aemeasurable fin.ne,?_⟩
  rw [integral_toReal mr.aemeasurable (ae_lt_top' mr.aemeasurable fin.ne)]
  exact (ENNReal.toReal_mono (by simp) bound).trans_eq (by simp)

theorem conditional_likelihood_bound {Ω S J : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {j : Ω → J} (ms : Measurable s) (mj : Measurable j)
    (κ q : Kernel S J) [IsMarkovKernel κ] [IsMarkovKernel q]
    (joint : μ.map (fun x => (s x,j x))=μ.map s ⊗ₘ κ) :
    let ratio (x : Ω) := (q (s x) {j x})/(κ (s x) {j x})
    Integrable (fun x => (ratio x).toReal) μ ∧ (∫ x, (ratio x).toReal ∂μ)≤1 :=
  subprobability_likelihood_bound μ ms mj κ q (fun _ => prob_le_one) joint

/-- The predictor and the true law are evaluated on the same realised
symbol. This pointwise comparison handles both signs of their log ratio. -/
theorem deficit_le_likelihood {p q : ℝ≥0∞} (hp : p≠0) (hq : q≠0) (fp : p≠⊤) (fq : q≠⊤)
    (t : ℝ) {L : ℝ} (pos : 0<L) :
    max 0 (t-(-Real.log q.toReal)/L) ≤
      max 0 (t-(-Real.log p.toReal)/L)+(q/p).toReal/L := by
  have pp := ENNReal.toReal_pos hp fp
  have qp := ENNReal.toReal_pos hq fq
  have h := Real.log_le_self (div_nonneg qp.le pp.le)
  rw [Real.log_div qp.ne' pp.ne'] at h
  rw [ENNReal.toReal_div]
  apply max_le
  · exact add_nonneg (le_max_left _ _) (div_nonneg (div_nonneg qp.le pp.le) pos.le)
  · have := div_le_div_of_nonneg_right h pos.le
    rw [sub_div] at this
    simp only [neg_div,sub_neg_eq_add] at *
    linarith only [this,le_max_right 0 (t+Real.log p.toReal/L)]


/-- Removing part of the observed state costs at most 1/L in the mean
positive information deficit of a length-L finite observation. -/
theorem coarsened_information_deficit {Ω S J : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {j : Ω → J} (ms : Measurable s) (mj : Measurable j)
    (κ q : Kernel S J) [IsMarkovKernel κ] [IsMarkovKernel q]
    (joint : μ.map (fun x => (s x,j x))=μ.map s ⊗ₘ κ)
    (pos : ∀ᵐ x ∂μ, κ (s x) {j x}≠0 ∧ q (s x) {j x}≠0) {L t : ℝ} (hL : 0<L) (ht : 0≤t) :
    let D (K : Kernel S J) (x : Ω) := max 0 (t-(-Real.log ((K (s x)).real {j x}))/L)
    (∫ x, D q x ∂μ) ≤ (∫ x, D κ x ∂μ)+1/L := by
  intro D
  have intD (K : Kernel S J) [IsMarkovKernel K] : Integrable (D K) μ := by
    have mass : Measurable (fun z : S × J => K z.1 {z.2}) :=
      measurable_from_prod_countable (fun i => K.measurable_coe (measurableSet_singleton i))
    have m : Measurable (D K) := measurable_const.max (measurable_const.sub
      ((Real.measurable_log.comp (mass.comp (ms.prodMk mj)).ennreal_toReal).neg.div_const _))
    apply (integrable_const t).mono' m.aestronglyMeasurable
    apply Eventually.of_forall; intro x
    have p : (K (s x)).real {j x} ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left 0 _)]
    exact max_le ht (sub_le_self _ (div_nonneg (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg p)) hL.le))
  obtain ⟨ii,cap⟩ := conditional_likelihood_bound μ ms mj κ q joint
  have bound := integral_mono_ae (intD q) ((intD κ).add (ii.div_const L))
    (pos.mono (fun x hp => deficit_le_likelihood hp.1 hp.2 (measure_ne_top _ _) (measure_ne_top _ _) t hL))
  refine bound.trans ?_
  simp only [Pi.add_apply,integral_add (intD κ) (ii.div_const L),integral_div]
  exact add_le_add_left (div_le_div_of_nonneg_right cap hL.le) _

end Takagi
