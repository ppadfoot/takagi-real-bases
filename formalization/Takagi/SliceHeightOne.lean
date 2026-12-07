import Takagi.SliceProjection
import Takagi.MixedProjections

/-! # The planar conclusion of Lemma 3.1 without projection theorems

For a mixture of ergodic dyadic CP-distributions whose slices have dimension
at least `t`, with direction laws having Fourier moments, the projected
information is at least `t` in every component and strictly larger on every
component of dimension above `t`. A projected upper bound `t` therefore
forces every component to have dimension at most `t`, and a mean entropy of
one bit forces `t = 1`. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem ofReal_le_liminf {f : ℕ → ℝ} {t : ℝ} (h : ∀ c' < t, ∀ᶠ n in atTop, c' ≤ f n) :
    ENNReal.ofReal t ≤ liminf (fun n => ENNReal.ofReal (f n)) atTop := by
  apply le_of_forall_lt; intro c hc
  have ct : c ≠ ⊤ := ne_top_of_lt hc
  have hc' : c.toReal < t := by
    rw [← ENNReal.ofReal_toReal ct] at hc
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 hc
  obtain ⟨c', h1, h2⟩ := exists_between hc'
  have hc'0 : 0 < c' := lt_of_le_of_lt ENNReal.toReal_nonneg h1
  calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal ct).symm
    _ < ENNReal.ofReal c' := (ENNReal.ofReal_lt_ofReal_iff hc'0).2 h1
    _ ≤ _ := le_liminf_of_le (by isBoundedDefault) ((h c' h2).mono fun n hn => ENNReal.ofReal_le_ofReal hn)

theorem ofReal_lt_liminf {f : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∃ c' > t, ∀ᶠ n in atTop, c' ≤ f n) :
    ENNReal.ofReal t < liminf (fun n => ENNReal.ofReal (f n)) atTop := by
  obtain ⟨c', hc', ev⟩ := h
  calc ENNReal.ofReal t < ENNReal.ofReal c' := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hc'
    _ ≤ _ := le_liminf_of_le (by isBoundedDefault) (ev.mono fun n hn => ENNReal.ofReal_le_ofReal hn)

theorem measurable_liminf_projected :
    Measurable (fun x : ℝ × PlanarLaw => liminf (fun n => ENNReal.ofReal (projectedInformation n x.1 x.2)) atTop) :=
  Measurable.liminf fun n => ENNReal.measurable_ofReal.comp (measurable_projectedInformation n)

/-- Lower bounds for the projected information of one ergodic component. -/
theorem component_liminf_bounds {P : Measure PlanarPair} (cp : DyadicCP P) (erg : Ergodic dyadicMagnify P)
    (ω : Measure ℝ) [IsProbabilityMeasure ω] (fm : FourierMoments ω) {t : ℝ} (ht : 0 < t) (t1 : t < 1)
    (hv : t ≤ cpSliceDimension P) :
    (∀ᵐ x ∂ω.prod P.fst, ENNReal.ofReal t ≤
        liminf (fun n => ENNReal.ofReal (projectedInformation n x.1 x.2)) atTop) ∧
    (t < cpEntropyDimension P → ∀ᵐ x ∂ω.prod P.fst, ENNReal.ofReal t <
        liminf (fun n => ENNReal.ofReal (projectedInformation n x.1 x.2)) atTop) := by
  letI := cp.1
  set v := cpSliceDimension P
  have typ := cp_typical_bounds cp erg
  constructor
  · apply Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd) (p := fun η =>
      ∀ a : ℝ, ENNReal.ofReal t ≤ liminf (fun n => ENNReal.ofReal (projectedInformation n a η)) atTop) _
      |>.mono fun x hx => hx x.1
    filter_upwards [typ] with η hη a
    exact ofReal_le_liminf fun c' hc' => slice_projection_lower η hη.2 a (hc'.trans_le (le_min t1.le hv))
  · intro hg
    have mR : MeasurableSet {x : ℝ × PlanarLaw | ENNReal.ofReal t <
        liminf (fun n => ENNReal.ofReal (projectedInformation n x.1 x.2)) atTop} :=
      measurableSet_lt measurable_const measurable_liminf_projected
    by_cases hvt : t < v
    · have tm : t < min 1 v := lt_min t1 hvt
      apply Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd) (p := fun η =>
        ∀ a : ℝ, ENNReal.ofReal t < liminf (fun n => ENNReal.ofReal (projectedInformation n a η)) atTop) _
        |>.mono fun x hx => hx x.1
      filter_upwards [typ] with η hη a
      refine ofReal_lt_liminf ht.le ⟨(t + min 1 v) / 2, by linarith, ?_⟩
      exact slice_projection_lower η hη.2 a (by linarith)
    · have hveq : v = t := le_antisymm (not_lt.1 hvt) hv
      obtain ⟨h0, h0pos, h0lt⟩ := exists_rat_btwn (show (0:ℝ) < cpEntropyDimension P - v by linarith)
      have inner : ∀ᵐ η ∂P.fst, ∀ᵐ a ∂ω, ENNReal.ofReal t <
          liminf (fun n => ENNReal.ofReal (projectedInformation n a η)) atTop := by
        filter_upwards [typ] with η hη
        have horiz : ∀ᵐ x ∂horizKernel η, FrostmanAt (horizKernel η) x h0 :=
          hη.1.mono fun x hx => hx h0 h0lt
        filter_upwards [slice_projection_gain η ht t1 hv (by exact_mod_cast h0pos) hη.2 horiz ω fm] with a ha
        exact ofReal_lt_liminf ht.le ha
      rw [Measure.ae_prod_iff_ae_ae mR]
      exact (Measure.ae_ae_comm (p := fun (a : ℝ) (η : PlanarLaw) => ENNReal.ofReal t <
        liminf (fun n => ENNReal.ofReal (projectedInformation n a η)) atTop) mR).2 inner


theorem projectedInformation_nonneg_le (n : ℕ) (a : ℝ) (η : PlanarLaw) :
    0 ≤ projectedInformation n a η ∧ projectedInformation n a η ≤ 1 := projectedInformation_bounds n a η

/-- The planar conclusion of Lemma 3.1: slices of dimension at least `t`, direction
laws with Fourier moments, a projected upper bound `t` and one bit of mean
entropy force `t = 1`. No projection theorem is used. -/
theorem height_one_of_slice_projection {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C]
    (W : Kernel E ℝ) [IsMarkovKernel W]
    (good : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) ∧ FourierMoments (W e))
    {t : ℝ} (ht : 0 < t) (t1 : t ≤ 1)
    (slices : ∀ᵐ e ∂ν, t ≤ cpSliceDimension (C e))
    (mean : Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.1 ∂(ν ⊗ₘ C).snd)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ e, componentProjectionTest C W n e ∂ν) ≤ t + ε) : t = 1 := by
  by_contra hne
  have tl : t < 1 := lt_of_le_of_ne t1 hne
  let κ : Kernel E (ℝ × PlanarLaw) := W ×ₖ C.fst
  let Ψ := ν ⊗ₘ κ
  have κe (e : E) : κ e = (W e).prod (C e).fst := by
    simp only [κ, Kernel.prod_apply, Kernel.fst_apply]; rfl
  let f (n : ℕ) (z : E × (ℝ × PlanarLaw)) := projectedInformation n z.2.1 z.2.2
  have mf (n : ℕ) : Measurable (f n) := (measurable_projectedInformation n).comp measurable_snd
  have fb (n : ℕ) (z : E × (ℝ × PlanarLaw)) : 0 ≤ f n z ∧ f n z ≤ 1 := projectedInformation_bounds n _ _
  have fi (n : ℕ) {m : Measure (E × (ℝ × PlanarLaw))} [IsFiniteMeasure m] : Integrable (f n) m :=
    (integrable_const (1:ℝ)).mono' (mf n).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fb n z).1]; exact (fb n z).2)
  -- the tested average is an integral against Ψ
  have avg (n : ℕ) : ∫ e, componentProjectionTest C W n e ∂ν = ∫ z, f n z ∂Ψ := by
    rw [Measure.integral_compProd (fi n)]
    apply integral_congr_ae; apply Eventually.of_forall; intro e
    change ∫ a, ∫ η, projectedInformation n a η ∂(C e).fst ∂W e = ∫ x, projectedInformation n x.1 x.2 ∂κ e
    rw [κe, integral_prod]
    exact (integrable_const (1:ℝ)).mono' (measurable_projectedInformation n).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (projectedInformation_bounds n _ _).1]
        exact (projectedInformation_bounds n _ _).2)
  let F (n : ℕ) (z : E × (ℝ × PlanarLaw)) := ENNReal.ofReal (f n z)
  have mF (n : ℕ) : Measurable (F n) := ENNReal.measurable_ofReal.comp (mf n)
  have lint (n : ℕ) : ∫⁻ z, F n z ∂Ψ = ENNReal.ofReal (∫ e, componentProjectionTest C W n e ∂ν) := by
    rw [avg, ofReal_integral_eq_lintegral_ofReal (fi n) (Eventually.of_forall fun z => (fb n z).1)]
  -- liminf of the averages
  have lim_le : liminf (fun n => ∫⁻ z, F n z ∂Ψ) atTop ≤ ENNReal.ofReal t := by
    apply ENNReal.le_of_forall_pos_le_add; intro ε hε _
    have ev := upper ε hε
    apply liminf_le_of_frequently_le' (ev.frequently.mono fun n hn => ?_)
    rw [lint]
    calc ENNReal.ofReal (∫ e, componentProjectionTest C W n e ∂ν) ≤ ENNReal.ofReal (t + ε) :=
          ENNReal.ofReal_le_ofReal hn
      _ = ENNReal.ofReal t + ε := by rw [ENNReal.ofReal_add ht.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  have fatou := (lintegral_liminf_le mF).trans lim_le
  -- pointwise lower bounds
  let G (z : E × (ℝ × PlanarLaw)) := liminf (fun n => F n z) atTop
  have mG : Measurable G := Measurable.liminf mF
  have comp := good.and slices
  have lower : ∀ᵐ z ∂Ψ, ENNReal.ofReal t ≤ G z := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_le measurable_const mG)
    filter_upwards [comp] with e he
    rw [κe]
    exact (component_liminf_bounds he.1.1 he.1.2.1 (W e) he.1.2.2 ht tl he.2).1
  -- components of dimension above t are negligible
  have gmeas : Measurable (fun e => cpEntropyDimension (C e)) := by
    have md := (measurable_dyadic_one_entropy 2).stronglyMeasurable.integral_kernel (κ := C.fst)
    exact md.measurable.div_const _
  have small : ∀ᵐ e ∂ν, cpEntropyDimension (C e) ≤ t := by
    by_contra hbad
    have pos : ν {e | t < cpEntropyDimension (C e)} ≠ 0 := by
      rw [ae_iff] at hbad
      simpa only [not_le] using hbad
    have freq : ∃ᵐ z ∂Ψ, ENNReal.ofReal t ≠ G z := by
      intro hall
      simp only [ne_eq, not_not] at hall
      have hall' := Measure.ae_ae_of_ae_compProd hall
      apply pos
      apply measure_zero_iff_ae_nmem.2
      filter_upwards [comp, hall'] with e he heq
      intro hlt
      have strict := (component_liminf_bounds he.1.1 he.1.2.1 (W e) he.1.2.2 ht tl he.2).2 hlt
      rw [← κe] at strict
      have bad : ∀ᵐ x ∂κ e, False := (strict.and heq).mono fun x hx => hx.1.ne hx.2
      obtain ⟨_, h⟩ := bad.exists
      exact h
    have strict := lintegral_strict_mono_of_ae_le_of_frequently_ae_lt mG.aemeasurable
      (by simp) lower freq
    simp only [lintegral_const, measure_univ, mul_one] at strict
    exact absurd (strict.trans_le fatou) (lt_irrefl _)
  -- mean entropy
  obtain ⟨B, hB⟩ := dyadic_one_bounded 2
  let H (p : PlanarPair) := dyadicEntropy 1 p.1
  have mh : Measurable H := (measurable_dyadic_one_entropy 2).comp measurable_fst
  have int : Integrable (fun p : E × PlanarPair => H p.2) (ν ⊗ₘ C) :=
    (integrable_const B).mono' (mh.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun p => hB p.2.1)
  have eH e : (∫ p, H p ∂C e) = ∫ η, dyadicEntropy 1 η ∂(C e).fst :=
    (integral_map measurable_fst.aemeasurable (measurable_dyadic_one_entropy 2).aestronglyMeasurable).symm
  have eq : (∫ p, H p ∂(ν ⊗ₘ C).snd) = ∫ e, (∫ η, dyadicEntropy 1 η ∂(C e).fst) ∂ν := by
    rw [← funext eH]
    exact (integral_map measurable_snd.aemeasurable mh.aestronglyMeasurable).trans (Measure.integral_compProd int)
  have ig : Integrable (fun e => ∫ η, dyadicEntropy 1 η ∂(C e).fst) ν := by
    have := (integrable_const B).mono' (μ := ν)
      mh.stronglyMeasurable.integral_kernel.aestronglyMeasurable (Eventually.of_forall fun e =>
      (norm_integral_le_of_norm_le_const (μ := C e) (Eventually.of_forall fun p => hB p.1)).trans_eq (by simp))
    rwa [funext eH] at this
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bound : ∫ e, (∫ η, dyadicEntropy 1 η ∂(C e).fst) ∂ν ≤ t * Real.log 2 := by
    calc ∫ e, (∫ η, dyadicEntropy 1 η ∂(C e).fst) ∂ν ≤ ∫ _e, t * Real.log 2 ∂ν := by
          apply integral_mono_ae ig (integrable_const _)
          filter_upwards [small] with e he
          have := (div_le_iff₀ l2).1 he
          exact this
      _ = t * Real.log 2 := by simp
  have e2 : (∫ p, dyadicEntropy 1 p.1 ∂(ν ⊗ₘ C).snd) = ∫ p, H p ∂(ν ⊗ₘ C).snd := rfl
  have : Real.log 2 ≤ t * Real.log 2 := mean.trans (by rw [e2, eq]; exact bound)
  nlinarith

end Takagi
