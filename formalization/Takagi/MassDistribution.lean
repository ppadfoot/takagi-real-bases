import Takagi.MeasureUpper

/-! The mass-distribution step, adapted from the author's Weierstrass
formalization. The small-radius threshold may depend on the center. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- A common small-scale ball bound on a positive-mass subset implies the
Hausdorff lower bound. The extended radii include zero, for singleton covers. -/
theorem le_dimH_from_uniform_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    {E : Set X} (hE : μ E ≠ 0) (s : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε)
    (hmass : ∀ x ∈ E, ∀ r : ℝ≥0∞, r ≤ ε →
      μ (EMetric.closedBall x r) ≤ r ^ (s : ℝ)) : (s : ℝ≥0∞) ≤ dimH E := by
  have dominated : μ.restrict E ≤ μH[(s:ℝ)] := by
    apply Measure.le_hausdorffMeasure _ _ ε hε
    intro A hA
    calc
      μ.restrict E A ≤ μ.restrict E (closure A) := measure_mono subset_closure
      _ = μ (closure A ∩ E) := Measure.restrict_apply isClosed_closure.measurableSet
      _ ≤ (EMetric.diam A) ^ (s:ℝ) := by
        by_cases h : (closure A ∩ E).Nonempty
        · obtain ⟨x,hx,hxE⟩ := h
          apply le_trans (measure_mono (t := EMetric.closedBall x (EMetric.diam A)) ?_)
            (hmass x hxE _ hA)
          intro y hy
          change edist y x ≤ EMetric.diam A
          rw [← EMetric.diam_closure]
          exact EMetric.edist_le_diam_of_mem hy.1 hx
        · simp [Set.not_nonempty_iff_eq_empty.mp h]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  have hd := dominated E
  rw [Measure.restrict_apply_self] at hd
  exact ne_of_gt ((pos_iff_ne_zero.mpr hE).trans_le hd)

/-- Applying the preceding argument on one of countably many scales allows
the starting threshold to depend on the center. -/
theorem le_dimH_from_ae_eventual_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    {G : Set X} (hG : μ G ≠ 0) (s : ℝ≥0)
    (eps : ℕ → ℝ≥0∞) (hpos : ∀ n, 0 < eps n)
    (hmass : ∀ᵐ x ∂μ, x ∈ G → ∃ n, ∀ r : ℝ≥0∞, r ≤ eps n →
      μ (EMetric.closedBall x r) ≤ r ^ (s : ℝ)) :
    (s : ℝ≥0∞) ≤ dimH G := by
  let E (n : ℕ) := {x ∈ G | ∀ r : ℝ≥0∞, r ≤ eps n →
    μ (EMetric.closedBall x r) ≤ r ^ (s : ℝ)}
  have cover : G ≤ᵐ[μ] (⋃ n, E n) := by
    filter_upwards [hmass] with x hx
    intro hxG
    obtain ⟨n,hn⟩ := hx hxG
    exact mem_iUnion.mpr ⟨n, hxG, hn⟩
  have hu : μ (⋃ n, E n) ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hG).trans_le (measure_mono_ae cover))
  obtain ⟨n,hn⟩ : ∃ n, μ (E n) ≠ 0 := by
    by_contra! h
    exact hu (measure_iUnion_null h)
  exact (le_dimH_from_uniform_mass μ hn s (hpos n) fun _ hx => hx.2).trans
    (dimH_mono fun _ hx => hx.1)

private theorem open_ball_mass_eventually {μ : Measure ℂ} {x : ℂ} {s d : ℝ}
    (hd : Tendsto (fun r : ℝ => Real.log (μ (Metric.ball x r)).toReal / Real.log r)
      (𝓝[>] 0) (𝓝 d)) (hs : s < d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (Metric.ball x r)).toReal ≤ r ^ s := by
  filter_upwards [hd.eventually (eventually_gt_nhds hs), Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
    with r hr hr01
  by_cases hm : (μ (Metric.ball x r)).toReal = 0
  · rw [hm]
    exact Real.rpow_nonneg hr01.1.le _
  · have hpos := (ENNReal.toReal_nonneg (a := μ (Metric.ball x r))).lt_of_ne' hm
    apply (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hr01.1 _)).mp
    rw [Real.log_rpow hr01.1]
    exact ((lt_div_iff_of_neg (Real.log_neg hr01.1 hr01.2)).mp hr).le

private theorem closed_ball_mass_of_open_bounds (μ : Measure ℂ) [IsFiniteMeasure μ]
    (x : ℂ) {s δ r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hrδ : r < δ)
    (hb : ∀ a ∈ Ioo 0 δ, (μ (Metric.ball x a)).toReal ≤ a ^ s) :
    μ (EMetric.closedBall x (ENNReal.ofReal r)) ≤ ENNReal.ofReal r ^ s := by
  rw [Metric.emetric_closedBall hr, ENNReal.ofReal_rpow_of_nonneg hr hs]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Metric.closedBall x r))]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => (μ (Metric.closedBall x r)).toReal)
    (b := 𝓝[>] r) tendsto_const_nhds
    ((Real.continuous_rpow_const hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT hrδ] with a ha
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Metric.closedBall_subset_ball ha.1))).trans (hb a ⟨hr.trans_lt ha.1, ha.2⟩)

/-- For a finite Borel measure on the plane, every set with positive outer mass
has Hausdorff dimension at least the exact dimension of the measure. -/
theorem le_dimH_of_lower_ball_law {μ : Measure ℂ} [IsFiniteMeasure μ] {d : ℝ}
    (hd : ∀ s : ℝ, 0 ≤ s → s < d → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (μ (Metric.ball x r)).toReal ≤ r^s) {G : Set ℂ} (hG : μ G ≠ 0) : ENNReal.ofReal d ≤ dimH G := by
  by_contra! h
  obtain ⟨v, h₁, h₂⟩ := exists_between h
  lift v to ℝ≥0 using h₂.ne_top
  have hdpos := ENNReal.ofReal_pos.mp ((zero_le _).trans_lt h₂)
  have hvd : (v : ℝ) < d := by
    simpa only [ENNReal.coe_toReal,ENNReal.toReal_ofReal hdpos.le] using
      (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top ENNReal.ofReal_ne_top).mpr h₂
  have hv : (v : ℝ≥0∞) ≤ dimH G := by
    let q : ℝ := 1/2
    have hq : 0 < q := by norm_num [q]
    have hq' : q < 1 := by norm_num [q]
    apply le_dimH_from_ae_eventual_mass μ hG v (fun n => ENNReal.ofReal (q^n))
      (fun n => ENNReal.ofReal_pos.mpr (pow_pos hq _))
    filter_upwards [hd v v.2 hvd] with x hh
    intro _
    obtain ⟨δ, hδ, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hq'
    refine ⟨n, ?_⟩
    intro R hR
    have hRfin := (hR.trans_lt ENNReal.ofReal_lt_top).ne
    have hR' : R.toReal < δ :=
      ((ENNReal.toReal_le_toReal hRfin ENNReal.ofReal_ne_top).mpr hR).trans_lt
        (by simpa only [ENNReal.toReal_ofReal (pow_pos hq n).le] using hn)
    have res := closed_ball_mass_of_open_bounds μ x v.2 ENNReal.toReal_nonneg hR'
      (fun a ha => hb ha)
    rwa [ENNReal.ofReal_toReal hRfin] at res
  exact (not_lt_of_ge hv) h₁

theorem ExactDimensional.le_dimH_of_positive_mass {μ : Measure ℂ} [IsFiniteMeasure μ]
    {d : ℝ} (hd : ExactDimensional μ d) {G : Set ℂ} (hG : μ G ≠ 0) :
    ENNReal.ofReal d ≤ dimH G :=
  le_dimH_of_lower_ball_law (fun _ _ hs ↦ hd.mono (fun _ h ↦ open_ball_mass_eventually h hs)) hG

/-- The normalized pushforward gives the graph outer mass one on every
bounded parameter set having nonempty interior. -/
theorem graphMeasure_self {b lam : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1)
    (phase : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) (hbd : Bornology.IsBounded I) :
    graphMeasure b lam phase I (graph b lam phase I) = 1 := by
  letI := graphMeasure_probability (b:=b) hl h1 phase hi hbd
  refine le_antisymm ((measure_mono (subset_univ _)).trans (measure_univ.le)) ?_
  have h := Measure.le_map_apply_image (μ := (volume I)⁻¹ • volume.restrict I)
    (graphMap_continuous hl h1 b phase).measurable.aemeasurable I
  rw [Measure.smul_apply, Measure.restrict_apply_self, smul_eq_mul,
    ENNReal.inv_mul_cancel (Measure.measure_pos_of_nonempty_interior volume hi).ne'
      (hbd.measure_lt_top (μ := volume)).ne] at h
  exact h

/-- On a bounded interval, the lower local ball estimate missing from Theorem A
suffices for both of its conclusions, including the graph lower bound. -/
theorem supercritical_conclusions_iff_lower {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam)
    (h1 : lam < 1) (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty)
    (hI : Bornology.IsBounded I) :
    let d := 2 + Real.log lam / Real.log b
    (dimH (graph b lam p I) = ENNReal.ofReal d ∧ ExactDimensional (graphMeasure b lam p I) d) ↔
      ∀ᵐ z ∂graphMeasure b lam p I, ∀ s : ℝ, s < d → ∀ᶠ r : ℝ in 𝓝[>] 0,
        s ≤ Real.log ((graphMeasure b lam p I) (Metric.ball z r)).toReal / Real.log r := by
  constructor
  · intro h
    exact (graphMeasure_exact_iff_lower hb hs h1 p hi hI).mp h.2
  · intro h
    have hex := (graphMeasure_exact_iff_lower hb hs h1 p hi hI).mpr h
    have hl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
    letI := graphMeasure_probability (b:=b) hl.le h1 p hi hI
    have full := graphMeasure_self (b:=b) hl.le h1 p hi hI
    exact ⟨le_antisymm (graph_dim_supercritical_upper hb hs h1 p I)
      (hex.le_dimH_of_positive_mass (full ▸ one_ne_zero)), hex⟩

end Takagi
