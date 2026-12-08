import Takagi.HColumns
import Takagi.SupportedSliceHeight

/-! # The conclusion of Lemma 3.1 with a horizontal space of any dimension

For a mixture of ergodic dyadic CP-distributions on the cube of dimension
`a+1` whose slices have dimension at least `t`, a direction law on `ℝ^a`
with Fourier moments in every direction, a projected upper bound `t` and a
mean entropy of one bit force `t = 1`. The projections are
`(u,y) ↦ y + ⟪θ,u⟫`, normalized to orthogonal projections. Lemma D.1 of the
preprint is used in the form `slice_gain_entropy`, already proved for any
Euclidean horizontal space. No projection theorem is used. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology InnerProductSpace
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb weakLawNonempty

/-- **Ergodic decomposition of dyadic CP distributions in every dimension.** -/
theorem dCPErgodicDecomposition {d : ℕ}
    (P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)) (hP : DyadicCP P) :
    ∃ (ν : ProbabilityMeasure (ProbabilityMeasure (ObservationCube d) × ObservationCube d))
      (C : Kernel (ProbabilityMeasure (ObservationCube d) × ObservationCube d)
        (ProbabilityMeasure (ObservationCube d) × ObservationCube d)) (_ : IsMarkovKernel C),
      ((ν : Measure _) ⊗ₘ C).snd = P ∧ ∀ᵐ e ∂(ν : Measure _), DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) := by
  letI := hP.1
  refine ⟨⟨P, hP.1⟩, ergodicKernel dyadicMagnify P, inferInstance, ?_, ?_⟩
  · change (P ⊗ₘ ergodicKernel dyadicMagnify P).snd = P
    rw [Measure.snd_compProd]
    exact ergodicKernel_comp
  · change ∀ᵐ e ∂P, _
    filter_upwards [ae_ergodic_condExpKernel (dyadicMagnify_measurable d) hP.2.2,
      ae_adapted_ergodicKernel hP] with e herg had
    exact ⟨⟨inferInstance, had, herg.toMeasurePreserving⟩, herg⟩

/-- A full-measure family of marks contains one with mean entropy at least one bit. -/
theorem d_exists_mark_one_bit {d : ℕ} {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (Q : Kernel Z (ProbabilityMeasure (ObservationCube d) × ObservationCube d)) [IsMarkovKernel Q]
    {p : Z → Prop} (good : ∀ᵐ z ∂μ, p z)
    (mean : Real.log 2 ≤ ∫ v, dyadicEntropy 1 v.2.1 ∂(μ ⊗ₘ Q)) :
    ∃ z, p z ∧ Real.log 2 ≤ ∫ v, dyadicEntropy 1 v.1 ∂Q z := by
  let H (z : Z) := ∫ v, dyadicEntropy 1 v.1 ∂Q z
  have m : Measurable (fun p : ProbabilityMeasure (ObservationCube d) × ObservationCube d => dyadicEntropy 1 p.1) :=
    (measurable_dyadic_one_entropy d).comp measurable_fst
  obtain ⟨B, hB⟩ := dyadic_one_bounded d
  have int : Integrable (fun v : Z × (ProbabilityMeasure (ObservationCube d) × ObservationCube d) =>
      dyadicEntropy 1 v.2.1) (μ ⊗ₘ Q) :=
    (integrable_const B).mono' (m.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun v => hB v.2.1)
  have ih : Integrable H μ := (integrable_const B).mono' m.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    (ae_of_all _ fun z => (norm_integral_le_of_norm_le_const (μ := Q z) (ae_of_all _ fun v => hB v.1)).trans_eq
      (by simp))
  rw [Measure.integral_compProd int] at mean
  by_contra! contra
  have lt : ∀ᵐ z ∂μ, H z < Real.log 2 := good.mono fun z hz => contra z hz
  have nn : ∀ᵐ z ∂μ, 0 ≤ Real.log 2 - H z := lt.mono fun z h => sub_nonneg.2 h.le
  have zero : (∫ z, Real.log 2 - H z ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae nn)
    rw [integral_sub (integrable_const _) ih]
    simpa using sub_nonpos.2 mean
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn ((integrable_const _).sub ih)).1 zero
  obtain ⟨z, hz, he⟩ := (lt.and eq).exists
  change H z < Real.log 2 at hz
  change Real.log 2 - H z = 0 at he
  linarith

/-- Fourier moments of a direction law on a Euclidean space, uniformly in all
directions, for every exponent below one. -/
def VecFourierMoments {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (ω : Measure E) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ p Cω : ℝ, 1 < p ∧ 1 ≤ Cω ∧ ∀ e : E, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
    ∫ ξ, ‖charFun ω (ξ • e)‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2)

/-! ### Power bounds in a metric space -/

section Frostman
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A power bound on rational balls below a rational radius. -/
def FrostmanAtE (ν : Measure X) (y : X) (s : ℝ) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ ∀ r : ℚ, 0 < r → (r:ℝ) < δ → ν (ball y r) ≤ ENNReal.ofReal ((r:ℝ) ^ s)

theorem FrostmanAtE.eventually {ν : Measure X} {y : X} {s : ℝ} (h : FrostmanAtE ν y s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ν (ball y r) ≤ ENNReal.ofReal (r ^ s) := by
  obtain ⟨δ, hδ, hb⟩ := h
  have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
  filter_upwards [Ioo_mem_nhdsGT hδ'] with r hr
  by_contra hlt
  push_neg at hlt
  have cont : ContinuousAt (fun x : ℝ => ENNReal.ofReal (x ^ s)) r :=
    ENNReal.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _ (Or.inl hr.1.ne'))
  have ev : ∀ᶠ x in 𝓝 r, ENNReal.ofReal (x ^ s) < ν (ball y r) := cont.eventually (gt_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right r hε) hr.2)
  have hq0 : (0:ℝ) < q := hr.1.trans (lt_of_le_of_lt le_rfl hq1)
  have close : dist (q:ℝ) r < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [lt_min_iff.1 hq2]
  have := (measure_mono (ball_subset_ball hq1.le)).trans (hb q (by exact_mod_cast hq0) (lt_min_iff.1 hq2).2)
  exact (hball close).not_le this

theorem frostmanAtE_of_tendsto {ν : Measure X} [IsFiniteMeasure ν] {y : X} {v s : ℝ}
    (h : Tendsto (fun r : ℝ => Real.log (ν (ball y r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 v)) (hs : s < v) :
    FrostmanAtE ν y s := by
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), s < Real.log (ν (ball y r)).toReal / Real.log r ∧ r < 1 :=
    (h.eventually (lt_mem_nhds hs)).and (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun r hr => hr.2)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨δ, hδ0, hδε⟩ := exists_rat_btwn hε
  refine ⟨δ, by exact_mod_cast hδ0, fun r hr0 hrδ => ?_⟩
  have hr0' : (0:ℝ) < r := by exact_mod_cast hr0
  have mem : (r:ℝ) ∈ u ∩ Ioi 0 :=
    ⟨hball (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0']; linarith), hr0'⟩
  obtain ⟨hlt, hr1⟩ := hsub mem
  have hlog : Real.log r < 0 := Real.log_neg hr0' hr1
  by_cases hz : (ν (ball y r)).toReal = 0
  · rw [ENNReal.toReal_eq_zero_iff] at hz
    rcases hz with hz | hz
    · rw [hz]; exact zero_le _
    · exact absurd hz (measure_ne_top _ _)
  · have pos : 0 < (ν (ball y r)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
    rw [lt_div_iff_of_neg hlog] at hlt
    have : Real.log (ν (ball y r)).toReal < Real.log ((r:ℝ) ^ s) := by
      rw [Real.log_rpow hr0']; linarith
    have := (Real.log_lt_log_iff pos (by positivity)).1 this
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (ball y r))]
    exact ENNReal.ofReal_le_ofReal this.le

end Frostman

variable {a : ℕ}

/-! ### Projections -/

/-- Scalar coordinate of the orthogonal projection onto the direction `(θ,1)`. -/
def hScalarProjection (θ : HSpace a) (v : ObservationCube (a+1)) : ℝ :=
  (⟪θ, cubeH v⟫_ℝ + cubeV v) / Real.sqrt (1 + ‖θ‖ ^ 2)

theorem measurable_hScalarProjection_gen {X : Type*} [MeasurableSpace X] {f : X → HSpace a}
    {g : X → ObservationCube (a+1)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => hScalarProjection (f x) (g x)) := by
  unfold hScalarProjection
  have mi : Measurable (fun x => ⟪f x, cubeH (g x)⟫_ℝ) :=
    continuous_inner.measurable.comp (hf.prodMk (measurable_cubeH.comp hg))
  have mn : Measurable (fun x => Real.sqrt (1 + ‖f x‖ ^ 2)) :=
    ((continuous_norm.measurable.comp hf).pow_const 2).const_add 1 |>.sqrt
  exact (mi.add (measurable_cubeV.comp hg)).div mn

theorem measurable_hScalarProjection' :
    Measurable (fun p : (HSpace a × HLaw a) × ObservationCube (a+1) => hScalarProjection p.1.1 p.2) :=
  measurable_hScalarProjection_gen measurable_fst.fst measurable_snd

def hProjectionKernel : Kernel (HSpace a × HLaw a) ℝ :=
  observableKernel ((resampleLaw : Kernel (HLaw a) (ObservationCube (a+1))).comap Prod.snd measurable_snd)
    (fun p => hScalarProjection p.1.1 p.2) measurable_hScalarProjection'

instance : IsMarkovKernel (hProjectionKernel (a := a)) := observableKernel_markov ..

/-- Projected information at depth `n`. -/
def hProjectedInformation (n : ℕ) (θ : HSpace a) (η : HLaw a) : ℝ :=
  let r := ((2:ℝ)⁻¹) ^ (n + 1)
  ∫ y, clippedBallInfo (hProjectionKernel (θ, η)) r y / (-Real.log r) ∂hProjectionKernel (θ, η)

theorem measurable_hProjectedInformation (n : ℕ) :
    Measurable (fun p : HSpace a × HLaw a => hProjectedInformation n p.1 p.2) := by
  let r := ((2:ℝ)⁻¹) ^ (n + 1)
  let κ := hProjectionKernel (a := a)
  let K : Kernel ((HSpace a × HLaw a) × ℝ) ℝ := κ.comap (Prod.fst : (HSpace a × HLaw a) × ℝ → _) measurable_fst
  have B : MeasurableSet {v : ((HSpace a × HLaw a) × ℝ) × ℝ | dist v.2 v.1.2 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
  have m : Measurable (fun p : (HSpace a × HLaw a) × ℝ => κ p.1 (ball p.2 r)) :=
    Kernel.measurable_kernel_prodMk_left (κ := K) B
  exact ((measurable_const.min (Real.measurable_log.comp m.ennreal_toReal).neg).div_const
    (-Real.log r)).stronglyMeasurable.integral_kernel_prod_right'.measurable

theorem measurable_hProjectedInformation_gen (n : ℕ) {X : Type*} [MeasurableSpace X] {f : X → HSpace a}
    {g : X → HLaw a} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => hProjectedInformation n (f x) (g x)) := by
  have h := (measurable_hProjectedInformation (a := a) n).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem power_lt' (n : ℕ) : ((2:ℝ)⁻¹) ^ (n + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

theorem hProjectedInformation_bounds (n : ℕ) (θ : HSpace a) (η : HLaw a) :
    hProjectedInformation n θ η ∈ Icc 0 1 := by
  let r := ((2:ℝ)⁻¹) ^ (n + 1)
  let ν := hProjectionKernel (θ, η)
  have p : 0 < r := by positivity
  have q := power_lt' n
  have bd (y : ℝ) : clippedBallInfo ν r y / (-Real.log r) ∈ Icc 0 1 :=
    ⟨div_nonneg (clippedBallInfo_bounds ν p q.le y).1 (neg_pos.mpr (Real.log_neg p q)).le,
     (div_le_one (neg_pos.mpr (Real.log_neg p q))).2 (clippedBallInfo_bounds ν p q.le y).2⟩
  have it := (clippedBallInfo_integrable ν p q.le).div_const (-Real.log r)
  exact ⟨integral_nonneg (fun y => (bd y).1),
    (integral_mono it (integrable_const (1:ℝ)) (fun y => (bd y).2)).trans_eq (by simp)⟩

/-- Image of a law by the slope form of a direction. -/
def hSlopeImage (θ : HSpace a) (η : HLaw a) : Measure ℝ := (η.val.map cubeHV).map (slopeProj θ)

instance (θ : HSpace a) (η : HLaw a) : IsProbabilityMeasure (hSlopeImage θ η) := by
  unfold hSlopeImage
  haveI : IsProbabilityMeasure (η.val.map cubeHV) := isProbabilityMeasure_map measurable_cubeHV.aemeasurable
  exact isProbabilityMeasure_map (measurable_slopeProj' θ).aemeasurable

theorem hProjectionKernel_eq (θ : HSpace a) (η : HLaw a) :
    hProjectionKernel (θ, η) = (hSlopeImage θ η).map (fun y => y / Real.sqrt (1 + ‖θ‖ ^ 2)) := by
  rw [hSlopeImage, Measure.map_map (by fun_prop) (measurable_slopeProj' θ),
    Measure.map_map ((by fun_prop : Measurable fun y : ℝ => y / Real.sqrt (1 + ‖θ‖ ^ 2)).comp
      (measurable_slopeProj' θ)) measurable_cubeHV]
  change η.val.map (fun x => hScalarProjection θ x) = _
  congr 1; funext x
  simp only [Function.comp_apply, slopeProj, cubeHV, hScalarProjection]
  ring

theorem norm_cubeH_le (v : ObservationCube (a+1)) : ‖cubeH v‖ ≤ a + 1 := by
  have := dist_cube_le (cubeH v) 0 (cubeH_mem v) (fun i => by simp)
  rwa [dist_zero_right] at this

/-- The support radius of the slope image. -/
def slopeRadius (a : ℕ) (θ : HSpace a) : ℝ := 1 + ‖θ‖ * (a + 1)

theorem slopeRadius_nonneg (θ : HSpace a) : 0 ≤ slopeRadius a θ := by unfold slopeRadius; positivity

theorem abs_slopeProj_cube_le (θ : HSpace a) (v : ObservationCube (a+1)) :
    |slopeProj θ (cubeHV v)| ≤ slopeRadius a θ := by
  unfold slopeProj slopeRadius
  have h1 := (v (Fin.last a)).2
  have hi := abs_real_inner_le_norm θ (cubeH v)
  calc |(cubeHV v).2 + ⟪θ, (cubeHV v).1⟫_ℝ| ≤ |(cubeHV v).2| + |⟪θ, (cubeHV v).1⟫_ℝ| := abs_add _ _
    _ ≤ 1 + ‖θ‖ * (a + 1) := by
      apply add_le_add
      · show |(v (Fin.last a) : ℝ)| ≤ 1
        rw [abs_of_nonneg h1.1]; exact h1.2
      · exact hi.trans (mul_le_mul_of_nonneg_left (norm_cubeH_le v) (norm_nonneg _))

theorem hSlopeImage_support (θ : HSpace a) (η : HLaw a) :
    ∀ᵐ y ∂hSlopeImage θ η, y ∈ Icc (-slopeRadius a θ) (slopeRadius a θ) := by
  have m1 : MeasurableSet (Icc (-slopeRadius a θ) (slopeRadius a θ)) := measurableSet_Icc
  rw [hSlopeImage, ae_map_iff (p := fun y => y ∈ Icc (-slopeRadius a θ) (slopeRadius a θ))
    (measurable_slopeProj' θ).aemeasurable m1,
    ae_map_iff (p := fun z => slopeProj θ z ∈ Icc (-slopeRadius a θ) (slopeRadius a θ))
      measurable_cubeHV.aemeasurable ((measurable_slopeProj' θ) m1)]
  exact Eventually.of_forall fun v => abs_le.1 (abs_slopeProj_cube_le θ v)

/-- Projected information bounds the grid entropy of the slope image at the
rescaled mesh, up to a constant depending only on the direction. -/
theorem hProjectedInformation_ge_grid (n : ℕ) (θ : HSpace a) (η : HLaw a)
    (hc : Real.sqrt (1 + ‖θ‖ ^ 2) * ((2:ℝ)⁻¹) ^ (n + 1) ≤ 1) :
    scalarGridEntropy (hSlopeImage θ η) 0 (Real.sqrt (1 + ‖θ‖ ^ 2) * ((2:ℝ)⁻¹) ^ (n + 1)) -
        (2 * slopeRadius a θ + 5) ≤
      hProjectedInformation n θ η * ((n + 1) * Real.log 2) := by
  set c := Real.sqrt (1 + ‖θ‖ ^ 2)
  set r := ((2:ℝ)⁻¹) ^ (n + 1)
  set ν := hSlopeImage θ η
  have c1 : 1 ≤ c := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖θ‖])
  have c0 : 0 < c := by linarith
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have cr0 : 0 < c * r := mul_pos c0 r0
  have L : -Real.log r = (n + 1) * Real.log 2 := by
    simp only [r, Real.log_pow, Real.log_inv]; push_cast; ring
  have Lpos : 0 < -Real.log r := by rw [L]; positivity
  have md : Measurable (fun y : ℝ => y / c) := by fun_prop
  set ν' := ν.map (fun y => y / c)
  haveI : IsProbabilityMeasure ν' := isProbabilityMeasure_map md.aemeasurable
  have pk : hProjectionKernel (θ, η) = ν' := hProjectionKernel_eq θ η
  have proj : hProjectedInformation n θ η * (-Real.log r) = ∫ y, clippedBallInfo ν' r y ∂ν' := by
    unfold hProjectedInformation
    simp only [pk]
    rw [integral_div, div_mul_cancel₀ _ Lpos.ne']
  rw [← L, proj]
  have ball_eq (w : ℝ) : ν'.real (ball (w / c) r) = ν.real (ball w (c * r)) := by
    simp only [ν', measureReal_def]
    rw [Measure.map_apply md measurableSet_ball]
    congr 2; ext x
    simp only [mem_preimage, mem_ball, Real.dist_eq]
    rw [show x / c - w / c = (x - w) / c by ring, abs_div, abs_of_pos c0, div_lt_iff₀ c0, mul_comm]
  have pt (w : ℝ) : clippedBallInfo ν (c * r) w ≤ clippedBallInfo ν' r (w / c) := by
    unfold clippedBallInfo
    rw [ball_eq]
    apply min_le_min_right
    have : Real.log r ≤ Real.log (c * r) := Real.log_le_log r0 (by nlinarith)
    linarith
  have i1 := clippedBallInfo_integrable ν cr0 hc
  have i2 : Integrable (fun w => clippedBallInfo ν' r (w / c)) ν := by
    have := clippedBallInfo_integrable ν' r0 r1
    exact (integrable_map_measure this.aestronglyMeasurable md.aemeasurable).1 this
  rw [integral_map md.aemeasurable (clippedBallInfo_integrable ν' r0 r1).aestronglyMeasurable]
  have key := (translated_grid_entropy_error ν (slopeRadius_nonneg θ) (hSlopeImage_support θ η) 0 cr0 hc).2
  have mono := integral_mono i1 i2 pt
  linarith

theorem hSlopeImage_eq (θ : HSpace a) (η : HLaw a) :
    hSlopeImage θ η = (hHorizKernel η ⊗ₘ Kernel.sectR hSliceKernel η).map (slopeProj θ) := by
  rw [hSlopeImage, h_disintegration]

/-- Mean clipped ball information of slices with power bounds below `v`. -/
theorem h_clipped_mean_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure (E × ℝ)) [IsProbabilityMeasure μ] (γ : Kernel E ℝ) [IsMarkovKernel γ]
    {v : ℝ} (good : ∀ᵐ z ∂μ, PosAt (γ z.1) z.2 ∧ ∀ s : ℚ, (s:ℝ) < v → FrostmanAt (γ z.1) z.2 s)
    {c : ℝ} (hc : 1 ≤ c) {c' : ℝ} (hc' : c' < min 1 v) :
    ∀ᶠ n : ℕ in atTop, c' * ((n + 1) * Real.log 2) ≤
      ∫ z, clippedBallInfo (γ z.1) (c * ((2:ℝ)⁻¹) ^ (n + 1)) z.2 ∂μ := by
  have hc'1 : c' < 1 := hc'.trans_le (min_le_left _ _)
  have hc'v : c' < v := hc'.trans_le (min_le_right _ _)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hc'v
  set m := min 1 (s:ℝ)
  have hm : c' < m := lt_min hc'1 hs1
  obtain ⟨c'', h1, h2⟩ := exists_between hm
  set L := fun n : ℕ => ((n:ℝ) + 1) * Real.log 2
  set ρ := fun n : ℕ => c * ((2:ℝ)⁻¹) ^ (n + 1)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Lpos (n : ℕ) : 0 < L n := by positivity
  have c0 : 0 < c := by linarith
  have ρpos (n : ℕ) : 0 < ρ n := by positivity
  have logρ (n : ℕ) : -Real.log (ρ n) = L n - Real.log c := by
    simp only [ρ, L]
    rw [Real.log_mul c0.ne' (by positivity), Real.log_pow, Real.log_inv]; push_cast; ring
  have Ltend : Tendsto L atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const l2
  have ρsmall : Tendsto ρ atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, Eventually.of_forall ρpos⟩
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    simpa [ρ] using this.const_mul c
  have ρle : ∀ᶠ n in atTop, ρ n ≤ 1 :=
    ρsmall.eventually (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun r hr => hr.2.le)
  set f := fun (n : ℕ) (z : E × ℝ) => clippedBallInfo (γ z.1) (ρ n) z.2
  have mf (n : ℕ) : Measurable (f n) := measurable_clippedBallInfo_kernel γ (ρ n)
  have point : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, c'' * L n ≤ f n z := by
    filter_upwards [good] with z hz
    have fr := ρsmall.eventually (hz.2 s (by exact_mod_cast hs2)).eventually
    have big : ∀ᶠ n in atTop, m * Real.log c ≤ (m - c'') * L n :=
      Ltend.eventually_ge_atTop (m * Real.log c / (m - c'')) |>.mono fun n hn => by
        have : 0 < m - c'' := by linarith
        calc m * Real.log c = (m - c'') * (m * Real.log c / (m - c'')) := by field_simp
          _ ≤ (m - c'') * L n := mul_le_mul_of_nonneg_left hn this.le
    filter_upwards [fr, ρle, big] with n hn hρ1 hbig
    have Bpos := hz.1.pos (ρpos n)
    have Bfin := measure_ne_top (γ z.1) (ball z.2 (ρ n))
    have breal : 0 < (γ z.1).real (ball z.2 (ρ n)) := ENNReal.toReal_pos Bpos.ne' Bfin
    have bnd : (γ z.1).real (ball z.2 (ρ n)) ≤ ρ n ^ (s:ℝ) := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hn
    have info : (s:ℝ) * (-Real.log (ρ n)) ≤ -Real.log ((γ z.1).real (ball z.2 (ρ n))) := by
      have := Real.log_le_log breal bnd
      rw [Real.log_rpow (ρpos n)] at this; linarith
    have nonneg : 0 ≤ -Real.log (ρ n) := neg_nonneg.2 (Real.log_nonpos (ρpos n).le hρ1)
    have : m * (-Real.log (ρ n)) ≤ f n z := by
      simp only [f, clippedBallInfo]
      apply le_min
      · exact mul_le_of_le_one_left nonneg (min_le_left _ _)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) nonneg).trans info
    rw [logρ] at this
    nlinarith
  rcases lt_or_le c' 0 with hneg | hnn
  · filter_upwards [ρle] with n hρ1
    have : 0 ≤ ∫ z, f n z ∂μ := integral_nonneg fun z => (clippedBallInfo_bounds (γ z.1) (ρpos n) hρ1 z.2).1
    have h := mul_neg_of_neg_of_pos hneg (Lpos n)
    change c' * L n ≤ ∫ z, f n z ∂μ
    linarith
  have c''0 : 0 ≤ c'' := by linarith
  set g := fun (n : ℕ) (z : E × ℝ) => max 0 (min (f n z / L n) c'')
  have mg (n : ℕ) : Measurable (g n) := measurable_const.max (((mf n).div_const _).min measurable_const)
  have gb (n : ℕ) (z : E × ℝ) : ‖g n z‖ ≤ c'' := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le c''0 (min_le_right _ _)
  have glim : ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 c'') := by
    filter_upwards [point] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    have : c'' ≤ f n z / L n := (le_div_iff₀ (Lpos n)).2 hn
    simp only [g, min_eq_right this]
    exact (max_eq_right c''0).symm
  have conv := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => c'') (fun n => (mg n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (gb n)) glim
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at conv
  filter_upwards [conv.eventually (lt_mem_nhds h1), ρle] with n hn hρ1
  have fnn (z : E × ℝ) : 0 ≤ f n z := (clippedBallInfo_bounds (γ z.1) (ρpos n) hρ1 z.2).1
  have fi : Integrable (f n) μ := by
    apply (integrable_const (-Real.log (ρ n))).mono' (mf n).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fnn z)]; exact (clippedBallInfo_bounds (γ z.1) (ρpos n) hρ1 z.2).2
  have gi : Integrable (g n) μ := (integrable_const c'').mono' (mg n).aestronglyMeasurable (Eventually.of_forall (gb n))
  have le : ∫ z, g n z ∂μ ≤ (∫ z, f n z ∂μ) / L n := by
    rw [← integral_div]
    apply integral_mono gi (fi.div_const _)
    intro z
    simp only [g]
    exact max_le (div_nonneg (fnn z) (Lpos n).le) (min_le_left _ _)
  exact (le_div_iff₀ (Lpos n)).1 (hn.le.trans le)

/-- Good slice point: positive balls and power bounds below the exponent. -/
def HSliceGood (v : ℝ) (q : HLaw a × HSpace a) (y : ℝ) : Prop :=
  PosAt (hSliceKernel q) y ∧ ∀ s : ℚ, (s:ℝ) < v → FrostmanAt (hSliceKernel q) y s

theorem measurableSet_hSliceGood (v : ℝ) :
    MeasurableSet {z : (HLaw a × HSpace a) × ℝ | HSliceGood v z.1 z.2} := by
  let K : Kernel ((HLaw a × HSpace a) × ℝ) ℝ := hSliceKernel.comap Prod.fst measurable_fst
  simp only [HSliceGood, setOf_and, setOf_forall]
  exact (measurableSet_posAt K measurable_snd).inter (MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun _ => measurableSet_frostmanAt K measurable_snd s)

/-- Through its slices every direction sees at least the slice dimension, truncated at one. -/
theorem h_slice_projection_lower (η : HLaw a) {v : ℝ}
    (good : ∀ᵐ z ∂(hHorizKernel η ⊗ₘ Kernel.sectR hSliceKernel η), HSliceGood v (η, z.1) z.2)
    (θ : HSpace a) {c' : ℝ} (hc' : c' < min 1 v) : ∀ᶠ n : ℕ in atTop, c' ≤ hProjectedInformation n θ η := by
  set c := Real.sqrt (1 + ‖θ‖ ^ 2)
  have c1 : 1 ≤ c := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖θ‖])
  set K := 2 * slopeRadius a θ + 5
  obtain ⟨c'', h1, h2⟩ := exists_between hc'
  set μ := hHorizKernel η ⊗ₘ Kernel.sectR hSliceKernel η
  set γ := Kernel.sectR hSliceKernel η
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Ltend : Tendsto (fun n : ℕ => ((n:ℝ) + 1) * Real.log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const l2
  have small : Tendsto (fun n : ℕ => c * ((2:ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    simpa using this.const_mul c
  have mean := h_clipped_mean_lower μ γ (good.mono fun z hz => hz) c1 h2
  filter_upwards [mean, small.eventually (gt_mem_nhds one_pos),
    Ltend.eventually_ge_atTop ((1 + K) / (c'' - c'))] with n hn hsm hL
  set L := ((n:ℝ) + 1) * Real.log 2
  have Lpos : 0 < L := by positivity
  set r := c * ((2:ℝ)⁻¹) ^ (n + 1)
  have r0 : 0 < r := by positivity
  have grid : scalarGridEntropy (hSlopeImage θ η) 0 r - K ≤ hProjectedInformation n θ η * L :=
    hProjectedInformation_ge_grid n θ η hsm.le
  have rem := remainder_info_lower (hHorizKernel η) γ γ (fun _ => le_rfl) θ (hSlopeImage θ η)
    (le_of_eq (hSlopeImage_eq θ η).symm) (a := 0) r0 hsm.le (R := slopeRadius a θ)
    (by
      have := hSlopeImage_support θ η
      rw [hSlopeImage_eq, ae_map_iff (p := fun y => y ∈ Icc (-slopeRadius a θ) (slopeRadius a θ))
        (measurable_slopeProj' θ).aemeasurable measurableSet_Icc] at this
      exact this)
  rw [← hSlopeImage_eq] at rem
  have rem' : ∫ z, clippedBallInfo (γ z.1) r z.2 ∂μ - 1 ≤ scalarGridEntropy (hSlopeImage θ η) 0 r := rem
  have gap : 1 + K ≤ (c'' - c') * L := by
    have := (div_le_iff₀ (sub_pos.2 h1)).1 hL; linarith
  have : c' * L ≤ hProjectedInformation n θ η * L := by nlinarith
  exact le_of_mul_le_mul_right this Lpos

/-- For a typical measure of an ergodic CP component, the horizontal marginal
and the slices satisfy power bounds below their dimensions. -/
theorem h_cp_typical_bounds {P : Measure (HPair a)} (cp : DyadicCP P) (erg : Ergodic dyadicMagnify P) :
    ∀ᵐ η ∂P.fst,
      (∀ᵐ x ∂hHorizKernel η, ∀ s : ℚ, (s:ℝ) < dCpEntropyDimension P - hCpSliceDimension P →
        FrostmanAtE (hHorizKernel η) x s) ∧
      (∀ᵐ z ∂(hHorizKernel η ⊗ₘ Kernel.sectR hSliceKernel η), HSliceGood (hCpSliceDimension P) (η, z.1) z.2) := by
  letI := cp.1
  have ad := cp.2.1
  obtain ⟨H, V⟩ := h_ergodic_cp_slice_dimensions cp erg
  have mf : Measurable (fun p : HPair a => (hSliceState p, cubeV p.2)) :=
    measurable_hSliceState.prodMk (measurable_cubeV.comp measurable_snd)
  have mSG := measurableSet_hSliceGood (a := a) (hCpSliceDimension P)
  have V' : ∀ᵐ q ∂P.map hSliceState, ∀ᵐ y ∂hSliceKernel q, HSliceGood (hCpSliceDimension P) q y := by
    filter_upwards [V] with q hq
    filter_upwards [hq, posAt_of_ae (hSliceKernel q)] with y hy hp
    exact ⟨hp, fun s hs => frostmanAt_of_tendsto hy hs⟩
  have J := Measure.ae_compProd_of_ae_ae mSG V'
  rw [← h_slice_joint ad, ae_map_iff mf.aemeasurable mSG] at J
  rw [ad.disintegrate] at J
  have J2 := Measure.ae_ae_of_ae_compProd J
  rw [← ad.disintegrate] at J2
  filter_upwards [H, J2] with η hH hV
  refine ⟨hH.mono fun x hx s hs => frostmanAtE_of_tendsto hx hs, ?_⟩
  have mS' : MeasurableSet {z : HSpace a × ℝ | HSliceGood (hCpSliceDimension P) (η, z.1) z.2} :=
    (measurable_prodMk_left.prodMap measurable_id) mSG
  rw [← h_disintegration, ae_map_iff measurable_cubeHV.aemeasurable mS']
  exact hV

/-- Lemma D.1 at a typical component measure: a positive horizontal dimension
gives a gain over the slice dimension in almost every direction. -/
theorem h_slice_projection_gain (η : HLaw a) {t v h0 : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hv : t ≤ v)
    (hh : 0 < h0)
    (good : ∀ᵐ z ∂(hHorizKernel η ⊗ₘ Kernel.sectR hSliceKernel η), HSliceGood v (η, z.1) z.2)
    (horiz : ∀ᵐ x ∂hHorizKernel η, FrostmanAtE (hHorizKernel η) x h0)
    (ω : Measure (HSpace a)) [IsProbabilityMeasure ω] (fm : VecFourierMoments ω) :
    ∀ᵐ θ ∂ω, ∃ c' > t, ∀ᶠ n : ℕ in atTop, c' ≤ hProjectedInformation n θ η := by
  obtain ⟨p, Cω, hp, hC, hω⟩ := fm ((1 - t) / 2) (by linarith) (by linarith)
  set μ := hHorizKernel η
  set γ := Kernel.sectR hSliceKernel η
  have bounded : ∀ᵐ z ∂(μ ⊗ₘ γ), ‖z.1‖ ≤ (a + 1 : ℝ) ∧ |z.2| ≤ (a + 1 : ℝ) := by
    have mS : MeasurableSet {z : HSpace a × ℝ | ‖z.1‖ ≤ (a + 1 : ℝ) ∧ |z.2| ≤ (a + 1 : ℝ)} :=
      (measurableSet_le measurable_fst.norm measurable_const).inter
        (measurableSet_le measurable_snd.abs measurable_const)
    rw [← h_disintegration, ae_map_iff measurable_cubeHV.aemeasurable mS]
    apply Eventually.of_forall; intro w
    simp only [mem_setOf_eq, cubeHV]
    refine ⟨norm_cubeH_le w, ?_⟩
    have h1 := (w (Fin.last a)).2
    show |(w (Fin.last a) : ℝ)| ≤ _
    rw [abs_of_nonneg h1.1]; linarith [h1.2, (Nat.cast_nonneg a : (0:ℝ) ≤ a)]
  have horiz' : ∀ᵐ u ∂(μ.restrict univ), ∀ᶠ r in 𝓝[>] (0:ℝ), μ (ball u r) ≤ ENNReal.ofReal (r ^ h0) := by
    rw [Measure.restrict_univ]; exact horiz.mono fun x hx => hx.eventually
  have slices : ∀ᵐ z ∂(μ ⊗ₘ γ), ∀ t' < t, ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < γ z.1 (ball z.2 r) ∧ γ z.1 (ball z.2 r) ≤ ENNReal.ofReal (r ^ t') := by
    filter_upwards [good] with z hz t' ht'
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn ht'
    have fr := (hz.2 s (by exact_mod_cast hs2.trans_le hv)).eventually
    filter_upwards [fr, Ioo_mem_nhdsGT one_pos] with r hr hr01
    refine ⟨hz.1.pos hr01.1, hr.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact Real.rpow_le_rpow_of_exponent_ge hr01.1 hr01.2.le hs1.le
  obtain ⟨δ, hδ, gain⟩ := slice_gain_entropy (E := HSpace a) μ γ ω (M0 := (a + 1 : ℝ)) (t := t)
    (ρ := (1 - t) / 2) (p := p) (Cω := Cω) (h := h0) ht0 ht1.le (by linarith) hp hC hh hω bounded
    MeasurableSet.univ (by simp) horiz' slices
  filter_upwards [gain] with θ hθ
  set c := Real.sqrt (1 + ‖θ‖ ^ 2)
  have c1 : 1 ≤ c := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖θ‖])
  set K := 2 * slopeRadius a θ + 5
  refine ⟨t + δ / 2, by linarith, ?_⟩
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Ltend : Tendsto (fun n : ℕ => ((n:ℝ) + 1) * Real.log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const l2
  have small : Tendsto (fun n : ℕ => c * ((2:ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    simpa using this.const_mul c
  have g := (tendsto_add_atTop_nat 1).eventually (hθ c c1 (fun _ => 0))
  filter_upwards [g, small.eventually (gt_mem_nhds one_pos), Ltend.eventually_ge_atTop (K / (δ / 2))]
    with n hn hsm hL
  set L := ((n:ℝ) + 1) * Real.log 2
  have Lpos : 0 < L := by positivity
  have grid : scalarGridEntropy (hSlopeImage θ η) 0 (c * ((2:ℝ)⁻¹) ^ (n + 1)) - K ≤
      hProjectedInformation n θ η * L :=
    hProjectedInformation_ge_grid n θ η hsm.le
  rw [hSlopeImage_eq] at grid
  have e : c * (1 / 2 : ℝ) ^ (n + 1) = c * ((2:ℝ)⁻¹) ^ (n + 1) := by norm_num
  simp only [e] at hn
  push_cast at hn
  have hn' : (t + δ) * L ≤ scalarGridEntropy (Measure.map (slopeProj θ) (μ ⊗ₘ γ)) 0
      (c * ((2:ℝ)⁻¹) ^ (n + 1)) := hn
  have gap : K ≤ δ / 2 * L := by have := (div_le_iff₀ (by linarith : (0:ℝ) < δ / 2)).1 hL; linarith
  have : (t + δ / 2) * L ≤ hProjectedInformation n θ η * L := by nlinarith
  exact le_of_mul_le_mul_right this Lpos

theorem measurable_liminf_hProjected :
    Measurable (fun x : HSpace a × HLaw a =>
      liminf (fun n => ENNReal.ofReal (hProjectedInformation n x.1 x.2)) atTop) :=
  Measurable.liminf fun n => ENNReal.measurable_ofReal.comp (measurable_hProjectedInformation n)

/-- Lower bounds for the projected information of one ergodic component. -/
theorem h_component_liminf_bounds {P : Measure (HPair a)} (cp : DyadicCP P) (erg : Ergodic dyadicMagnify P)
    (ω : Measure (HSpace a)) [IsProbabilityMeasure ω] (fm : VecFourierMoments ω) {t : ℝ} (ht : 0 < t)
    (t1 : t < 1) (hv : t ≤ hCpSliceDimension P) :
    (∀ᵐ x ∂ω.prod P.fst, ENNReal.ofReal t ≤
        liminf (fun n => ENNReal.ofReal (hProjectedInformation n x.1 x.2)) atTop) ∧
    (t < dCpEntropyDimension P → ∀ᵐ x ∂ω.prod P.fst, ENNReal.ofReal t <
        liminf (fun n => ENNReal.ofReal (hProjectedInformation n x.1 x.2)) atTop) := by
  letI := cp.1
  set v := hCpSliceDimension P
  have typ := h_cp_typical_bounds cp erg
  constructor
  · apply Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd) (p := fun η =>
      ∀ θ : HSpace a, ENNReal.ofReal t ≤ liminf (fun n => ENNReal.ofReal (hProjectedInformation n θ η)) atTop) _
      |>.mono fun x hx => hx x.1
    filter_upwards [typ] with η hη θ
    exact ofReal_le_liminf fun c' hc' => h_slice_projection_lower η hη.2 θ (hc'.trans_le (le_min t1.le hv))
  · intro hg
    have mR : MeasurableSet {x : HSpace a × HLaw a | ENNReal.ofReal t <
        liminf (fun n => ENNReal.ofReal (hProjectedInformation n x.1 x.2)) atTop} :=
      measurableSet_lt measurable_const measurable_liminf_hProjected
    by_cases hvt : t < v
    · have tm : t < min 1 v := lt_min t1 hvt
      apply Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd) (p := fun η =>
        ∀ θ : HSpace a, ENNReal.ofReal t < liminf (fun n => ENNReal.ofReal (hProjectedInformation n θ η)) atTop) _
        |>.mono fun x hx => hx x.1
      filter_upwards [typ] with η hη θ
      refine ofReal_lt_liminf ht.le ⟨(t + min 1 v) / 2, by linarith, ?_⟩
      exact h_slice_projection_lower η hη.2 θ (by linarith)
    · have hveq : v = t := le_antisymm (not_lt.1 hvt) hv
      obtain ⟨h0, h0pos, h0lt⟩ := exists_rat_btwn (show (0:ℝ) < dCpEntropyDimension P - v by linarith)
      have inner : ∀ᵐ η ∂P.fst, ∀ᵐ θ ∂ω, ENNReal.ofReal t <
          liminf (fun n => ENNReal.ofReal (hProjectedInformation n θ η)) atTop := by
        filter_upwards [typ] with η hη
        have horiz : ∀ᵐ x ∂hHorizKernel η, FrostmanAtE (hHorizKernel η) x h0 :=
          hη.1.mono fun x hx => hx h0 h0lt
        filter_upwards [h_slice_projection_gain η ht t1 hv (by exact_mod_cast h0pos) hη.2 horiz ω fm] with θ hθ
        exact ofReal_lt_liminf ht.le hθ
      rw [Measure.ae_prod_iff_ae_ae mR]
      exact (Measure.ae_ae_comm (p := fun (θ : HSpace a) (η : HLaw a) => ENNReal.ofReal t <
        liminf (fun n => ENNReal.ofReal (hProjectedInformation n θ η)) atTop) mR).2 inner

/-- The conclusion of Lemma 3.1 in any horizontal dimension: slices of
dimension at least `t`, a direction law with Fourier moments, a projected
upper bound `t` and one bit of mean entropy force `t = 1`. -/
theorem h_height_one_of_slice_projection {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E (HPair a)) [IsMarkovKernel C]
    (ω : Measure (HSpace a)) [IsProbabilityMeasure ω] (fm : VecFourierMoments ω)
    (good : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e))
    {t : ℝ} (ht : 0 < t) (t1 : t ≤ 1)
    (slices : ∀ᵐ e ∂ν, t ≤ hCpSliceDimension (C e))
    (mean : Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.1 ∂(ν ⊗ₘ C).snd)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ θ, ∫ p, hProjectedInformation n θ p.1 ∂(ν ⊗ₘ C).snd ∂ω) ≤ t + ε) : t = 1 := by
  by_contra hne
  have tl : t < 1 := lt_of_le_of_ne t1 hne
  let κ : Kernel E (HSpace a × HLaw a) := Kernel.const E ω ×ₖ C.fst
  let Ψ := ν ⊗ₘ κ
  have κe (e : E) : κ e = ω.prod (C e).fst := by
    simp only [κ, Kernel.prod_apply, Kernel.fst_apply, Kernel.const_apply]; rfl
  let f (n : ℕ) (z : E × (HSpace a × HLaw a)) := hProjectedInformation n z.2.1 z.2.2
  have mf (n : ℕ) : Measurable (f n) :=
    measurable_hProjectedInformation_gen n measurable_snd.fst measurable_snd.snd
  have fb (n : ℕ) (z : E × (HSpace a × HLaw a)) : 0 ≤ f n z ∧ f n z ≤ 1 := hProjectedInformation_bounds n _ _
  have fi (n : ℕ) {m : Measure (E × (HSpace a × HLaw a))} [IsFiniteMeasure m] : Integrable (f n) m :=
    (integrable_const (1:ℝ)).mono' (mf n).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fb n z).1]; exact (fb n z).2)
  have gb (n : ℕ) (x : HSpace a × HLaw a) : ‖hProjectedInformation n x.1 x.2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hProjectedInformation_bounds n _ _).1]
    exact (hProjectedInformation_bounds n _ _).2
  -- the tested average is an integral against Ψ
  have avg (n : ℕ) : (∫ θ, ∫ p, hProjectedInformation n θ p.1 ∂(ν ⊗ₘ C).snd ∂ω) = ∫ z, f n z ∂Ψ := by
    rw [Measure.integral_compProd (fi n)]
    have inner (θ : HSpace a) : ∫ p, hProjectedInformation n θ p.1 ∂(ν ⊗ₘ C).snd =
        ∫ e, ∫ η, hProjectedInformation n θ η ∂(C e).fst ∂ν := by
      have mθ : Measurable (fun p : HPair a => hProjectedInformation n θ p.1) :=
        measurable_hProjectedInformation_gen n measurable_const measurable_fst
      have iθ : Integrable (fun z : E × HPair a => hProjectedInformation n θ z.2.1) (ν ⊗ₘ C) :=
        (integrable_const (1:ℝ)).mono' (mθ.comp measurable_snd).aestronglyMeasurable
          (Eventually.of_forall fun z => gb n (θ, z.2.1))
      rw [show (ν ⊗ₘ C).snd = (ν ⊗ₘ C).map Prod.snd from rfl,
        integral_map measurable_snd.aemeasurable mθ.aestronglyMeasurable, Measure.integral_compProd iθ]
      apply integral_congr_ae; apply Eventually.of_forall; intro e
      exact (integral_map measurable_fst.aemeasurable
        (measurable_hProjectedInformation_gen n measurable_const measurable_id).aestronglyMeasurable).symm
    simp_rw [inner]
    have m2 : Measurable (fun q : HSpace a × E => ∫ η, hProjectedInformation n q.1 η ∂(C q.2).fst) := by
      have := measurable_hProjectedInformation_gen (a := a) n (X := (HSpace a × E) × HLaw a)
        measurable_fst.fst measurable_snd
      exact (this.stronglyMeasurable.integral_kernel_prod_right'
        (κ := (C.fst).comap Prod.snd measurable_snd)).measurable
    have bnd (q : HSpace a × E) : ‖∫ η, hProjectedInformation n q.1 η ∂(C q.2).fst‖ ≤ 1 :=
      (norm_integral_le_of_norm_le_const (Eventually.of_forall fun η => gb n (q.1, η))).trans_eq (by simp)
    have i2 : Integrable (fun q : HSpace a × E => ∫ η, hProjectedInformation n q.1 η ∂(C q.2).fst) (ω.prod ν) :=
      (integrable_const (1:ℝ)).mono' m2.aestronglyMeasurable (Eventually.of_forall bnd)
    rw [integral_integral_swap i2]
    apply integral_congr_ae; apply Eventually.of_forall; intro e
    change _ = ∫ x, hProjectedInformation n x.1 x.2 ∂κ e
    rw [κe, integral_prod]
    exact (integrable_const (1:ℝ)).mono' (measurable_hProjectedInformation n).aestronglyMeasurable
      (Eventually.of_forall fun x => gb n x)
  let F (n : ℕ) (z : E × (HSpace a × HLaw a)) := ENNReal.ofReal (f n z)
  have mF (n : ℕ) : Measurable (F n) := ENNReal.measurable_ofReal.comp (mf n)
  have lint (n : ℕ) : ∫⁻ z, F n z ∂Ψ =
      ENNReal.ofReal (∫ θ, ∫ p, hProjectedInformation n θ p.1 ∂(ν ⊗ₘ C).snd ∂ω) := by
    rw [avg, ofReal_integral_eq_lintegral_ofReal (fi n) (Eventually.of_forall fun z => (fb n z).1)]
  have lim_le : liminf (fun n => ∫⁻ z, F n z ∂Ψ) atTop ≤ ENNReal.ofReal t := by
    apply ENNReal.le_of_forall_pos_le_add; intro ε hε _
    have ev := upper ε hε
    apply liminf_le_of_frequently_le' (ev.frequently.mono fun n hn => ?_)
    rw [lint]
    calc ENNReal.ofReal (∫ θ, ∫ p, hProjectedInformation n θ p.1 ∂(ν ⊗ₘ C).snd ∂ω) ≤ ENNReal.ofReal (t + ε) :=
          ENNReal.ofReal_le_ofReal hn
      _ = ENNReal.ofReal t + ε := by
          rw [ENNReal.ofReal_add ht.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  have fatou := (lintegral_liminf_le mF).trans lim_le
  let G (z : E × (HSpace a × HLaw a)) := liminf (fun n => F n z) atTop
  have mG : Measurable G := Measurable.liminf mF
  have comp := good.and slices
  have lower : ∀ᵐ z ∂Ψ, ENNReal.ofReal t ≤ G z := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_le measurable_const mG)
    filter_upwards [comp] with e he
    rw [κe]
    exact (h_component_liminf_bounds he.1.1 he.1.2 ω fm ht tl he.2).1
  have small : ∀ᵐ e ∂ν, dCpEntropyDimension (C e) ≤ t := by
    by_contra hbad
    have pos : ν {e | t < dCpEntropyDimension (C e)} ≠ 0 := by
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
      have strict := (h_component_liminf_bounds he.1.1 he.1.2 ω fm ht tl he.2).2 hlt
      rw [← κe] at strict
      have bad : ∀ᵐ x ∂κ e, False := (strict.and heq).mono fun x hx => hx.1.ne hx.2
      obtain ⟨_, h⟩ := bad.exists
      exact h
    have strict := lintegral_strict_mono_of_ae_le_of_frequently_ae_lt mG.aemeasurable
      (by simp) lower freq
    simp only [lintegral_const, measure_univ, mul_one] at strict
    exact absurd (strict.trans_le fatou) (lt_irrefl _)
  obtain ⟨B, hB⟩ := dyadic_one_bounded (a+1)
  let H (p : HPair a) := dyadicEntropy 1 p.1
  have mh : Measurable H := (measurable_dyadic_one_entropy (a+1)).comp measurable_fst
  have int : Integrable (fun p : E × HPair a => H p.2) (ν ⊗ₘ C) :=
    (integrable_const B).mono' (mh.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => hB p.2.1)
  have eH e : (∫ p, H p ∂C e) = ∫ η, dyadicEntropy 1 η ∂(C e).fst :=
    (integral_map measurable_fst.aemeasurable (measurable_dyadic_one_entropy (a+1)).aestronglyMeasurable).symm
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
          exact (div_le_iff₀ l2).1 he
      _ = t * Real.log 2 := by simp
  have e2 : (∫ p, dyadicEntropy 1 p.1 ∂(ν ⊗ₘ C).snd) = ∫ p, H p ∂(ν ⊗ₘ C).snd := rfl
  have : Real.log 2 ≤ t * Real.log 2 := mean.trans (by rw [e2, eq]; exact bound)
  nlinarith

/-- Score of a direction against a CP law. -/
def hMarkProjectionScore (l : ℕ) (θ : HSpace a) (P : Measure (HPair a)) :=
  ∫ p, hProjectedInformation l θ p.1 * depthCost l ∂P

theorem h_supported_mean_rate (P : Measure (HPair a)) [IsProbabilityMeasure P]
    (ω : Measure (HSpace a)) [IsProbabilityMeasure ω] {t : ℝ} (t0 : 0 ≤ t)
    (bound : ∀ᵐ θ ∂ω, ∃ K : ℝ, ∀ n, hMarkProjectionScore n θ P ≤ t * depthCost n + K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ θ, ∫ p, hProjectedInformation n θ p.1 ∂P ∂ω) ≤ t + ε := by
  let f n θ := ∫ p : HPair a, hProjectedInformation n θ p.1 ∂P
  have mf n : Measurable (f n) := ((measurable_hProjectedInformation_gen n (X := HSpace a × HPair a)
    measurable_fst measurable_snd.fst).stronglyMeasurable.integral_prod_right').measurable
  have fb n θ : 0 ≤ f n θ ∧ f n θ ≤ 1 := by
    refine ⟨integral_nonneg (fun _ => (hProjectedInformation_bounds ..).1), ?_⟩
    have H := norm_integral_le_of_norm_le_const (μ := P) (C := (1:ℝ))
      (f := fun p : HPair a => hProjectedInformation n θ p.1) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hProjectedInformation_bounds ..).1]
        exact (hProjectedInformation_bounds ..).2)
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using H)
  have cost n : depthCost n = ((n:ℝ) + 1) * Real.log 2 := by simp [depthCost, Real.log_pow, Real.log_inv]
  have lp n : 0 < depthCost n := by rw [cost]; positivity
  have infL : Tendsto depthCost atTop atTop := by
    simp_rw [funext cost]
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1:ℝ)))).atTop_mul_const
      (by positivity)
  let err n θ := max 0 (f n θ - t)
  have eb n θ : ‖err n θ‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left .. : 0 ≤ err n θ)]
    exact max_le zero_le_one (by linarith [(fb n θ).2])
  have cv : ∀ᵐ θ ∂ω, Tendsto (fun n => err n θ) atTop (𝓝 0) := by
    filter_upwards [bound] with θ h
    obtain ⟨K, hK⟩ := h
    apply squeeze_zero (fun _ => le_max_left ..) _ (infL.const_div_atTop (max 0 K))
    intro n; apply max_le (div_nonneg (le_max_left ..) (lp n).le)
    apply (le_div_iff₀ (lp n)).2
    have H := hK n
    simp only [hMarkProjectionScore, integral_mul_const] at H
    change f n θ * depthCost n ≤ _ at H
    linarith only [H, le_max_right 0 K, sub_mul (f n θ) t (depthCost n)]
  have me n : Measurable (err n) := measurable_const.max ((mf n).sub_const t)
  have lim := tendsto_integral_of_dominated_convergence (μ := ω) (fun _ => (1:ℝ))
    (fun n => (me n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (eb n)) cv
  simp only [integral_zero] at lim
  intro ε ep
  filter_upwards [lim.eventually_lt_const ep] with n hn
  have fi : Integrable (f n) ω := (integrable_const (1:ℝ)).mono' (mf n).aestronglyMeasurable
    (ae_of_all _ fun θ => by rw [Real.norm_eq_abs, abs_of_nonneg (fb n θ).1]; exact (fb n θ).2)
  have ei : Integrable (err n) ω :=
    (integrable_const (1:ℝ)).mono' (me n).aestronglyMeasurable (ae_of_all _ (eb n))
  have H := integral_mono fi ((integrable_const t).add ei) (fun θ => by
    change f n θ ≤ t + max 0 (f n θ - t); linarith only [le_max_right 0 (f n θ - t)])
  simp only [Pi.add_apply, integral_add (integrable_const t) ei, integral_const, measureReal_univ_eq_one,
    one_smul] at H
  exact H.trans (add_le_add_left hn.le _)

/-- Height one at a single mark in any horizontal dimension. -/
theorem h_height_one_at_supported_mark (P : Measure (HPair a)) (cp : DyadicCP P)
    {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1)
    (realized : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, ∫ p, hSliceDeficit t (l + 1) p ∂P ≤ ε)
    (mean : Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.1 ∂P)
    (ω : Measure (HSpace a)) [IsProbabilityMeasure ω] (fm : VecFourierMoments ω)
    (bound : ∀ᵐ θ ∂ω, ∃ K : ℝ, ∀ n, hMarkProjectionScore n θ P ≤ t * depthCost n + K) : t = 1 := by
  letI := cp.1
  obtain ⟨ν, C, mC, same, erg⟩ := dCPErgodicDecomposition P cp
  letI := mC
  have slices := h_slices_of_realized_deficit (ν : Measure (HPair a)) C (erg.mono fun _ h => h.1) t0.le
    (by rw [same]; exact realized)
  apply h_height_one_of_slice_projection (ν : Measure (HPair a)) C ω fm erg t0 t1 slices (same ▸ mean)
  rw [same]
  exact h_supported_mean_rate P ω t0.le bound

end Takagi
