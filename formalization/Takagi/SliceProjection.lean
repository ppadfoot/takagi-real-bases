import Takagi.CPSliceDimension
import Takagi.SliceEntropy
import Takagi.BranchInformation

/-! # Projections of the components through their slices

Power bounds on balls are recorded by countably many rational conditions,
which keeps them measurable in the measure and the centre. For a typical
measure of an ergodic CP component they hold for the horizontal marginal and
for the slices. Projected information is compared with the grid entropy of
the image by the slope form. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem measurable_open_ball_kernel {S : Type*} [MeasurableSpace S] (κ : Kernel S ℝ) [IsSFiniteKernel κ] (r : ℝ) :
    Measurable (fun z : S × ℝ => κ z.1 (ball z.2 r)) := by
  let K : Kernel (S × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  have ht : MeasurableSet {x : (S × ℝ) × ℝ | dist x.2 x.1.2 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
  exact Kernel.measurable_kernel_prodMk_left (κ := K) ht

/-- A power bound on rational balls below a rational radius. -/
def FrostmanAt (ν : Measure ℝ) (y s : ℝ) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ ∀ r : ℚ, 0 < r → (r:ℝ) < δ → ν (ball y r) ≤ ENNReal.ofReal ((r:ℝ) ^ s)

/-- Every rational ball has positive mass. -/
def PosAt (ν : Measure ℝ) (y : ℝ) : Prop := ∀ r : ℚ, 0 < r → 0 < ν (ball y r)

theorem measurableSet_frostmanAt {S : Type*} [MeasurableSpace S] (κ : Kernel S ℝ) [IsSFiniteKernel κ]
    {Z : S → ℝ} (mZ : Measurable Z) (s : ℝ) : MeasurableSet {q | FrostmanAt (κ q) (Z q) s} := by
  simp only [FrostmanAt, setOf_exists, setOf_and, setOf_forall]
  refine MeasurableSet.iUnion fun δ => (MeasurableSet.const _).inter (MeasurableSet.iInter fun r =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
  have m : Measurable (fun q => κ q (ball (Z q) r)) :=
    (measurable_open_ball_kernel κ r).comp (measurable_id.prodMk mZ)
  exact measurableSet_le m measurable_const

theorem measurableSet_posAt {S : Type*} [MeasurableSpace S] (κ : Kernel S ℝ) [IsSFiniteKernel κ]
    {Z : S → ℝ} (mZ : Measurable Z) : MeasurableSet {q | PosAt (κ q) (Z q)} := by
  simp only [PosAt, setOf_forall]
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt measurable_const ((measurable_open_ball_kernel κ r).comp (measurable_id.prodMk mZ))

theorem PosAt.pos {ν : Measure ℝ} {y : ℝ} (h : PosAt ν y) {r : ℝ} (hr : 0 < r) : 0 < ν (ball y r) := by
  obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn hr
  exact (h q (by exact_mod_cast hq0)).trans_le (measure_mono (ball_subset_ball hqr.le))

theorem posAt_of_ae (ν : Measure ℝ) : ∀ᵐ y ∂ν, PosAt ν y :=
  (ae_positive_balls ν).mono fun y h r hr => h r (by exact_mod_cast hr)

/-- Rational power bounds give the real power bounds at all small radii. -/
theorem FrostmanAt.eventually {ν : Measure ℝ} {y s : ℝ} (h : FrostmanAt ν y s) :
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

theorem frostmanAt_of_tendsto {ν : Measure ℝ} [IsFiniteMeasure ν] {y v s : ℝ}
    (h : Tendsto (fun r : ℝ => Real.log (ν (ball y r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 v)) (hs : s < v) :
    FrostmanAt ν y s := by
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), s < Real.log (ν (ball y r)).toReal / Real.log r ∧ r < 1 :=
    (h.eventually (lt_mem_nhds hs)).and (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun r hr => hr.2)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨δ, hδ0, hδε⟩ := exists_rat_btwn hε
  refine ⟨δ, by exact_mod_cast hδ0, fun r hr0 hrδ => ?_⟩
  have hr0' : (0:ℝ) < r := by exact_mod_cast hr0
  have mem : (r:ℝ) ∈ u ∩ Ioi 0 := ⟨hball (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0']; linarith), hr0'⟩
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


/-- Good slice point: positive balls and power bounds below the exponent. -/
def SliceGood (v : ℝ) (q : PlanarLaw × ℝ) (y : ℝ) : Prop :=
  PosAt (sliceKernel q) y ∧ ∀ s : ℚ, (s:ℝ) < v → FrostmanAt (sliceKernel q) y s

theorem measurableSet_sliceGood (v : ℝ) : MeasurableSet {z : (PlanarLaw × ℝ) × ℝ | SliceGood v z.1 z.2} := by
  let K : Kernel ((PlanarLaw × ℝ) × ℝ) ℝ := sliceKernel.comap Prod.fst measurable_fst
  simp only [SliceGood, setOf_and, setOf_forall]
  exact (measurableSet_posAt K measurable_snd).inter (MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun _ => measurableSet_frostmanAt K measurable_snd s)

/-- For a typical measure of an ergodic CP component, the horizontal marginal
and the slices satisfy power bounds below their dimensions. -/
theorem cp_typical_bounds {P : Measure PlanarPair} (cp : DyadicCP P) (erg : Ergodic dyadicMagnify P) :
    ∀ᵐ η ∂P.fst,
      (∀ᵐ x ∂horizKernel η, ∀ s : ℚ, (s:ℝ) < cpEntropyDimension P - cpSliceDimension P →
        FrostmanAt (horizKernel η) x s) ∧
      (∀ᵐ z ∂(horizKernel η ⊗ₘ Kernel.sectR sliceKernel η), SliceGood (cpSliceDimension P) (η, z.1) z.2) := by
  letI := cp.1
  have ad := cp.2.1
  obtain ⟨H, V⟩ := ergodic_cp_slice_dimensions cp erg
  have mf : Measurable (fun p : PlanarPair => (sliceState p, cubeY p.2)) :=
    measurable_sliceState.prodMk (measurable_cubeY.comp measurable_snd)
  have mSG := measurableSet_sliceGood (cpSliceDimension P)
  have V' : ∀ᵐ q ∂P.map sliceState, ∀ᵐ y ∂sliceKernel q, SliceGood (cpSliceDimension P) q y := by
    filter_upwards [V] with q hq
    filter_upwards [hq, posAt_of_ae (sliceKernel q)] with y hy hp
    exact ⟨hp, fun s hs => frostmanAt_of_tendsto hy hs⟩
  have J := Measure.ae_compProd_of_ae_ae mSG V'
  rw [← slice_joint ad, ae_map_iff mf.aemeasurable mSG] at J
  rw [ad.disintegrate] at J
  have J2 := Measure.ae_ae_of_ae_compProd J
  rw [← ad.disintegrate] at J2
  filter_upwards [H, J2] with η hH hV
  refine ⟨hH.mono fun x hx s hs => frostmanAt_of_tendsto hx hs, ?_⟩
  have mS' : MeasurableSet {z : ℝ × ℝ | SliceGood (cpSliceDimension P) (η, z.1) z.2} :=
    (measurable_prodMk_left.prodMap measurable_id) mSG
  rw [← planar_disintegration, ae_map_iff measurable_cubePair.aemeasurable mS']
  exact hV


theorem slopeProj_real (a : ℝ) (z : ℝ × ℝ) : slopeProj a z = z.2 + a * z.1 := by
  simp [slopeProj, mul_comm]

/-- Image of a planar law by the slope form of a direction. -/
def slopeImage (a : ℝ) (η : PlanarLaw) : Measure ℝ := (η.val.map cubePair).map (slopeProj a)

instance (a : ℝ) (η : PlanarLaw) : IsProbabilityMeasure (slopeImage a η) := by
  unfold slopeImage
  haveI : IsProbabilityMeasure (η.val.map cubePair) := isProbabilityMeasure_map measurable_cubePair.aemeasurable
  exact isProbabilityMeasure_map (measurable_slopeProj' a).aemeasurable

theorem projectionKernel_eq (a : ℝ) (η : PlanarLaw) :
    projectionKernel (a, η) = (slopeImage a η).map (fun y => y / Real.sqrt (1 + a ^ 2)) := by
  rw [slopeImage, Measure.map_map (by fun_prop) (measurable_slopeProj' a),
    Measure.map_map ((by fun_prop : Measurable fun y : ℝ => y / Real.sqrt (1 + a ^ 2)).comp (measurable_slopeProj' a))
      measurable_cubePair]
  change η.val.map (fun x => scalarProjection a x) = _
  congr 1; funext x
  simp only [Function.comp_apply, slopeProj_real, cubePair, cubeX, cubeY, scalarProjection]
  ring

theorem slopeImage_support (a : ℝ) (η : PlanarLaw) :
    ∀ᵐ y ∂slopeImage a η, y ∈ Icc (-(1 + |a|)) (1 + |a|) := by
  have m1 : MeasurableSet (Icc (-(1 + |a|)) (1 + |a|)) := measurableSet_Icc
  rw [slopeImage, ae_map_iff (p := fun y => y ∈ Icc (-(1 + |a|)) (1 + |a|)) (measurable_slopeProj' a).aemeasurable m1,
    ae_map_iff (p := fun z => slopeProj a z ∈ Icc (-(1 + |a|)) (1 + |a|)) measurable_cubePair.aemeasurable
      ((measurable_slopeProj' a) m1)]
  apply Eventually.of_forall; intro v
  simp only [mem_preimage, slopeProj_real, cubePair, cubeX, cubeY, mem_Icc]
  have h0 := (v 0).2; have h1 := (v 1).2
  have : |(v 1 : ℝ) + a * (v 0 : ℝ)| ≤ 1 + |a| := by
    calc |(v 1 : ℝ) + a * (v 0 : ℝ)| ≤ |(v 1 : ℝ)| + |a| * |(v 0 : ℝ)| := by
          rw [← abs_mul]; exact abs_add _ _
      _ ≤ 1 + |a| * 1 := by
          gcongr
          · rw [abs_of_nonneg h1.1]; exact h1.2
          · rw [abs_of_nonneg h0.1]; exact h0.2
      _ = 1 + |a| := by ring
  exact abs_le.1 this

/-- Projected information bounds the grid entropy of the slope image at the
rescaled mesh, up to a constant depending only on the direction. -/
theorem projectedInformation_ge_grid (n : ℕ) (a : ℝ) (η : PlanarLaw)
    (hc : Real.sqrt (1 + a ^ 2) * ((2:ℝ)⁻¹) ^ (n + 1) ≤ 1) :
    scalarGridEntropy (slopeImage a η) 0 (Real.sqrt (1 + a ^ 2) * ((2:ℝ)⁻¹) ^ (n + 1)) - (2 * (1 + |a|) + 5) ≤
      projectedInformation n a η * ((n + 1) * Real.log 2) := by
  set c := Real.sqrt (1 + a ^ 2)
  set r := ((2:ℝ)⁻¹) ^ (n + 1)
  set ν := slopeImage a η
  have c1 : 1 ≤ c := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg a])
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
  have pk : projectionKernel (a, η) = ν' := projectionKernel_eq a η
  have proj : projectedInformation n a η * (-Real.log r) = ∫ y, clippedBallInfo ν' r y ∂ν' := by
    unfold projectedInformation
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
  have key := (translated_grid_entropy_error ν (by positivity) (slopeImage_support a η) 0 cr0 hc).2
  have mono := integral_mono i1 i2 pt
  linarith


theorem slopeImage_eq (a : ℝ) (η : PlanarLaw) :
    slopeImage a η = (horizKernel η ⊗ₘ Kernel.sectR sliceKernel η).map (slopeProj a) := by
  rw [slopeImage, planar_disintegration]

/-- Mean clipped ball information of slices with power bounds below `v`. -/
theorem clipped_mean_lower (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (γ : Kernel ℝ ℝ) [IsMarkovKernel γ]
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
  have ρle : ∀ᶠ n in atTop, ρ n ≤ 1 := ρsmall.eventually (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun r hr => hr.2.le)
  set f := fun (n : ℕ) (z : ℝ × ℝ) => clippedBallInfo (γ z.1) (ρ n) z.2
  have mf (n : ℕ) : Measurable (f n) := measurable_clippedBallInfo_kernel γ (ρ n)
  -- pointwise eventual bound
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
  -- the case of a negative bound
  rcases lt_or_le c' 0 with hneg | hnn
  · filter_upwards [ρle] with n hρ1
    have : 0 ≤ ∫ z, f n z ∂μ := integral_nonneg fun z => (clippedBallInfo_bounds (γ z.1) (ρpos n) hρ1 z.2).1
    have h := mul_neg_of_neg_of_pos hneg (Lpos n)
    change c' * L n ≤ ∫ z, f n z ∂μ
    linarith
  have c''0 : 0 ≤ c'' := by linarith
  -- truncation
  set g := fun (n : ℕ) (z : ℝ × ℝ) => max 0 (min (f n z / L n) c'')
  have mg (n : ℕ) : Measurable (g n) := measurable_const.max (((mf n).div_const _).min measurable_const)
  have gb (n : ℕ) (z : ℝ × ℝ) : ‖g n z‖ ≤ c'' := by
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
  have fnn (z : ℝ × ℝ) : 0 ≤ f n z := (clippedBallInfo_bounds (γ z.1) (ρpos n) hρ1 z.2).1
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


/-- Through its slices every direction sees at least the slice dimension, truncated at one. -/
theorem slice_projection_lower (η : PlanarLaw) {v : ℝ}
    (good : ∀ᵐ z ∂(horizKernel η ⊗ₘ Kernel.sectR sliceKernel η), SliceGood v (η, z.1) z.2)
    (a : ℝ) {c' : ℝ} (hc' : c' < min 1 v) : ∀ᶠ n : ℕ in atTop, c' ≤ projectedInformation n a η := by
  set c := Real.sqrt (1 + a ^ 2)
  have c1 : 1 ≤ c := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg a])
  set K := 2 * (1 + |a|) + 5
  obtain ⟨c'', h1, h2⟩ := exists_between hc'
  set μ := horizKernel η ⊗ₘ Kernel.sectR sliceKernel η
  set γ := Kernel.sectR sliceKernel η
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Ltend : Tendsto (fun n : ℕ => ((n:ℝ) + 1) * Real.log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const l2
  have small : Tendsto (fun n : ℕ => c * ((2:ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    simpa using this.const_mul c
  have mean := clipped_mean_lower μ γ (good.mono fun z hz => hz) c1 h2
  filter_upwards [mean, small.eventually (gt_mem_nhds one_pos),
    Ltend.eventually_ge_atTop ((1 + K) / (c'' - c'))] with n hn hsm hL
  set L := ((n:ℝ) + 1) * Real.log 2
  have Lpos : 0 < L := by positivity
  set r := c * ((2:ℝ)⁻¹) ^ (n + 1)
  have r0 : 0 < r := by positivity
  have grid : scalarGridEntropy (slopeImage a η) 0 r - K ≤ projectedInformation n a η * L :=
    projectedInformation_ge_grid n a η hsm.le
  have rem := remainder_info_lower (horizKernel η) γ γ (fun _ => le_rfl) a (slopeImage a η)
    (le_of_eq (slopeImage_eq a η).symm) (a := 0) r0 hsm.le (R := 1 + |a|)
    (by
      have := slopeImage_support a η
      rw [slopeImage_eq, ae_map_iff (p := fun y => y ∈ Icc (-(1 + |a|)) (1 + |a|))
        (measurable_slopeProj' a).aemeasurable measurableSet_Icc] at this
      exact this)
  rw [← slopeImage_eq] at rem
  have rem' : ∫ z, clippedBallInfo (γ z.1) r z.2 ∂μ - 1 ≤ scalarGridEntropy (slopeImage a η) 0 r := rem
  have gap : 1 + K ≤ (c'' - c') * L := by
    have := (div_le_iff₀ (sub_pos.2 h1)).1 hL; linarith
  have : c' * L ≤ projectedInformation n a η * L := by nlinarith
  exact le_of_mul_le_mul_right this Lpos

/-- Fourier moments of a direction law for every exponent below one. -/
def FourierMoments (ω : Measure ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ p Cω : ℝ, 1 < p ∧ 1 ≤ Cω ∧ ∀ e : ℝ, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
    ∫ ξ, ‖charFun ω (ξ • e)‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2)

/-- Lemma B.1 at a typical component measure: a positive horizontal dimension
gives a gain over the slice dimension in almost every direction. -/
theorem slice_projection_gain (η : PlanarLaw) {t v h0 : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hv : t ≤ v) (hh : 0 < h0)
    (good : ∀ᵐ z ∂(horizKernel η ⊗ₘ Kernel.sectR sliceKernel η), SliceGood v (η, z.1) z.2)
    (horiz : ∀ᵐ x ∂horizKernel η, FrostmanAt (horizKernel η) x h0)
    (ω : Measure ℝ) [IsProbabilityMeasure ω] (fm : FourierMoments ω) :
    ∀ᵐ a ∂ω, ∃ c' > t, ∀ᶠ n : ℕ in atTop, c' ≤ projectedInformation n a η := by
  obtain ⟨p, Cω, hp, hC, hω⟩ := fm ((1 - t) / 2) (by linarith) (by linarith)
  set μ := horizKernel η
  set γ := Kernel.sectR sliceKernel η
  have bounded : ∀ᵐ z ∂(μ ⊗ₘ γ), ‖z.1‖ ≤ 1 ∧ |z.2| ≤ 1 := by
    have mS : MeasurableSet {z : ℝ × ℝ | ‖z.1‖ ≤ 1 ∧ |z.2| ≤ 1} :=
      (measurableSet_le measurable_fst.norm measurable_const).inter (measurableSet_le measurable_snd.abs measurable_const)
    rw [← planar_disintegration, ae_map_iff measurable_cubePair.aemeasurable mS]
    apply Eventually.of_forall; intro w
    simp only [mem_setOf_eq, cubePair, cubeX, cubeY, Real.norm_eq_abs]
    exact ⟨abs_le.2 ⟨by linarith [(w 0).2.1], (w 0).2.2⟩, abs_le.2 ⟨by linarith [(w 1).2.1], (w 1).2.2⟩⟩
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
  obtain ⟨δ, hδ, gain⟩ := slice_gain_entropy (E := ℝ) μ γ ω (M0 := 1) (t := t) (ρ := (1 - t) / 2) (p := p) (Cω := Cω)
    (h := h0) ht0 ht1.le (by linarith) hp hC hh hω bounded MeasurableSet.univ (by simp) horiz' slices
  filter_upwards [gain] with a ha
  set c := Real.sqrt (1 + a ^ 2)
  have c1 : 1 ≤ c := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg a])
  set K := 2 * (1 + |a|) + 5
  refine ⟨t + δ / 2, by linarith, ?_⟩
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Ltend : Tendsto (fun n : ℕ => ((n:ℝ) + 1) * Real.log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const l2
  have small : Tendsto (fun n : ℕ => c * ((2:ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    simpa using this.const_mul c
  have g := (tendsto_add_atTop_nat 1).eventually (ha c c1 (fun _ => 0))
  filter_upwards [g, small.eventually (gt_mem_nhds one_pos), Ltend.eventually_ge_atTop (K / (δ / 2))] with n hn hsm hL
  set L := ((n:ℝ) + 1) * Real.log 2
  have Lpos : 0 < L := by positivity
  have grid : scalarGridEntropy (slopeImage a η) 0 (c * ((2:ℝ)⁻¹) ^ (n + 1)) - K ≤ projectedInformation n a η * L :=
    projectedInformation_ge_grid n a η hsm.le
  rw [slopeImage_eq] at grid
  have e : c * (1 / 2 : ℝ) ^ (n + 1) = c * ((2:ℝ)⁻¹) ^ (n + 1) := by norm_num
  simp only [e] at hn
  push_cast at hn
  have hn' : (t + δ) * L ≤ scalarGridEntropy (Measure.map (slopeProj a) (μ ⊗ₘ γ)) 0 (c * ((2:ℝ)⁻¹) ^ (n + 1)) := hn
  have grid' : scalarGridEntropy (Measure.map (slopeProj a) (μ ⊗ₘ γ)) 0 (c * ((2:ℝ)⁻¹) ^ (n + 1)) - K ≤
      projectedInformation n a η * L := grid
  have gap : K ≤ δ / 2 * L := by have := (div_le_iff₀ (by linarith : (0:ℝ) < δ / 2)).1 hL; linarith
  have : (t + δ / 2) * L ≤ projectedInformation n a η * L := by nlinarith
  exact le_of_mul_le_mul_right this Lpos

end Takagi
