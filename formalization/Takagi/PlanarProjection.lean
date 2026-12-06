import Takagi.PlanarCP
import Takagi.CPDimension

/-! The external planar projection theorem and its use with a single
distribution of components. Entropies used in the dimension tests are
normalized by minus the logarithm of the radius. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

abbrev PlanarLaw := ProbabilityMeasure (ObservationCube 2)
abbrev PlanarPair := PlanarLaw × ObservationCube 2

/-- Scalar coordinate of orthogonal projection onto the direction (a,1). -/
def scalarProjection (a : ℝ) (x : ObservationCube 2) : ℝ :=
  (a*(x 0 : ℝ)+(x 1 : ℝ))/Real.sqrt (1+a^2)

theorem measurable_scalarProjection : Measurable (fun p : ℝ × ObservationCube 2 => scalarProjection p.1 p.2) := by
  unfold scalarProjection; fun_prop

def projectionKernel : Kernel (ℝ × PlanarLaw) ℝ :=
  observableKernel (resampleLaw.comap Prod.snd measurable_snd)
    (fun p => scalarProjection p.1.1 p.2)
    (measurable_scalarProjection.comp (measurable_fst.fst.prodMk measurable_snd))

instance : IsMarkovKernel projectionKernel := observableKernel_markov ..

def localProjectionRate (nu : Measure ℝ) (t : ℝ) : Prop :=
  ∀ᵐ y ∂nu, Tendsto (fun r : ℝ => Real.log (nu.real (ball y r))/Real.log r) (𝓝[>] 0) (𝓝 t)

def cpEntropyDimension (P : Measure PlanarPair) : ℝ :=
  (∫ η, dyadicEntropy 1 η ∂P.fst)/Real.log 2

/-- External input from Meng Wu, arXiv:2503.21923v2, Theorem 1.5 and
Proposition 4.4, in the non-horizontal slope chart. The restriction
to boundary-free dyadic CP laws identifies their cube with [0,1)².
The orthogonal change of coordinates identifying a line with ℝ is isometric. -/
def MengWuPlanarProjection : Prop :=
  ∀ P : Measure PlanarPair, DyadicCP P → Ergodic dyadicMagnify P →
    (∀ᵐ p ∂P, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) →
    ∃ B : Set ℝ, B.Countable ∧ ∀ a ∉ B, ∀ᵐ η ∂P.fst,
      localProjectionRate (projectionKernel (a,η)) (min 1 (cpEntropyDimension P))

def projectedInformation (n : ℕ) (a : ℝ) (η : PlanarLaw) : ℝ :=
  let r := ((2:ℝ)⁻¹)^(n+1)
  ∫ y, clippedBallInfo (projectionKernel (a,η)) r y / (-Real.log r) ∂projectionKernel (a,η)

theorem measurable_projectedInformation (n : ℕ) :
    Measurable (fun p : ℝ × PlanarLaw => projectedInformation n p.1 p.2) := by
  let r := ((2:ℝ)⁻¹)^(n+1)
  let κ := projectionKernel
  let K : Kernel ((ℝ × PlanarLaw) × ℝ) ℝ := κ.comap (Prod.fst : (ℝ × PlanarLaw) × ℝ → _) measurable_fst
  have B : MeasurableSet {v : ((ℝ × PlanarLaw) × ℝ) × ℝ | dist v.2 v.1.2 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
  have m : Measurable (fun p : (ℝ × PlanarLaw) × ℝ => κ p.1 (ball p.2 r)) :=
    Kernel.measurable_kernel_prodMk_left (κ := K) B
  exact ((measurable_const.min (Real.measurable_log.comp m.ennreal_toReal).neg).div_const (-Real.log r)).stronglyMeasurable.integral_kernel_prod_right'.measurable

private theorem score_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] {r : ℝ} (p : 0<r) (q : r<1) (y : ℝ) :
    clippedBallInfo ν r y / (-Real.log r) ∈ Icc 0 1 :=
  ⟨div_nonneg (clippedBallInfo_bounds ν p q.le y).1 (neg_pos.mpr (Real.log_neg p q)).le,
   (div_le_one (neg_pos.mpr (Real.log_neg p q))).2 (clippedBallInfo_bounds ν p q.le y).2⟩

private theorem power_lt (n : ℕ) : ((2:ℝ)⁻¹)^(n+1)<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

theorem projectedInformation_bounds (n : ℕ) (a : ℝ) (η : PlanarLaw) :
    projectedInformation n a η ∈ Icc 0 1 := by
  let r := ((2:ℝ)⁻¹)^(n+1)
  let ν := projectionKernel (a,η)
  have bd := score_bounds ν (by positivity : 0<r) (power_lt n)
  have it := (clippedBallInfo_integrable ν (by positivity : 0<r) (power_lt n).le).div_const (-Real.log r)
  exact ⟨integral_nonneg (fun y => (bd y).1), (integral_mono it (integrable_const (1:ℝ)) (fun y => (bd y).2)).trans_eq (by simp)⟩

theorem projectedInformation_of_rate {a : ℝ} {η : PlanarLaw} {t : ℝ} (t1 : t≤1)
    (h : localProjectionRate (projectionKernel (a,η)) t) :
    Tendsto (fun n => projectedInformation n a η) atTop (𝓝 t) := by
  let r (n : ℕ) := ((2:ℝ)⁻¹)^(n+1)
  let ν := projectionKernel (a,η)
  have pos n : 0<r n := by positivity
  have tiny : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1),Eventually.of_forall pos⟩
  have lim : ∀ᵐ y ∂ν, Tendsto (fun n => clippedBallInfo ν (r n) y / (-Real.log (r n))) atTop (𝓝 t) := by
    filter_upwards [h] with y hy
    have H := (tendsto_const_nhds (x := (1:ℝ))).min (hy.comp tiny)
    rw [min_eq_right t1] at H
    apply H.congr; intro n
    have pp := neg_pos.mpr (Real.log_neg (pos n) (power_lt n))
    change min 1 (_/Real.log (r n)) = min (-Real.log (r n)) _ / _
    rw [←min_div_div_right pp.le,div_self pp.ne',neg_div_neg_eq]
  have seq := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1:ℝ))
    (fun n => ((clippedBallInfo_integrable ν (pos n) (power_lt n).le).div_const _).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun y => by
      have e := score_bounds ν (pos n) (power_lt n) y
      simpa only [Real.norm_eq_abs,abs_of_nonneg e.1] using e.2) lim
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using seq

/-- Direction averaging can be done separately for each ergodic law.
It does not require the exceptional sets to depend measurably on the law. -/
theorem wu_direction_average (wu : MengWuPlanarProjection) (P : Measure PlanarPair) (cp : DyadicCP P)
    (erg : Ergodic dyadicMagnify P) (faces : ∀ᵐ p ∂P, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0)
    (ω : Measure ℝ) [IsProbabilityMeasure ω] [NoAtoms ω] :
    Tendsto (fun n => ∫ a, ∫ η, projectedInformation n a η ∂P.fst ∂ω)
      atTop (𝓝 (min 1 (cpEntropyDimension P))) := by
  letI := cp.1
  obtain ⟨B,hB,rate⟩ := wu P cp erg faces
  have reg : ∀ᵐ a ∂ω, a ∉ B := by exact ae_iff.2 (by simpa using hB.measure_zero ω)
  have bd n a η : ‖projectedInformation n a η‖≤1 := by
    have b := projectedInformation_bounds n a η
    simpa only [Real.norm_eq_abs,abs_of_nonneg b.1] using b.2
  have inner : ∀ᵐ a ∂ω, Tendsto (fun n => ∫ η, projectedInformation n a η ∂P.fst) atTop (𝓝 (min 1 (cpEntropyDimension P))) := by
    filter_upwards [reg] with a ha
    have e := tendsto_integral_of_dominated_convergence (μ := P.fst) (fun _ => (1:ℝ))
      (fun n => ((measurable_projectedInformation n).comp measurable_prodMk_left).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (bd n a))
      ((rate a ha).mono fun η h => projectedInformation_of_rate (min_le_left ..) h)
    simpa using e
  have result := tendsto_integral_of_dominated_convergence (μ := ω) (fun _ => (1:ℝ))
    (fun n => (measurable_projectedInformation n).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun a => by
      exact (norm_integral_le_of_norm_le_const (μ := P.fst) (Eventually.of_forall (bd n a))).trans_eq (by simp)) inner
  simpa using result

/-- Before using the one-bit mean bound, the lower component estimate
and the upper projection average already force the truncated dimension
of almost every component to equal t. -/
theorem ae_truncated_dimension_eq {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {g : E → ℝ} (ig : Integrable g μ) {t : ℝ} (t1 : t≤1) (lower : ∀ᵐ e ∂μ, t≤g e)
    (upper : (∫ e, min 1 (g e) ∂μ) ≤ t) : ∀ᵐ e ∂μ, min 1 (g e) = t := by
  have it : Integrable (fun e => min 1 (g e)) μ := by
    have h := (ig.sub (integrable_const 1)).pos_part
    exact (ig.sub h).congr (Eventually.of_forall fun e => by simp only [Pi.sub_apply]; rcases le_total (g e) 1 with h|h <;> simp [h,sub_nonpos,sub_nonneg] )
  have nn := lower.mono fun e h => sub_nonneg.mpr (le_min t1 h)
  have zero : ∫ e, min 1 (g e)-t ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae nn)
    rw [integral_sub it (integrable_const t)]; simpa using sub_nonpos.mpr upper
  have same := (integral_eq_zero_iff_of_nonneg_ae nn (it.sub (integrable_const t))).1 zero
  filter_upwards [same] with e he
  exact sub_eq_zero.mp he

/-- The arithmetic conclusion of the planar projection argument on one
probability space of components. -/
theorem height_one_of_component_estimates {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {g : E → ℝ} (ig : Integrable g μ) {t : ℝ} (t1 : t≤1) (lower : ∀ᵐ e ∂μ, t≤g e)
    (mean : 1≤∫ e, g e ∂μ) (upper : (∫ e, min 1 (g e) ∂μ) ≤ t) : t=1 := by
  apply le_antisymm t1
  apply le_of_not_gt; intro lt
  have same := ae_truncated_dimension_eq μ ig t1 lower upper
  have gEq : g =ᵐ[μ] fun _ => t := by
    filter_upwards [same] with e he
    rcases le_total (g e) 1 with h|h
    · simpa only [min_eq_right h] using he
    · rw [min_eq_left h] at he; linarith
  rw [integral_congr_ae gEq] at mean; exact (not_le_of_gt lt) (by simpa using mean)

end Takagi
