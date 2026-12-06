import Takagi.SimilarityProcess
import Takagi.GeometricDimension

/-! The stationary similarity entropy formula. At the sampled branch the
weighted child law equals the image of the child probability by a similarity.
All ball information, including its limit and its domination, is then
derived from these measures. Natural logarithms are used throughout. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

variable {X S E : Type*} [MeasurableSpace X] [MeasurableSpace S] [MetricSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [HasBesicovitchCovering E]

/-- At each sampled transition, the branch mass is a weighted image of the
child probability. This is the similarity hypothesis of Proposition (E). -/
def SimilarityBranch {μ : Measure X} (T : X → X) (s : X → S) (Z : X → E)
    (ρ ν : Kernel S E) (q : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ f : E → E, (∀ a b, dist (f a) (f b)=q*dist a b) ∧ f (Z (T x))=Z x ∧
    ρ (s x)=ρ (s x) univ • (ν (s (T x))).map f

private theorem similarity_ball_step {μ : Measure X} {T : X → X} {s : X → S} {Z : X → E}
    {ρ ν : Kernel S E} {q : ℝ} (hq : 0<q) (step : SimilarityBranch (μ := μ) T s Z ρ ν q) (R : ℝ) :
    ∀ᵐ x ∂μ, ∀ n : ℕ,
      ρ (s x) (closedBall (Z x) (R*q^(n+1))) =
      ρ (s x) univ * ν (s (T x)) (closedBall (Z (T x)) (R*q^n)) := by
  filter_upwards [step] with x hx
  obtain ⟨f,distf,center,law⟩ := hx
  have lip : LipschitzWith q.toNNReal f := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.coe_toNNReal _ hq.le]; exact (distf a b).le
  intro n
  let B := closedBall (Z x) (R*q^(n+1))
  have pre : f ⁻¹' B = closedBall (Z (T x)) (R*q^n) := by
    ext y
    change dist (f y) (Z x) ≤ R*q^(n+1) ↔ _
    rw [←center,distf,show R*q^(n+1)=q*(R*q^n) by ring]
    exact ⟨fun h => le_of_mul_le_mul_left h hq,fun h => mul_le_mul_of_nonneg_left h hq.le⟩
  calc
    _ = (ρ (s x) univ • (ν (s (T x))).map f) B := congrArg (fun m : Measure E => m B) law
    _ = _ := by rw [Measure.smul_apply,Measure.map_apply lip.continuous.measurable measurableSet_closedBall,pre,smul_eq_mul]

/-- The probability of a ball at every scale is positive at the observed
branch and parent centers. -/
private theorem observed_positive {μ : Measure X} [IsProbabilityMeasure μ]
    (m : Measure S) [IsFiniteMeasure m] (ρ ν : Kernel S E) [IsFiniteKernel ρ]
    (dom : ∀ a, ρ a≤ν a) (s : X → S) (Z : X → E) (ms : Measurable s) (mz : Measurable Z)
    (joint : μ.map (fun x => (s x,Z x))=m ⊗ₘ ρ) (r : ℕ → ℝ) (hr : ∀ n, 0<r n) :
    ∀ᵐ x ∂μ, ∀ n, 0<(ρ (s x)) (closedBall (Z x) (r n)) ∧ 0<(ν (s x)) (closedBall (Z x) (r n)) := by
  have mb : MeasurableSet {z : S × E | ∀ n, 0<(ρ z.1) (closedBall z.2 (r n))} := by
    simp only [setOf_forall]; exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_ball_kernel ρ (r n))
  have H := Measure.ae_compProd_of_ae_ae (μ := m) mb (Eventually.of_forall (fun a =>
    (ae_positive_balls (ρ a)).mono (fun y hy n => (hy _ (hr n)).trans_le (measure_mono ball_subset_closedBall))))
  rw [←joint,ae_map_iff (ms.prodMk mz).aemeasurable mb] at H
  exact H.mono fun x hx n => ⟨hx n,(hx n).trans_le (dom _ _)⟩

private theorem full_branch_ball {ρ ν : Measure E} [IsProbabilityMeasure ν] (le : ρ≤ν)
    {B : Set E} (mb : MeasurableSet B) (full : ν B=1) : ρ B=ρ univ := by
  have z : ν Bᶜ=0 := by rw [measure_compl mb (measure_ne_top ν _),measure_univ,full,tsub_self]
  have rz : ρ Bᶜ=0 := le_bot_iff.1 ((le Bᶜ).trans_eq z)
  simpa [rz] using (measure_add_measure_compl (μ := ρ) mb)

/-- Geometric ball-mass rate for a stationary similarity process. The
numerator is the mean branch information before observing the point minus
its mean posterior information. The law of the state may be singular. -/
theorem stationary_similarity_mass_rate {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (erg : Ergodic T μ)
    (m : Measure S) [IsFiniteMeasure m] (ρ ν : Kernel S E) [IsFiniteKernel ρ] [IsMarkovKernel ν]
    (dom : ∀ a, ρ a≤ν a) (s : X → S) (Z : X → E) (ms : Measurable s) (mz : Measurable Z)
    (joint : μ.map (fun x => (s x,Z x))=m ⊗ₘ ρ)
    {R q : ℝ} (hR : 0<R) (hq : 0<q) (h1 : q<1)
    (full : ∀ᵐ x ∂μ, ν (s x) (closedBall (Z x) R)=1)
    (step : SimilarityBranch (μ := μ) T s Z ρ ν q) :
    let r := fun n : ℕ => R*q^n
    let W := fun x => -Real.log (ρ (s x) univ).toReal
    let g := limitingInfo ρ ν s Z r
    Integrable W μ ∧ Integrable g μ ∧
    ∀ᵐ x ∂μ, (∀ n, 0<ν (s x) (closedBall (Z x) (r n))) ∧
      Tendsto (fun n : ℕ => -Real.log (ν (s x) (closedBall (Z x) (r n))).toReal/n)
        atTop (𝓝 ((∫ x, W x ∂μ)-(∫ x, g x ∂μ))) := by
  intro r W g
  let F := scaleInfo ρ ν s Z r
  let A (n : ℕ) (x : X) := -Real.log (ν (s x) (closedBall (Z x) (r n))).toReal
  have rad (n : ℕ) : 0<r n ∧ r n≤R :=
    ⟨mul_pos hR (pow_pos hq n),mul_le_of_le_one_right hR.le (pow_le_one₀ hq.le h1.le)⟩
  have tiny : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).const_mul R,
      Eventually.of_forall (fun n => (rad n).1)⟩
  obtain ⟨mf,mg,conv,D,mD,iD,bounded⟩ := realized_branch_information m ρ ν dom s Z ms mz joint r rad tiny
  have W0 : F 0 =ᵐ[μ] W := full.mono fun x H => by
    change -Real.log ((ρ (s x) (closedBall (Z x) (R*q^0)) / ν (s x) (closedBall (Z x) (R*q^0))).toReal)=_
    rw [pow_zero,mul_one,full_branch_ball (dom _) measurableSet_closedBall H,H,div_one]
  have iw : Integrable W μ := (iD.mono (mf 0).aestronglyMeasurable
    (bounded.mono (fun x h => (h 0).trans (le_abs_self _)))).congr W0
  have ig : Integrable g μ := iD.mono mg.aestronglyMeasurable (by
    filter_upwards [bounded,conv] with x H lim
    exact (le_of_tendsto (continuous_abs.continuousAt.tendsto.comp lim) (Eventually.of_forall H)).trans (le_abs_self _))
  have mw : Measurable W := (((ρ.measurable_coe MeasurableSet.univ).comp ms).ennreal_toReal.log).neg
  have pos := observed_positive m ρ ν dom s Z ms mz joint r (fun n => (rad n).1)
  have rec : ∀ᵐ x ∂μ, ∀ n, A (n+1) x = A n (T x)+W x-F (n+1) x := by
    filter_upwards [pos,erg.toMeasurePreserving.quasiMeasurePreserving.ae pos,
      similarity_ball_step hq step R] with x hp ht hstep
    intro n
    let B := closedBall (Z x) (r (n+1))
    have wb : 0<ρ (s x) univ := (hp n).1.trans_le (measure_mono (subset_univ _))
    have h := congrArg ENNReal.toReal (hstep n)
    rw [ENNReal.toReal_mul] at h
    change (ρ (s x) B).toReal=(ρ (s x) univ).toReal*(ν (s (T x)) (closedBall (Z (T x)) (r n))).toReal at h
    change -Real.log (ν (s x) B).toReal = -Real.log (ν (s (T x)) (closedBall (Z (T x)) (r n))).toReal+
      -Real.log (ρ (s x) univ).toReal - -Real.log ((ρ (s x) B / ν (s x) B).toReal)
    rw [ENNReal.toReal_div,Real.log_div (ENNReal.toReal_pos (hp (n+1)).1.ne' (measure_ne_top _ _)).ne'
      (ENNReal.toReal_pos (hp (n+1)).2.ne' (measure_ne_top _ _)).ne',h,
      Real.log_mul (ENNReal.toReal_pos wb.ne' (measure_ne_top _ _)).ne'
        (ENNReal.toReal_pos (ht n).2.ne' (measure_ne_top _ _)).ne']
    ring
  have tel (n : ℕ) : ∀ᵐ x ∂μ, A n x = birkhoffSum T W n x -
      ∑ j ∈ Finset.range n, F (n-j) (T^[j] x) := by
    induction n with
    | zero => exact full.mono (fun x h => by simp [A,r,h,birkhoffSum])
    | succ n ih =>
      filter_upwards [rec,erg.toMeasurePreserving.quasiMeasurePreserving.ae ih] with x h ihx
      rw [h n,ihx,birkhoffSum_succ',Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub,Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.sub_zero]
      ring
  refine ⟨iw,ig,?_⟩
  filter_upwards [ae_all_iff.2 tel,pos,ergodic_timeMean erg mw iw,
    ergodic_diagonal_mean erg F g D mf mg mD iD bounded conv] with x htel hp wlim glim
  refine ⟨fun n => (hp n).2,?_⟩
  apply (wlim.sub glim).congr
  intro n
  change _ = A n x / n
  rw [htel n,sub_div]; rfl

/-- Stationary similarity entropy formula at the observed point. The
numerator is the mean branch information before observing the point minus
its mean posterior information. The law of the state may be singular. -/
theorem stationary_similarity_dimension {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (erg : Ergodic T μ)
    (m : Measure S) [IsFiniteMeasure m] (ρ ν : Kernel S E) [IsFiniteKernel ρ] [IsMarkovKernel ν]
    (dom : ∀ a, ρ a≤ν a) (s : X → S) (Z : X → E) (ms : Measurable s) (mz : Measurable Z)
    (joint : μ.map (fun x => (s x,Z x))=m ⊗ₘ ρ)
    {R q : ℝ} (hR : 0<R) (hq : 0<q) (h1 : q<1)
    (full : ∀ᵐ x ∂μ, ν (s x) (closedBall (Z x) R)=1)
    (step : SimilarityBranch (μ := μ) T s Z ρ ν q) :
    let r := fun n : ℕ => R*q^n
    let W := fun x => -Real.log (ρ (s x) univ).toReal
    let g := limitingInfo ρ ν s Z r
    Integrable W μ ∧ Integrable g μ ∧
    ∀ᵐ x ∂μ, Tendsto (fun u : ℝ => Real.log ((ν (s x)) (ball (Z x) u)).toReal / Real.log u)
      (𝓝[>] 0) (𝓝 (((∫ x, W x ∂μ)-(∫ x, g x ∂μ))/(-Real.log q))) := by
  obtain ⟨iw,ig,rate⟩ := stationary_similarity_mass_rate erg m ρ ν dom s Z ms mz joint hR hq h1 full step
  exact ⟨iw,ig,rate.mono (fun x H => dimension_of_geometric_rate (ν (s x)) (Z x) hR hq h1 H.1 H.2)⟩

/-- If the joint sampling law disintegrates over the unlabelled parent
state, a common geometric rate holds for almost every center of almost
every conditional probability. The resulting limit is over all open balls. -/
theorem conditional_dimension_of_sample_rate {P : Type*} [MeasurableSpace P]
    (μ : Measure X) (m : Measure P) [IsFiniteMeasure m] (ν : Kernel P E) [IsMarkovKernel ν]
    (s : X → P) (Z : X → E) (ms : Measurable s) (mz : Measurable Z)
    (joint : μ.map (fun x => (s x,Z x))=m ⊗ₘ ν)
    {R q L : ℝ} (hR : 0<R) (hq : 0<q) (h1 : q<1)
    (rate : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => -Real.log (ν (s x) (closedBall (Z x) (R*q^n))).toReal/n) atTop (𝓝 L)) :
    ∀ᵐ a ∂m, ∀ᵐ y ∂ν a, Tendsto (fun u : ℝ => Real.log (ν a (ball y u)).toReal/Real.log u)
      (𝓝[>] 0) (𝓝 (L/(-Real.log q))) := by
  let F (n : ℕ) (z : P × E) := -Real.log (ν z.1 (closedBall z.2 (R*q^n))).toReal / n
  have mf (n : ℕ) : Measurable (F n) := (measurable_ball_kernel ν _).ennreal_toReal.log.neg.div_const _
  have mg := measurableSet_tendsto (𝓝 L) mf (l := atTop)
  have both : ∀ᵐ z ∂m ⊗ₘ ν, Tendsto (fun n => F n z) atTop (𝓝 L) := by
    rw [←joint,ae_map_iff (ms.prodMk mz).aemeasurable mg]
    exact rate
  filter_upwards [Measure.ae_ae_of_ae_compProd both] with a condlaw
  filter_upwards [condlaw,ae_positive_balls (ν a)] with y lim good
  exact dimension_of_geometric_rate (ν a) y hR hq h1
    (fun n => (good _ (mul_pos hR (pow_pos hq n))).trans_le (measure_mono ball_subset_closedBall)) lim

end Takagi
