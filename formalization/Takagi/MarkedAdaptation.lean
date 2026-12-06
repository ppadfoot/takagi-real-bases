import Takagi.MarkedWeakLimit
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional sampling in the marked limit of the dyadic windows. The
conditioning field may change with the prefix and may include a random
choice of depth. Only its inclusion of the coarse mark field is needed. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

private theorem coarse_mark_centering {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (B : ℕ → MeasurableSpace Ω) (coarse : ∀ n, F n ≤ B n) (ambient : ∀ n, B n ≤ mΩ)
    (h : Ω → ℝ) (hi : Integrable h μ) (hm : StronglyMeasurable[⨆ n, F n] h)
    (d : ℕ → Ω → ℝ) (md : ∀ n, Measurable (d n)) (c : ℝ)
    (bound : ∀ n x, ‖d n x‖ ≤ c) (center : ∀ n, μ[d n | B n] =ᵐ[μ] 0) :
    Tendsto (fun n => ∫ x, h x * d n x ∂μ) atTop (𝓝 0) := by
  let u (n : ℕ) := μ[h | F n]
  have err (n : ℕ) : Integrable (u n - h) μ := integrable_condExp.sub hi
  have limit : Tendsto (fun n => ∫ x, ‖(u n - h) x‖ ∂μ) atTop (𝓝 0) := by
    have H := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp (hi.tendsto_eLpNorm_condExp hm)
    simp_rw [integral_norm_eq_lintegral_enorm (err _).aestronglyMeasurable]
    simpa only [Function.comp_def, ENNReal.toReal_zero, eLpNorm_one_eq_lintegral_enorm] using H
  have mult (n : ℕ) {g : Ω → ℝ} (ig : Integrable g μ) : Integrable (g * d n) μ := by
    simpa only [Pi.mul_apply,mul_comm (d n _) _] using ig.bdd_mul' (md n).aestronglyMeasurable (Eventually.of_forall (bound n))
  have vanish (n : ℕ) : (∫ x, (u n * d n) x ∂μ) = 0 := by
    have meas : StronglyMeasurable[B n] (u n) := stronglyMeasurable_condExp.mono (coarse n)
    have iden := condExp_mul_of_stronglyMeasurable_left meas (mult n integrable_condExp)
      ((integrable_const c).mono' (md n).aestronglyMeasurable (Eventually.of_forall (bound n)))
    rw [← integral_condExp (ambient n)]
    calc
      _ = ∫ _, (0 : ℝ) ∂μ := integral_congr_ae (by
        filter_upwards [iden,center n] with x hx hx'
        simpa [Pi.mul_apply,hx'] using hx)
      _ = 0 := by simp
  have control (n : ℕ) : ‖∫ x, h x * d n x ∂μ‖ ≤ (∫ x, ‖(u n - h) x‖ ∂μ) * c := by
    have eq : (∫ x, ((u n - h) * d n) x ∂μ) = -(∫ x, h x * d n x ∂μ) := by
      rw [sub_mul]
      simp only [Pi.sub_apply]
      rw [integral_sub (mult n (g := u n) integrable_condExp) (mult n hi),vanish,zero_sub]; rfl
    rw [← norm_neg,← eq,← integral_mul_const]
    apply norm_integral_le_of_norm_le ((err n).norm.mul_const c)
    exact Eventually.of_forall fun x => by
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_left (bound n x) (norm_nonneg _)
  apply tendsto_zero_iff_norm_tendsto_zero.2
  exact squeeze_zero (fun _ => norm_nonneg _) control (by simpa using limit.mul_const c)

private theorem fiber_zero_of_weights {Z Y : Type*} [MeasurableSpace Z] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (m : Measure Z) [IsProbabilityMeasure m]
    (Q : Kernel Z Y) [IsMarkovKernel Q] (f : Y →ᵇ ℝ)
    (zero : ∀ s : Set Z, MeasurableSet s →
      (∫ p : Z × Y, s.indicator (fun _ => (1:ℝ)) p.1 * f p.2 ∂(m ⊗ₘ Q)) = 0) :
    ∀ᵐ z ∂m, (∫ y, f y ∂Q z) = 0 := by
  classical
  have meas : Measurable (fun z => ∫ y, f y ∂Q z) :=
    f.continuous.stronglyMeasurable.integral_kernel.measurable
  have bounded (z : Z) : ‖∫ y, f y ∂Q z‖ ≤ ‖f‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := Q z) (Eventually.of_forall f.norm_coe_le_norm)
  have ig := (integrable_const (μ := m) ‖f‖).mono' meas.aestronglyMeasurable (Eventually.of_forall bounded)
  apply ig.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  have cond := zero s hs
  have test : Measurable (fun p : Z × Y => s.indicator (fun _ => (1:ℝ)) p.1) := (measurable_const.indicator hs).comp measurable_fst
  rw [Measure.integral_compProd] at cond
  · rw [←integral_indicator hs]
    rw [←cond]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      by_cases ze : z ∈ s <;> simp [ze]
  · refine (integrable_const ‖f‖).mono' ((test.mul (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun p => by
      by_cases hp : p.1 ∈ s
      · simpa [hp] using f.norm_coe_le_norm p.2
      · simp [hp]

/-- Integration against a probability is 1-Lipschitz in the uniform test norm. -/
theorem test_integral_lipschitz {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    LipschitzWith 1 (fun f : C(Y,ℝ) => ∫ y, f y ∂ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have bdd := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun y => f y - g y) (C := dist f g)
    (Eventually.of_forall fun y => (ContinuousMap.dist_apply_le_dist y : dist (f y) (g y) ≤ _))
  rw [dist_eq_norm,←integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa using bdd

/-- Stable convergence of marked samples, testing the unchanged mark with
any integrable measurable weight. -/
def MarkedSampleLimit {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure Ω) (z : Ω → Z) (sample : ℕ → Ω → Y) (k : ℕ → ℕ) (Q : Kernel Z Y) : Prop :=
  ∀ (h : Z → ℝ), Measurable h → Integrable h (μ.map z) → ∀ f : Y →ᵇ ℝ,
    Tendsto (fun n => ∫ x, h (z x) * f (sample (k n) x) ∂μ) atTop
      (𝓝 (∫ p : Z × Y, h p.1 * f p.2 ∂(μ.map z ⊗ₘ Q)))

/-- Conditional centering at every finite window passes to almost every
conditional limiting law. A single set of marks works for all continuous
centered observables. The extra conditioning fields may vary with the window. -/
theorem marked_centered_subsequence {Ω Z Y : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (B : ℕ → MeasurableSpace Ω) (coarse : ∀ n, F n ≤ B n) (ambient : ∀ n, B n ≤ mΩ)
    (z : Ω → Z) (mz : Measurable[⨆ n, F n] z) (sample : ℕ → Ω → Y) (ms : ∀ n, Measurable (sample n)) :
    ∃ (k : ℕ → ℕ) (Q : Kernel Z Y), StrictMono k ∧ IsMarkovKernel Q ∧
      MarkedSampleLimit μ z sample k Q ∧ ∀ᵐ a ∂μ.map z, ∀ f : C(Y,ℝ),
        (∀ n, μ[(fun x => f (sample n x)) | B n] =ᵐ[μ] 0) → (∫ y, f y ∂Q a) = 0 := by
  classical
  have zm := mz.mono (iSup_le (fun n => F.le n)) le_rfl
  let m : ProbabilityMeasure Z := ⟨μ.map z, isProbabilityMeasure_map zm.aemeasurable⟩
  let joint (n : ℕ) (x : Ω) := (z x,sample n x)
  have mj (n : ℕ) : Measurable (joint n) := zm.prodMk (ms n)
  let P (n : ℕ) : ProbabilityMeasure (Z × Y) :=
    ⟨μ.map (joint n), isProbabilityMeasure_map (mj n).aemeasurable⟩
  obtain ⟨k,Q,mono,mk,lim⟩ := marked_kernel_subsequence m P (fun n => by
    change (μ.map (joint n)).map Prod.fst=μ.map z
    rw [Measure.map_map measurable_fst (mj n)]; rfl)
  letI : IsMarkovKernel Q := mk
  letI : IsProbabilityMeasure (μ.map z) := m.2
  have stable : MarkedSampleLimit μ z sample k Q := by
    intro h mh ih f
    have H := lim h mh ih f
    have eq (n : ℕ) : (∫ p : Z × Y, h p.1 * f p.2 ∂(P n : Measure (Z × Y))) =
        ∫ x, h (z x) * f (sample n x) ∂μ :=
      integral_map (mj n).aemeasurable ((mh.comp measurable_fst).mul
        (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    simpa only [eq] using H
  refine ⟨k,Q,mono,mk,stable,?_⟩
  let S : Set C(Y,ℝ) := {f | ∀ n, μ[(fun x => f (sample n x)) | B n] =ᵐ[μ] 0}
  have each (f : C(Y,ℝ)) (hf : f ∈ S) : ∀ᵐ a ∂μ.map z, (∫ y, f y ∂Q a) = 0 := by
    let g := BoundedContinuousFunction.mkOfCompact f
    apply fiber_zero_of_weights (μ.map z) Q g
    intro s hs
    let w := s.indicator (fun _ => (1:ℝ))
    have wm : Measurable w := measurable_const.indicator hs
    have wi : Integrable w (μ.map z) := (integrable_const 1).indicator hs
    have H := stable w wm wi g
    have zero := coarse_mark_centering μ F B coarse ambient (fun x => w (z x))
      ((integrable_map_measure wm.aestronglyMeasurable zm.aemeasurable).1 wi)
      (wm.comp mz).stronglyMeasurable (fun n x => g (sample n x))
      (fun n => g.continuous.measurable.comp (ms n)) ‖g‖ (fun _ x => g.norm_coe_le_norm _) hf
    exact tendsto_nhds_unique H (zero.comp mono.tendsto_atTop)
  obtain ⟨D,sub,count,dense⟩ := (IsSeparable.of_separableSpace S).exists_countable_dense_subset
  filter_upwards [ae_ball_iff count |>.2 (fun f mem => each f (sub mem))] with a ha
  have cont := (test_integral_lipschitz (Q a)).continuous
  exact fun f hf => closure_minimal ha (isClosed_eq cont continuous_const) (dense hf)

section ConditionalLaws
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

-- Use the Borel σ-field of the weak topology for limits of probability laws.
local instance weakLawCompact : CompactSpace (ProbabilityMeasure X) :=
  isCompact_univ_iff.mp (compact_probability_laws X)
local instance weakLawMetric : MetricSpace (ProbabilityMeasure X) := metrizableSpaceMetric _
local instance weakLawMeasurable : MeasurableSpace (ProbabilityMeasure X) := borel _
local instance weakLawProb (p : ProbabilityMeasure X) : IsProbabilityMeasure p.val := p.2
local instance weakLawNonempty [Nonempty X] : Nonempty (ProbabilityMeasure X) :=
  ⟨⟨Measure.dirac (Classical.arbitrary X),inferInstance⟩⟩
local instance weakLawBorel : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩

private def kernelLaw {T : Type*} [MeasurableSpace T] (K : Kernel T X) [IsMarkovKernel K]
    (a : T) : ProbabilityMeasure X := ⟨K a, inferInstance⟩

/-- A Markov kernel is a measurable random probability in the weak Borel topology. -/
theorem kernelLaw_measurable {T : Type*} [MeasurableSpace T] (K : Kernel T X) [IsMarkovKernel K] :
    Measurable (kernelLaw K) := by
  obtain ⟨u,du⟩ := exists_dense_seq C(X,ℝ)
  let eval (p : ProbabilityMeasure X) (i : ℕ) := ∫ x, u i x ∂p.val
  have ce : Continuous eval := continuous_pi fun i =>
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (BoundedContinuousFunction.mkOfCompact (u i))
  have inj : Function.Injective eval := by
    intro p q eq
    have same := du.equalizer (test_integral_lipschitz p.val).continuous
      (test_integral_lipschitz q.val).continuous (funext fun i => congrFun eq i)
    exact Subtype.ext (ext_of_forall_integral_eq_of_IsFiniteMeasure
      fun f => congrFun same f.toContinuousMap)
  apply (ce.isClosedEmbedding inj).measurableEmbedding.measurable_comp_iff.1
  exact measurable_pi_lambda _ fun i => (u i).continuous.stronglyMeasurable.integral_kernel.measurable

private lemma continuous_resampled_integral (f : C(ProbabilityMeasure X × X,ℝ)) :
    Continuous (fun p : ProbabilityMeasure X => ∫ y, f (p,y) ∂p.val) := by
  apply continuous_iff_continuousAt.2
  intro p
  let g := f.curry
  have fixed := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact (g p))).continuousAt (x := p)
  apply tendsto_iff_dist_tendsto_zero.2
  have var := tendsto_iff_dist_tendsto_zero.1 (g.continuous.continuousAt (x := p))
  have sys := tendsto_iff_dist_tendsto_zero.1 fixed
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall (fun q : ProbabilityMeasure X => ?_)) (by simpa using var.add sys)
  calc
    _ ≤ dist (∫ y, (g q) y ∂q.val) (∫ y, (g p) y ∂q.val) +
        dist (∫ y, (g p) y ∂q.val) (∫ y, (g p) y ∂p.val) := dist_triangle _ _ _
    _ ≤ _ := add_le_add_right ((test_integral_lipschitz q.val).dist_le_mul (g q) (g p) |>.trans_eq (by simp)) _

/-- At each observation window return the actual conditional probability
of the point given the data and the realized point. -/
def conditionalWindowPair {Ω : Type*} [MeasurableSpace Ω] {T : Type*} [MeasurableSpace T]
    [Nonempty X] (μ : Measure Ω) [IsProbabilityMeasure μ] (data : Ω → T) (v : Ω → X) (x : Ω) :
    ProbabilityMeasure X × X := (kernelLaw (condDistrib v data μ) (data x),v x)

/-- A law of pairs is adapted if resampling the point from its displayed
measure preserves every continuous joint test of the measure and point. -/
def AdaptedPairLaw (P : Measure (ProbabilityMeasure X × X)) : Prop :=
  ∀ f : C(ProbabilityMeasure X × X,ℝ),
    (∫ p, f p ∂P) = ∫ p, (∫ y, f (p.1,y) ∂p.1.val) ∂P

/-- Stable conditional limits of the actual regular conditional laws of
the sampled points are adapted for almost every mark. The data space may
vary with the window, and only the coarse mark information has to be retained. -/
theorem conditional_window_adaptation {Ω Z : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (z : Ω → Z) (mz : Measurable[⨆ n, F n] z) {T : ℕ → Type*} [mT : ∀ n, MeasurableSpace (T n)]
    (data : (n : ℕ) → Ω → T n) (md : ∀ n, Measurable (data n))
    (coarse : ∀ n, F n ≤ (mT n).comap (data n))
    (v : ℕ → Ω → X) (mv : ∀ n, Measurable (v n)) :
    ∃ (k : ℕ → ℕ) (Q : Kernel Z (ProbabilityMeasure X × X)), StrictMono k ∧ IsMarkovKernel Q ∧
      MarkedSampleLimit μ z (fun n => conditionalWindowPair μ (data n) (v n)) k Q ∧
      ∀ᵐ a ∂μ.map z, AdaptedPairLaw (Q a) := by
  let law (n : ℕ) := kernelLaw (condDistrib (v n) (data n) μ)
  have ml (n : ℕ) : Measurable (law n) := kernelLaw_measurable _
  let Y (n : ℕ) := conditionalWindowPair μ (data n) (v n)
  have my (n : ℕ) : Measurable (Y n) := ((ml n).comp (md n)).prodMk (mv n)
  obtain ⟨k,Q,mono,mk,lim,center⟩ := marked_centered_subsequence μ F (fun n => (mT n).comap (data n))
    coarse (fun n => (md n).comap_le) z mz Y my
  letI : IsMarkovKernel Q := mk
  refine ⟨k,Q,mono,mk,lim,?_⟩
  filter_upwards [center] with a ha
  intro f
  let g : C(ProbabilityMeasure X × X,ℝ) :=
    ⟨fun p => ∫ y, f (p.1,y) ∂p.1.val,(continuous_resampled_integral f).comp continuous_fst⟩
  have centered (n : ℕ) : μ[(fun x => (f-g) (Y n x)) | (mT n).comap (data n)] =ᵐ[μ] 0 := by
    let B := (mT n).comap (data n)
    have int (t : C(ProbabilityMeasure X × X,ℝ)) : Integrable (fun x => t (Y n x)) μ :=
      (integrable_const ‖t‖).mono' (t.continuous.measurable.comp (my n)).aestronglyMeasurable
        (Eventually.of_forall fun x => t.norm_coe_le_norm _)
    have mdB : @Measurable Ω (T n) B (mT n) (data n) := Measurable.of_comap_le le_rfl
    have mg : StronglyMeasurable[B] (fun x => g (Y n x)) :=
      ((continuous_resampled_integral f).measurable.comp ((ml n).comp mdB)).stronglyMeasurable
    have joint : StronglyMeasurable (fun p : T n × X => f (law n p.1,p.2)) :=
      (f.continuous.measurable.comp (((ml n).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
    have iden := condExp_prod_ae_eq_integral_condDistrib (md n) (mv n).aemeasurable joint (int f)
    have sub := condExp_sub (int f) (int g) B
    rw [condExp_of_stronglyMeasurable (md n).comap_le mg (int g)] at sub
    filter_upwards [sub,iden] with x hx hx'
    simp only [Pi.sub_apply] at hx
    change _ = g (Y n x) at hx'
    exact hx.trans (sub_eq_zero.mpr hx')
  have zero := ha (f-g) centered
  change (∫ p, f p - g p ∂Q a) = 0 at zero
  rw [integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at zero
  exact sub_eq_zero.mp zero

end ConditionalLaws
end Takagi
