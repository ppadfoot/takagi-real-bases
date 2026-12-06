import Takagi.CompactLaws
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Compactness with a fixed mark in the conditional dyadic CP argument.
All rough mark tests use one subsequence. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped ENNReal Topology BoundedContinuousFunction

private theorem mark_weight_integrable {Z Y : Type*} [MeasurableSpace Z] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (P : Measure (Z × Y)) (m : Measure Z)
    (margin : P.map Prod.fst=m) {h : Z → ℝ} (hi : Integrable h m) (f : Y →ᵇ ℝ) :
    Integrable (fun z : Z × Y => h z.1*f z.2) P := by
  have pres : MeasurePreserving Prod.fst P m := ⟨measurable_fst,margin⟩
  have ih := (pres.integrable_comp hi.aestronglyMeasurable).2 hi
  apply (ih.norm.mul_const ‖f‖).mono
  · exact ih.aestronglyMeasurable.mul (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      simp only [norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

private theorem mark_weight_error {Z Y : Type*} [MeasurableSpace Z] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (P : Measure (Z × Y)) (m : Measure Z)
    (margin : P.map Prod.fst=m) {h g : Z → ℝ} (hi : Integrable h m) (gi : Integrable g m) (f : Y →ᵇ ℝ) :
    dist (∫ z, h z.1*f z.2 ∂P) (∫ z, g z.1*f z.2 ∂P) ≤ (∫ x, ‖h x-g x‖ ∂m)*‖f‖ := by
  have pres : MeasurePreserving Prod.fst P m := ⟨measurable_fst,margin⟩
  have err := (hi.sub gi).norm
  have intg := ((pres.integrable_comp err.aestronglyMeasurable).2 err).mul_const ‖f‖
  rw [dist_eq_norm,←integral_sub (mark_weight_integrable P m margin hi f) (mark_weight_integrable P m margin gi f)]
  have eq : (∫ z : Z × Y, ‖h z.1-g z.1‖*‖f‖ ∂P)=(∫ x, ‖h x-g x‖ ∂m)*‖f‖ := by
    have H := integral_map (μ := P) measurable_fst.aemeasurable (f := fun x => ‖h x-g x‖)
      (by rw [margin]; exact err.aestronglyMeasurable)
    rw [margin] at H
    rw [integral_mul_const,H]
  rw [←eq]
  apply norm_integral_le_of_norm_le intg
  exact Eventually.of_forall fun z => by
    rw [←sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

private theorem stable_integral {Z Y : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : ProbabilityMeasure Z) (P : ℕ → ProbabilityMeasure (Z × Y)) (Q : ProbabilityMeasure (Z × Y))
    (lim : Tendsto P atTop (𝓝 Q)) (mP : ∀ n, (P n : Measure (Z × Y)).map Prod.fst=m.val)
    (mQ : (Q : Measure (Z × Y)).map Prod.fst=m.val) (h : Z → ℝ) (hi : Integrable h m.val) (f : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, h z.1*f z.2 ∂(P n : Measure (Z × Y))) atTop
      (𝓝 (∫ z, h z.1*f z.2 ∂(Q : Measure (Z × Y)))) := by
  letI : IsProbabilityMeasure m.val := m.2
  apply Metric.tendsto_nhds.2
  intro ε ep
  let δ := ε/(4*(‖f‖+1))
  have dp : 0<δ := by dsimp [δ]; positivity
  obtain ⟨g,_,er,cg,ig⟩ := hi.exists_hasCompactSupport_integral_sub_le dp
  let F : (Z × Y) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => g z.1*f z.2,(cg.comp continuous_fst).mul (f.continuous.comp continuous_snd)⟩
  have lt := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lim F
  have cost : δ*‖f‖≤ε/4 := by
    have H := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1) : ‖f‖≤‖f‖+1) dp.le
    have eq : δ*(‖f‖+1)=ε/4 := by dsimp [δ]; field_simp [show (‖f‖+1)≠0 by positivity]; ring
    exact H.trans_eq eq
  have error := (mul_le_mul_of_nonneg_right er (norm_nonneg f)).trans cost
  filter_upwards [Metric.tendsto_nhds.1 lt (ε/4) (by positivity)] with n hn
  let I (p : ProbabilityMeasure (Z × Y)) (v : Z → ℝ) := ∫ z, v z.1*f z.2 ∂(p : Measure (Z × Y))
  change dist (I (P n) h) (I Q h)<ε
  have A := (mark_weight_error (P n) m.val (mP n) hi ig f).trans error
  have B := (mark_weight_error Q m.val mQ hi ig f).trans error
  change dist (I (P n) g) (I Q g)<ε/4 at hn
  have tri := dist_triangle4 (I (P n) h) (I (P n) g) (I Q g) (I Q h)
  change dist (I (P n) h) (I (P n) g)≤ε/4 at A
  change dist (I Q h) (I Q g)≤ε/4 at B
  rw [dist_comm (I Q h)] at B
  linarith only [tri,A,B,hn,ep]

/-- Joint probability laws on compact metric spaces with fixed first
marginal have a subsequence converging against every integrable mark
multiplier and every bounded continuous observable of the second factor.
The limit disintegrates over exactly the original mark law. -/
theorem compact_marked_kernel_subsequence {Z Y : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (m : ProbabilityMeasure Z) (P : ℕ → ProbabilityMeasure (Z × Y))
    (mP : ∀ n, (P n : Measure (Z × Y)).map Prod.fst=m.val) :
    ∃ (k : ℕ → ℕ) (Q : Kernel Z Y), StrictMono k ∧ IsMarkovKernel Q ∧
      ∀ (h : Z → ℝ), Integrable h m.val → ∀ f : Y →ᵇ ℝ,
        Tendsto (fun n => ∫ z, h z.1*f z.2 ∂(P (k n) : Measure (Z × Y))) atTop
          (𝓝 (∫ z, h z.1*f z.2 ∂(m.val ⊗ₘ Q))) := by
  obtain ⟨J,_,k,mono,lim⟩ := (compact_probability_laws (Z × Y)).tendsto_subseq (fun n => mem_univ (P n))
  have projected := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim (continuous_fst (X := Z) (Y := Y))
  have fixed (n : ℕ) : (P (k n)).map measurable_fst.aemeasurable=m := Subtype.ext (mP _)
  have mar : J.map measurable_fst.aemeasurable=m := tendsto_nhds_unique projected
    (tendsto_const_nhds.congr (fun n => (fixed n).symm))
  let M := (J : Measure (Z × Y))
  have eq : M.fst=m.val := congrArg Subtype.val mar
  let Q := M.condKernel
  have law : m.val ⊗ₘ Q=M := by rw [←eq]; exact M.disintegrate Q
  refine ⟨k,Q,mono,inferInstance,fun h hi f => ?_⟩
  rw [law]
  exact stable_integral m (fun n => P (k n)) J lim (fun n => mP _) eq h hi f

private theorem lift_mark_kernel {Z C Y : Type*} [MeasurableSpace Z] [MeasurableSpace C] [MeasurableSpace Y]
    (m : Measure Z) [IsProbabilityMeasure m] (Q : Kernel C Y) [IsMarkovKernel Q] {e : Z → C} (me : Measurable e) :
    MeasurePreserving (fun z : Z × Y => (e z.1,z.2)) (m ⊗ₘ Q.comap e me) (m.map e ⊗ₘ Q) := by
  let G (z : Z × Y) := (e z.1,z.2)
  have mg : Measurable G := (me.comp measurable_fst).prodMk measurable_snd
  refine ⟨mg,?_⟩
  ext E he
  rw [Measure.map_apply mg he,Measure.compProd_apply (mg he),Measure.compProd_apply he]
  exact (lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := Q) he) me).symm

/-- Stable subsequential disintegration for arbitrary standard Borel marks.
The common subsequence accepts any measurable integrable function of the
unchanged mark. In particular every measurable mark event can be tested
after taking the limit. -/
theorem marked_kernel_subsequence {Z Y : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (m : ProbabilityMeasure Z) (P : ℕ → ProbabilityMeasure (Z × Y))
    (mP : ∀ n, (P n : Measure (Z × Y)).map Prod.fst=m.val) :
    ∃ (k : ℕ → ℕ) (Q : Kernel Z Y), StrictMono k ∧ IsMarkovKernel Q ∧
      ∀ (h : Z → ℝ), Measurable h → Integrable h m.val → ∀ f : Y →ᵇ ℝ,
        Tendsto (fun n => ∫ z, h z.1*f z.2 ∂(P (k n) : Measure (Z × Y))) atTop
          (𝓝 (∫ z, h z.1*f z.2 ∂(m.val ⊗ₘ Q))) := by
  letI : MetricSpace EReal := metrizableSpaceMetric EReal
  let e : Z → EReal := fun z => ((embeddingReal Z z : ℝ) : EReal)
  have emb : MeasurableEmbedding e := EReal.measurableEmbedding_coe.comp (measurableEmbedding_embeddingReal Z)
  let G (z : Z × Y) := (e z.1,z.2)
  have mg : Measurable G := (emb.measurable.comp measurable_fst).prodMk measurable_snd
  let m' := m.map emb.measurable.aemeasurable
  let P' (n : ℕ) := (P n).map mg.aemeasurable
  have mar (n : ℕ) : (P' n : Measure (EReal × Y)).map Prod.fst=m'.val := by
    change ((P n : Measure (Z × Y)).map G).map Prod.fst=m.val.map e
    rw [Measure.map_map measurable_fst mg,←mP n,Measure.map_map emb.measurable measurable_fst]; rfl
  obtain ⟨k,Q,mono,mk,lim⟩ := compact_marked_kernel_subsequence m' P' mar
  letI : IsMarkovKernel Q := mk
  letI : IsProbabilityMeasure m.val := m.2
  refine ⟨k,Q.comap e emb.measurable,mono,inferInstance,?_⟩
  intro h mh ih f
  obtain ⟨g,gg,extendsH⟩ := emb.exists_measurable_extend mh (fun _ => ⟨0⟩)
  have gi : Integrable g m'.val := (integrable_map_measure gg.aestronglyMeasurable emb.measurable.aemeasurable).2 (extendsH ▸ ih)
  let F (z : EReal × Y) := g z.1*f z.2
  have mF : Measurable F := (gg.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
  have same (z : Z × Y) : F (G z)=h z.1*f z.2 := by change _ * _=_; rw [←extendsH]; rfl
  have out := lim g gi f
  change Tendsto (fun n => ∫ z, F z ∂(P' (k n) : Measure (EReal × Y))) atTop (𝓝 (∫ z, F z ∂(m'.val ⊗ₘ Q))) at out
  have each (n : ℕ) : (∫ z, F z ∂(P' n : Measure (EReal × Y)))=∫ z, h z.1*f z.2 ∂(P n : Measure (Z × Y)) := by
    change (∫ z, F z ∂(P n : Measure (Z × Y)).map G)=_
    rw [integral_map mg.aemeasurable mF.aestronglyMeasurable]; simp only [same]
  have target : (∫ z, F z ∂(m'.val ⊗ₘ Q)) = ∫ z, h z.1*f z.2 ∂(m.val ⊗ₘ Q.comap e emb.measurable) := by
    change (∫ z, F z ∂(m.val.map e ⊗ₘ Q))=_
    rw [←(lift_mark_kernel m.val Q emb.measurable).map_eq,integral_map mg.aemeasurable mF.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall same)
  simpa only [each,target] using out

end Takagi
