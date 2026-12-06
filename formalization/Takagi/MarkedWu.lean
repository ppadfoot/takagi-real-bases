import Takagi.PieceWindowLimit
import Takagi.MixedProjections

/-! Applying Wu to the same marked mixture as the piecewise upper
bound. The perturbation is independent conditional on the mark. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Integrating first over independent perturbations or first over the
ergodic components gives the same projected information. The decomposition
identity retains the original mark in both joint laws. -/
theorem marked_projection_average {E Z U : Type*} [MeasurableSpace E] [MeasurableSpace Z] [MeasurableSpace U]
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C]
    (m : Measure Z) [IsProbabilityMeasure m] (Q : Kernel Z PlanarPair) [IsMarkovKernel Q]
    (ρ : Measure U) [IsProbabilityMeasure ρ] {base : E → Z} (mb : Measurable base)
    {A : Z × U → ℝ} (ma : Measurable A)
    (same : (ν ⊗ₘ C).map (fun p => (base p.1,p.2)) = m ⊗ₘ Q) (n : ℕ) :
    let W := observableKernel (Kernel.const E ρ) (fun p => A (base p.1,p.2)) (ma.comp ((mb.comp measurable_fst).prodMk measurable_snd))
    (∫ e, componentProjectionTest C W n e ∂ν) =
      ∫ w, ∫ p, projectedInformation n (A (p.1,w)) p.2.1 ∂(m ⊗ₘ Q) ∂ρ := by
  intro W
  let P := ν ⊗ₘ C
  let lift (q : E × PlanarPair) := (base q.1,q.2)
  have ml : Measurable lift := (mb.comp measurable_fst).prodMk measurable_snd
  let f (z : ℝ × PlanarPair) := projectedInformation n z.1 z.2.1
  have mf : Measurable f := (measurable_projectedInformation n).comp (measurable_fst.prodMk measurable_snd.fst)
  have cap (q : ℝ × PlanarPair) : ‖f q‖ ≤ 1 := by
    have H := projectedInformation_bounds n q.1 q.2.1
    simpa only [f,Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  let H (q : U × (E × PlanarPair)) := f (A (base q.2.1,q.1),q.2.2)
  have mh : Measurable H := mf.comp ((ma.comp ((mb.comp measurable_snd.fst).prodMk measurable_fst)).prodMk measurable_snd.snd)
  have ih : Integrable H (ρ.prod P) := (integrable_const 1).mono' mh.aestronglyMeasurable (Eventually.of_forall fun _ => cap _)
  have eq (w : U) : (∫ q, H (w,q) ∂P) = ∫ p, f (A (p.1,w),p.2) ∂(m ⊗ₘ Q) := by
    rw [←same]
    exact (integral_map ml.aemeasurable (mf.comp ((ma.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)).aestronglyMeasurable).symm
  change _ = ∫ w, ∫ p, f (A (p.1,w),p.2) ∂(m ⊗ₘ Q) ∂ρ
  simp_rw [←eq]; rw [←integral_prod H ih,integral_prod_symm H ih]
  have ip := ih.integral_prod_right
  rw [Measure.integral_compProd ip]
  apply integral_congr_ae; apply Eventually.of_forall; intro e
  have step (α : ℝ) : (∫ η, projectedInformation n α η ∂(C e).fst) = ∫ p, f (α,p) ∂C e :=
    integral_map measurable_fst.aemeasurable (((measurable_projectedInformation n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  have mg : Measurable (fun α => ∫ p, f (α,p) ∂C e) := mf.stronglyMeasurable.integral_prod_right'.measurable
  unfold componentProjectionTest
  simp_rw [step]
  change (∫ α, (∫ p, f (α,p) ∂C e) ∂ρ.map (fun w => A (base e,w))) = _
  have mm : Measurable (fun w : U => A (base e,w)) := ma.comp (measurable_const.prodMk measurable_id)
  rw [integral_map mm.aemeasurable mg.aestronglyMeasurable]
  let g (q : U × PlanarPair) := f (A (base e,q.1),q.2)
  have mg' : Measurable g := mf.comp ((ma.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  have ig : Integrable g (ρ.prod (C e)) := (integrable_const 1).mono' mg'.aestronglyMeasurable (Eventually.of_forall fun _ => cap _)
  exact (integral_prod g ig).symm.trans (integral_prod_symm g ig)

abbrev ProjectionMark (S : Type*) := (S × (Fin 2 → ℝ)) × (Fin 2 → ℝ)

/-- The hypotheses on one external scalar observation in §3. They concern
only the original source before taking cell limits. The selected linear
form is recorded by the state and a countable measurable piece. -/
def ScalarPieceModel (I : Type*) {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace I]
    (μ : Measure Ω) (s : Ω → S) (a u : Ω → Fin 2 → ℝ) (dir : ProjectionMark S → ℝ) (t : ℝ) : Prop :=
  ∃ (label : ProjectionMark S → I) (θ : S × I → ℝ) (κ : Kernel (S × I) ℝ) (_ : IsMarkovKernel κ) (R : ℝ),
    Measurable label ∧ Measurable θ ∧
    (∀ᵐ z ∂μ.map (fun x => ((s x,a x),u x)), dir z = θ (z.1.1,label z)) ∧ 0 ≤ R ∧
    (∀ v, ∀ᵐ y ∂κ v, y ∈ Icc (-R) R) ∧
    let mark x := ((s x,a x),u x)
    let st x := (s x,label (mark x))
    let out x := planarForm (θ (st x)) (u x)
    μ.map (fun x => (st x,out x)) = μ.map st ⊗ₘ κ ∧
      ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => Real.log ((κ (st x)).real (ball (out x) r)) / Real.log r) (𝓝[>] 0) (𝓝 t)

/-- The planar conclusion t=1 from exact-dimensional scalar pieces, mean
one-bit entropy and vanishing lower deficit. Projection upper bounds on
limiting measures are proved internally. Wu is an explicit input, and
the supplied ergodic decomposition must reproduce the marked joint law. -/
theorem height_and_component_rates_of_scalar_pieces {Ω S W I U E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace W] [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    [MeasurableSpace U] [MeasurableSpace E] (wu : MengWuPlanarProjection)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {a u : Ω → Fin 2 → ℝ} {w : ℕ → Ω → W}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u) (mw : ∀ n, Measurable (w n))
    (ρ : Measure U) [IsProbabilityMeasure ρ] {A : ProjectionMark S × U → ℝ} (mA : Measurable A)
    {t : ℝ} (ht : 0 ≤ t) (t1 : t ≤ 1) (models : ∀ᵐ v ∂ρ, ScalarPieceModel I μ s a u (fun z => A (z,v)) t)
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C] {base : E → ProjectionMark S} (mb : Measurable base)
    (good : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) ∧ NoAtoms (ρ.map (fun v => A (base e,v))) ∧
      ∀ᵐ p ∂C e, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) :
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod μ
    let z (p : (ℕ → ℕ) × Ω) := ((s p.2,a p.2),u p.2)
    let Y n := sampledWindowPair μ len s a u (w n) n
    ∀ {k : ℕ → ℕ} {Q : Kernel (ProjectionMark S) PlanarPair} [IsMarkovKernel Q], StrictMono k → MarkedSampleLimit M z Y k Q →
      (ν ⊗ₘ C).map (fun p => (base p.1,p.2)) = M.map z ⊗ₘ Q →
      Tendsto (fun l => ∫ p, blockDeficit t l p ∂(M.map z ⊗ₘ Q).snd) atTop (𝓝 0) →
      Real.log 2 ≤ (∫ p, dyadicEntropy 1 p.1 ∂(M.map z ⊗ₘ Q).snd) → t = 1 ∧
        ∀ᵐ e ∂ν, t ≤ cpEntropyDimension (C e) ∧ ∀ᵐ a ∂ρ.map (fun v => A (base e,v)),
          ∀ᵐ η ∂(C e).fst, localProjectionRate (projectionKernel (a,η)) t := by
  intro len M z Y k Q _ mono lim same deficit mean
  have mz : Measurable z := ((ms.prodMk ma).prodMk mu).comp measurable_snd
  let m := M.map z
  letI : IsProbabilityMeasure m := isProbabilityMeasure_map mz.aemeasurable
  let P := m ⊗ₘ Q
  let lift (q : E × PlanarPair) := (base q.1,q.2)
  have ml : Measurable lift := (mb.comp measurable_fst).prodMk measurable_snd
  have marginal : (ν ⊗ₘ C).snd = (M.map z ⊗ₘ Q).snd := by
    rw [←same,Measure.snd,Measure.snd,Measure.map_map measurable_snd ml]; rfl
  let Wd := observableKernel (Kernel.const E ρ) (fun p => A (base p.1,p.2)) (mA.comp ((mb.comp measurable_fst).prodMk measurable_snd))
  letI : IsMarkovKernel Wd := observableKernel_markov ..
  have comp : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) ∧ NoAtoms (Wd e) ∧
      ∀ᵐ p ∂C e, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0 := good
  have upper : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, (∫ e, componentProjectionTest C Wd n e ∂ν)≤t+ε := by
    let L := Real.log 2
    have lp : 0 < L := Real.log_pos (by norm_num)
    have cost (n : ℕ) : depthCost n = ((n:ℝ)+1)*L := by simp [depthCost,L,Real.log_pow,Real.log_inv]
    have finite (n : ℕ) : (∫ e, componentProjectionTest C Wd n e ∂ν) * depthCost n ≤ t*depthCost (n+1)+5 := by
      let F (p : U × (ProjectionMark S × PlanarPair)) := projectedInformation n (A (p.2.1,p.1)) p.2.2.1
      have mf : Measurable F := (measurable_projectedInformation n).comp
        ((mA.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_snd.snd.fst)
      have cap (p : U × (ProjectionMark S × PlanarPair)) : ‖F p‖ ≤ 1 := by
        have h := projectedInformation_bounds n (A (p.2.1,p.1)) p.2.2.1
        simpa only [F,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
      have ih : Integrable (fun v => ∫ p, F (v,p) ∂P) ρ := by
        apply (integrable_const 1).mono' mf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        exact Eventually.of_forall fun v => (norm_integral_le_of_norm_le_const (μ := P) (C := 1) (Eventually.of_forall fun p => cap (v,p))).trans_eq (by simp)
      rw [marked_projection_average ν C m Q ρ mb mA same n,←integral_mul_const]
      refine (integral_mono_ae (ih.mul_const _) (integrable_const (t*depthCost (n+1)+5)) ?_).trans_eq (by simp)
      filter_upwards [models] with v model
      obtain ⟨label,θ,κ,mκ,R,mlab,mθ,dir,pos,supp,joint,rate⟩ := model
      letI := mκ
      have bound := marked_piece_projection_upper μ ms ma mu mw mlab mθ κ pos supp t1 joint rate mono lim n
      rw [←integral_mul_const]
      let mark x := ((s x,a x),u x)
      have mm : Measurable mark := (ms.prodMk ma).prodMk mu
      have eqm : m = μ.map mark := by
        change M.map (mark ∘ Prod.snd) = μ.map mark
        rw [←Measure.map_map mm measurable_snd]
        change M.snd.map mark = μ.map mark; simp [M]
      have first : P.map Prod.fst = μ.map mark := (Measure.fst_compProd m Q).trans eqm
      have edir := ae_of_ae_map (μ := P) measurable_fst.aemeasurable (first ▸ dir)
      refine (integral_congr_ae ?_).trans_le bound
      filter_upwards [edir] with p hp
      change projectedInformation n (A (p.1,v)) p.2.1 * _ = _
      rw [hp]
    intro ε ep
    have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((t*L+5)/(ε*L))
    filter_upwards [large] with n hn
    have slack := (div_le_iff₀ (mul_pos ep lp)).1 hn
    have B := finite n
    rw [cost,cost] at B; push_cast at B
    apply (mul_le_mul_right (show 0<((n:ℝ)+1)*L by positivity)).1
    nlinarith only [B,slack,mul_nonneg ep.le lp.le]
  exact ⟨height_one_of_same_law_projection_bound wu ν C Wd comp ht t1 (marginal ▸ deficit) (marginal ▸ mean) upper,
    ae_same_component_projected_rate wu ν C Wd comp ht t1 (marginal ▸ deficit) upper⟩

/-- Scalar conclusion of the joint component-and-projection theorem. -/
theorem height_one_of_scalar_pieces {Ω S W I U E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace W] [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    [MeasurableSpace U] [MeasurableSpace E] (wu : MengWuPlanarProjection)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {a u : Ω → Fin 2 → ℝ} {w : ℕ → Ω → W}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u) (mw : ∀ n, Measurable (w n))
    (ρ : Measure U) [IsProbabilityMeasure ρ] {A : ProjectionMark S × U → ℝ} (mA : Measurable A)
    {t : ℝ} (ht : 0 ≤ t) (t1 : t ≤ 1) (models : ∀ᵐ v ∂ρ, ScalarPieceModel I μ s a u (fun z => A (z,v)) t)
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C] {base : E → ProjectionMark S} (mb : Measurable base)
    (good : ∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e) ∧ NoAtoms (ρ.map (fun v => A (base e,v))) ∧
      ∀ᵐ p ∂C e, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) :
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod μ
    let z (p : (ℕ → ℕ) × Ω) := ((s p.2,a p.2),u p.2)
    let Y n := sampledWindowPair μ len s a u (w n) n
    ∀ {k : ℕ → ℕ} {Q : Kernel (ProjectionMark S) PlanarPair} [IsMarkovKernel Q], StrictMono k → MarkedSampleLimit M z Y k Q →
      (ν ⊗ₘ C).map (fun p => (base p.1,p.2)) = M.map z ⊗ₘ Q →
      Tendsto (fun l => ∫ p, blockDeficit t l p ∂(M.map z ⊗ₘ Q).snd) atTop (𝓝 0) →
      Real.log 2 ≤ (∫ p, dyadicEntropy 1 p.1 ∂(M.map z ⊗ₘ Q).snd) → t = 1 := by
  intro len M z Y k Q _ mono lim same deficit mean
  exact (height_and_component_rates_of_scalar_pieces wu μ ms ma mu mw ρ mA ht t1 models ν C mb good
    mono lim same deficit mean).1

end Takagi
