import Takagi.WeakProjectionTest
import Takagi.PieceConditioning

/-! Comparing the projected information of a cell with that of a
positive piece. The loss is uniform in the projection coefficient. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- If the full law contains the normalized piece with mass p, replacing
the piece by the full law costs at most (1-p)(1+log(1/r)) nats. -/
theorem clipped_information_piece_upper (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p r : ℝ} (hp : 0 < p) (p1 : p ≤ 1) (hr : 0 < r) (r1 : r ≤ 1)
    (dom : ENNReal.ofReal p • ν ≤ μ) :
    (∫ x, clippedBallInfo μ r x ∂μ) ≤
      (∫ x, clippedBallInfo ν r x ∂ν) + (1-p)*(1-Real.log r) := by
  let c := -Real.log r
  let f := clippedBallInfo μ r
  let g := clippedBallInfo ν r
  have im : Integrable f μ := clippedBallInfo_integrable μ hr r1
  have ig : Integrable g ν := clippedBallInfo_integrable ν hr r1
  have iv : Integrable f ν := (integrable_smul_measure (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).1 (im.mono_measure dom)
  have pick : ∀ᵐ x ∂ν, f x ≤ g x - Real.log p := by
    filter_upwards [ae_positive_balls ν] with x hx
    have mass := ENNReal.toReal_mono (measure_ne_top μ _) (dom (ball x r))
    simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le] at mass
    have pos : 0<ν.real (ball x r) := ENNReal.toReal_pos (hx r hr).ne' (measure_ne_top _ _)
    have logle := Real.log_le_log (mul_pos hp pos) mass
    rw [Real.log_mul hp.ne' pos.ne'] at logle
    have lp := Real.log_nonpos hp.le p1
    change min c (-Real.log (μ.real (ball x r))) ≤ min c (-Real.log (ν.real (ball x r))) - Real.log p
    have l := min_le_left c (-Real.log (μ.real (ball x r)))
    have h := min_le_right c (-Real.log (μ.real (ball x r)))
    by_cases q : c ≤ -Real.log (ν.real (ball x r))
    · rw [min_eq_left q]; linarith
    · rw [min_eq_right (le_of_not_ge q)]; change _ ≤ Real.log (μ.real (ball x r)) at logle; linarith
  have part := integral_mono_ae iv (ig.sub (integrable_const (Real.log p))) pick
  change (∫ x, f x ∂ν) ≤ ∫ x, g x - Real.log p ∂ν at part
  rw [integral_sub ig (integrable_const _)] at part
  have remain := integral_mono_measure dom (f := fun x => c - f x)
    (Eventually.of_forall fun x => sub_nonneg.2 (clippedBallInfo_bounds μ hr r1 x).2)
    ((integrable_const c).sub im)
  rw [integral_smul_measure,integral_sub (integrable_const c) iv,integral_sub (integrable_const c) im] at remain
  simp only [integral_const,measureReal_univ_eq_one,one_smul,ENNReal.toReal_ofReal hp.le,smul_eq_mul] at part remain
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at h
  have posG : 0 ≤ ∫ x, g x ∂ν := integral_nonneg (fun x => (clippedBallInfo_bounds ν hr r1 x).1)
  have less := mul_le_of_le_one_left posG p1
  change (∫ x, f x ∂μ) ≤ (∫ x, g x ∂ν) + (1-p)*(1+c)
  change p * (∫ x, g x ∂ν) ≤ ∫ x, g x ∂ν at less
  nlinarith [mul_le_mul_of_nonneg_left part hp.le]

/-- The same loss applies simultaneously to every direction of a planar
cell. Here the two laws are the actual conditional laws before and after
revealing a countable piece label at the sampled center. -/
theorem conditional_piece_projection_upper {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    {i : Ω → I} (mi : Measurable i) {v : Ω → ObservationCube 2} (mv : Measurable v) :
    ∀ᵐ x ∂μ, let K := condDistrib (fun y => (i y,v y)) s μ (s x)
             let p := K.real (Prod.fst ⁻¹' {i x})
             let full : PlanarLaw := ⟨condDistrib v s μ (s x),inferInstance⟩
             let piece : PlanarLaw := ⟨condDistrib v (fun y => (s y,i y)) μ (s x,i x),inferInstance⟩
             ∀ (a : ℝ) (n : ℕ), projectedInformation n a full * depthCost n ≤
               projectedInformation n a piece * depthCost n + (1-p)*(1+depthCost n) := by
  let obs x := (i x,v x)
  let κ := condDistrib obs s μ
  have mo : Measurable obs := mi.prodMk mv
  have split := conditional_law_refine_cell μ ms mo measurable_fst (T := Prod.snd) measurable_snd
  have joint := observableKernel_joint μ (μ.map s) κ s obs ms mo (compProd_map_condDistrib mo.aemeasurable).symm
    (fun z => z.2.2) measurable_snd.snd
  have marginal := ae_of_ae_map ms.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd ms mv _ joint)
  filter_upwards [split,marginal] with x hx marg
  let K := κ (s x)
  let D : Set (I × ObservationCube 2) := Prod.fst ⁻¹' {i x}
  have nz : K D ≠ 0 := hx.1
  have finite : K D ≠ ⊤ := measure_ne_top _ _
  have sub : K D • condDistrib v (fun y => (s y,i y)) μ (s x,i x) ≤ condDistrib v s μ (s x) := by
    change K D • condDistrib (Prod.snd ∘ obs) (fun y => (s y,(obs y).1)) μ (s x,(obs x).1) ≤ _
    rw [hx.2,smul_smul]
    change (K D * (K D)⁻¹) • (K.restrict D).map Prod.snd ≤ _
    rw [ENNReal.mul_inv_cancel nz finite,one_smul,←marg]
    exact Measure.map_mono Measure.restrict_le_self measurable_snd
  intro K' p full piece a n
  let r := ((2:ℝ)⁻¹)^(n+1)
  have pi : Measurable (scalarProjection a) := measurable_scalarProjection.comp (measurable_const.prodMk measurable_id)
  have mapped := Measure.map_mono sub pi
  rw [Measure.map_smul] at mapped
  have p1 : p ≤ 1 := (measureReal_mono (subset_univ D)).trans_eq (measureReal_univ_eq_one (μ := K))
  have pos : 0 < p := ENNReal.toReal_pos nz finite
  rw [projected_nats,projected_nats]
  apply clipped_information_piece_upper _ _ pos p1 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  change ENNReal.ofReal ((K D).toReal) • _ ≤ _
  rw [ENNReal.ofReal_toReal finite]
  exact mapped

/-- On a fixed affine-piece event, the projected information in the actual
unrestricted window cell is bounded by the information after revealing
that event, with a single error tending to zero in mean. The bound holds
simultaneously for all directions, random depths and prefix records. -/
theorem translated_window_label_projection {Ω S T I : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace T]
    [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {a u : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u)
    {labelOf : ((S × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) → I} (mlab : Measurable labelOf) (j : I)
    {ε : ℝ} (hε : 0 < ε) :
    let label x := labelOf ((s x,a x),u x)
    let E := label ⁻¹' {j}
    ∀ᶠ n in atTop, ∀ (w : Ω → T) (r : Ω → ℕ), Measurable w → Measurable r → (∀ x, n ≤ r x) →
      let data := dyadicWindowData s a u w r
      let v x := translatedCellPoint (a x) (u x) (r x)
      ∃ δ : Ω → ℝ, (∀ x, 0 ≤ δ x) ∧ Integrable δ μ ∧ (∫ x, δ x ∂μ) < ε ∧
        ∀ᵐ x ∂μ, x ∈ E →
          let full : PlanarLaw := ⟨condDistrib v data μ (data x),inferInstance⟩
          let piece : PlanarLaw := ⟨condDistrib v (fun y => (data y,label y)) μ (data x,label x),inferInstance⟩
          ∀ (θ : ℝ) (l : ℕ), projectedInformation l θ full * depthCost l ≤
            projectedInformation l θ piece * depthCost l + δ x*(1+depthCost l) := by
  classical
  intro label E
  let A := labelOf ⁻¹' {j}
  have mA : MeasurableSet A := mlab (measurableSet_singleton _)
  let f (x : Ω) := A.indicator (fun _ => (1:ℝ)) ((s x,a x),u x)
  have mE : MeasurableSet E := ((ms.prodMk ma).prodMk mu) mA
  have it : Integrable f μ := (integrable_const (1:ℝ)).mono'
    (((measurable_const.indicator mA).comp ((ms.prodMk ma).prodMk mu)).aestronglyMeasurable)
    (Eventually.of_forall fun x => by by_cases h : ((s x,a x),u x) ∈ A <;> simp [f,h])
  filter_upwards [translated_window_piece_recovery (T := T) μ ms ma mu mA hε] with n hn
  intro w r mw mr nr data v
  let B := MeasurableSpace.comap data inferInstance
  letI : MeasurableSpace Ω := m
  have md : Measurable data := (ms.prodMk ma).prodMk ((mr.prodMk (measurable_translatedCell_at_depth ma mu mr)).prodMk mw)
  have mv : Measurable v := by
    apply measurable_pi_lambda; intro j; apply Measurable.subtype_mk
    exact measurable_fract.comp (((measurable_of_countable (f := fun k : ℕ => (2:ℝ)^k)).comp mr).mul
      (((measurable_pi_apply j).comp mu).sub ((measurable_pi_apply j).comp ma)))
  have ml : Measurable label := mlab.comp ((ms.prodMk ma).prodMk mu)
  let obs x := (label x,v x)
  let D : Set (I × ObservationCube 2) := Prod.fst ⁻¹' {j}
  have mD : MeasurableSet D := measurable_fst (measurableSet_singleton j)
  let h := D.indicator (fun _ => (1:ℝ))
  have mh : Measurable h := measurable_const.indicator mD
  have eq : (fun x => h (obs x)) = f := by
    funext x; by_cases e : label x = j
    · have hD : obs x ∈ D := e
      have hA : ((s x,a x),u x) ∈ A := e
      simp only [h,f,Set.indicator_of_mem hD,Set.indicator_of_mem hA]
    · have hD : obs x ∉ D := e
      have hA : ((s x,a x),u x) ∉ A := e
      simp only [h,f,Set.indicator_of_not_mem hD,Set.indicator_of_not_mem hA]
  have ce := condExp_ae_eq_integral_condDistrib (μ := μ) md (ml.prodMk mv).aemeasurable mh.stronglyMeasurable (eq.symm ▸ it)
  rw [eq] at ce
  refine ⟨fun x => |f x - (μ[f|B]) x|,fun _ => abs_nonneg _,(it.sub integrable_condExp).abs,hn w r mw mr nr,?_⟩
  filter_upwards [conditional_piece_projection_upper μ md ml mv,ce] with x hx hce
  intro e full piece θ l
  have hA : ((s x,a x),u x) ∈ A := e
  have lab : label x = j := e
  let K := condDistrib obs data μ (data x)
  have vce : (μ[f|B]) x = K.real D := hce.trans (by
    change (∫ y, D.indicator (fun _ => (1:ℝ)) y ∂K) = _
    rw [integral_indicator mD,setIntegral_const,smul_eq_mul,mul_one])
  have p1 : K.real D ≤ 1 := (measureReal_mono (subset_univ D)).trans_eq (measureReal_univ_eq_one (μ := K))
  have eqδ : |f x - (μ[f|B]) x| = 1 - K.real D := by
    rw [vce, show f x = 1 from Set.indicator_of_mem hA _,abs_of_nonneg (sub_nonneg.2 p1)]
  rw [eqδ]
  have main := hx θ l
  change _ ≤ _ + (1 - K.real (Prod.fst ⁻¹' {label x})) * _ at main
  simpa only [full,piece,D,lab] using main

/-- Binary membership specialization of the countable-piece comparison. -/
theorem translated_window_piece_projection {Ω S T : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {a u : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u)
    {A : Set ((S × (Fin 2 → ℝ)) × (Fin 2 → ℝ))} (mA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    let E := (fun x => ((s x,a x),u x)) ⁻¹' A
    ∀ᶠ n in atTop, ∀ (w : Ω → T) (r : Ω → ℕ), Measurable w → Measurable r → (∀ x, n ≤ r x) →
      let data := dyadicWindowData s a u w r
      let v x := translatedCellPoint (a x) (u x) (r x)
      let label := E.indicator (fun _ => (1:ℕ))
      ∃ δ : Ω → ℝ, Integrable δ μ ∧ (∫ x, δ x ∂μ) < ε ∧
        ∀ᵐ x ∂μ, x ∈ E →
          let full : PlanarLaw := ⟨condDistrib v data μ (data x),inferInstance⟩
          let piece : PlanarLaw := ⟨condDistrib v (fun y => (data y,label y)) μ (data x,label x),inferInstance⟩
          ∀ (θ : ℝ) (l : ℕ), projectedInformation l θ full * depthCost l ≤
            projectedInformation l θ piece * depthCost l + δ x*(1+depthCost l) := by
  classical
  let code := A.indicator (fun _ => (1:ℕ))
  have mc : Measurable code := measurable_const.indicator mA
  have H := translated_window_label_projection (T := T) μ ms ma mu mc 1 hε
  intro E
  have eq : (fun x => code ((s x,a x),u x)) = E.indicator (fun _ => (1:ℕ)) := by
    funext x; by_cases e : x ∈ E
    · have hA : ((s x,a x),u x) ∈ A := e
      simp [code,e,hA]
    · have hA : ((s x,a x),u x) ∉ A := e
      simp [code,e,hA]
  dsimp only at H
  rw [eq] at H
  have event : (E.indicator (fun _ => (1:ℕ))) ⁻¹' {1} = E := by
    ext x; by_cases e : x ∈ E <;> simp [e]
  rw [event] at H
  filter_upwards [H] with n hn
  intro w r mw mr nr data v label
  obtain ⟨δ,_,it,small,good⟩ := hn w r mw mr nr
  exact ⟨δ,it,small,good⟩

end Takagi
