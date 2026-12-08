import Takagi.HPieceLimit

/-! # The projected entropy estimate on events, for affine pieces

For a countable piece label of the sampled center and a measurable event
given by the label, the projected information at the slope recorded by the
piece, integrated over the event under the marked CP limit of the original
unrestricted cells, is at most the mass of the event times the scalar rate
plus a constant. The scalar hypothesis concerns the projected source given
the state and the piece. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology InnerProductSpace BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb weakLawNonempty

variable {a : ℕ}

local instance hTestMeas' (Y : Type*) [MetricSpace Y] : MeasurableSpace C(Y,ℝ) := borel _
local instance hTestBorel' (Y : Type*) [MetricSpace Y] : BorelSpace C(Y,ℝ) := ⟨rfl⟩

private theorem h_set_integral_eq_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (ne : P E ≠ 0) (f : Ω → ℝ) :
    (∫ x in E, f x ∂P) = P.real E * ∫ x, f x ∂ProbabilityTheory.cond P E := by
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, Measure.real]
  rw [← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨ne, measure_ne_top P E⟩), one_mul]

private theorem h_uniform_deep_bound {H : ℕ → ℕ → Prop}
    (sel : ∀ r : ℕ → ℕ, (∀ n, n ≤ r n) → ∀ᶠ n in atTop, H n (r n)) :
    ∀ᶠ n in atTop, ∀ k, n ≤ k → H n k := by
  classical
  let r (n : ℕ) := if h : ∃ k, n ≤ k ∧ ¬H n k then h.choose else n
  have hr n : n ≤ r n := by
    dsimp [r]; split <;> rename_i h
    · exact h.choose_spec.1
    · exact le_rfl
  filter_upwards [sel r hr] with n hn k hk
  by_contra fail
  have h : ∃ k, n ≤ k ∧ ¬H n k := ⟨k, hk, fail⟩
  exact h.choose_spec.2 (by simpa only [r, dif_pos h] using hn)

/-- Upper bounds for finite cells on a mark event pass to the identical
marked limit, for a measurable direction selected by each mark. -/
theorem MarkedSampleLimit.h_variable_projected_upper_on {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Y : ℕ → Ω → HPair a} (my : ∀ n, Measurable (Y n)) {k : ℕ → ℕ} {Q : Kernel Z (HPair a)} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Y k Q) {θ : Z → HSpace a} (mθ : Measurable θ) {E : Set Z} (me : MeasurableSet E)
    (l : ℕ) {B : ℝ}
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ x in z ⁻¹' E, hProjectedInformation (l+1) (θ (z x)) (Y (k n) x).1 * depthCost (l+1) ∂μ) ≤ B + ε) :
    (∫ p in Prod.fst ⁻¹' E, hProjectedInformation l (θ p.1) p.2.1 * depthCost l ∂(μ.map z ⊗ₘ Q)) ≤ B := by
  let r := ((2:ℝ)⁻¹) ^ (l+2)
  have rp : 0 < r := by positivity
  have half : 2*r = ((2:ℝ)⁻¹) ^ (l+1) := by dsimp [r]; rw [pow_succ]; ring
  have small : 2*r ≤ 1 := half ▸ pow_le_one₀ (by norm_num) (by norm_num)
  let f : C(HSpace a × HPair a, ℝ) := ⟨_, (continuous_hSmoothProjectionScore rp).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))⟩
  let F (u : Z) : C(HPair a, ℝ) := E.indicator (fun _ => (1:ℝ)) u • f.curry (θ u)
  have mf : Measurable F := by
    have h1 : Measurable (fun u : Z => f.curry (θ u)) := f.curry.continuous.measurable.comp mθ
    have h2 : Measurable (fun u : Z => E.indicator (fun _ => (1:ℝ)) u) := measurable_const.indicator me
    exact h2.smul h1
  have bnd (u : Z) (p : HPair a) :
      hProjectedInformation l (θ u) p.1 * depthCost l ≤ f.curry (θ u) p ∧
        f.curry (θ u) p ≤ hProjectedInformation (l+1) (θ u) p.1 * depthCost (l+1) := by
    change _ ≤ hSmoothProjectionScore (θ u) r p.1 ∧ hSmoothProjectionScore (θ u) r p.1 ≤ _
    rw [h_projected_nats, h_projected_nats]
    simpa only [half] using hSmoothProjectionScore_sandwich p.1 (θ u) rp small
  have nn (j : ℕ) : 0 ≤ depthCost j :=
    neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have Fval (u : Z) (p : HPair a) : F u p = E.indicator (fun _ => f.curry (θ u) p) u := by
    by_cases h : u ∈ E <;> simp [F, h]
  have Fb (u : Z) (p : HPair a) : ‖F u p‖ ≤ depthCost (l+1) := by
    rw [Fval]
    by_cases h : u ∈ E
    · rw [indicator_of_mem h]
      have low := (mul_nonneg (hProjectedInformation_bounds l (θ u) p.1).1 (nn l)).trans (bnd u p).1
      rw [Real.norm_eq_abs, abs_of_nonneg low]
      exact (bnd u p).2.trans (mul_le_of_le_one_left (nn _) (hProjectedInformation_bounds _ _ _).2)
    · rw [indicator_of_not_mem h, norm_zero]; exact nn _
  letI : IsProbabilityMeasure (μ.map z) := isProbabilityMeasure_map mz.aemeasurable
  have intF : Integrable F (μ.map z) := (integrable_const (depthCost (l+1))).mono' mf.aestronglyMeasurable
    (Eventually.of_forall fun u => (ContinuousMap.norm_le _ (nn _)).2 fun p => Fb u p)
  have mF2 : Measurable (fun p : Z × HPair a => F p.1 p.2) := continuous_eval.measurable.comp
    ((mf.comp measurable_fst).prodMk measurable_snd)
  have conv := lim.variable_test μ mz my mf intF
  have ind (g : Z → HPair a → ℝ) (mg : Measurable (fun p : Z × HPair a => g p.1 p.2))
      (ig : Integrable (fun p : Z × HPair a => g p.1 p.2) (μ.map z ⊗ₘ Q)) :
      (∫ p in Prod.fst ⁻¹' E, g p.1 p.2 ∂(μ.map z ⊗ₘ Q)) =
        ∫ p, E.indicator (fun _ => (1:ℝ)) p.1 * g p.1 p.2 ∂(μ.map z ⊗ₘ Q) := by
    rw [← integral_indicator (measurable_fst me)]
    apply integral_congr_ae; apply Eventually.of_forall; intro p
    by_cases h : p.1 ∈ E
    · have h' : p ∈ Prod.fst ⁻¹' E := h
      simp [h, h']
    · have h' : p ∉ Prod.fst ⁻¹' E := h
      simp [h, h']
  have i1 : Integrable (fun p : Z × HPair a => hProjectedInformation l (θ p.1) p.2.1 * depthCost l)
      (μ.map z ⊗ₘ Q) := by
    apply Integrable.mul_const
    apply (integrable_const (1:ℝ)).mono'
      (measurable_hProjectedInformation_gen l (mθ.comp measurable_fst) measurable_snd.fst).aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      have h := hProjectedInformation_bounds l (θ p.1) p.2.1
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  have mi1 : Measurable (fun p : Z × HPair a => hProjectedInformation l (θ p.1) p.2.1 * depthCost l) :=
    (measurable_hProjectedInformation_gen l (mθ.comp measurable_fst) measurable_snd.fst).mul_const _
  rw [ind (fun u p => hProjectedInformation l (θ u) p.1 * depthCost l) mi1 i1]
  have lowF : ∀ p : Z × HPair a, E.indicator (fun _ => (1:ℝ)) p.1 *
      (hProjectedInformation l (θ p.1) p.2.1 * depthCost l) ≤ F p.1 p.2 := by
    intro p; rw [Fval]
    by_cases h : p.1 ∈ E
    · simp only [indicator_of_mem h, one_mul]; exact (bnd p.1 p.2).1
    · simp [indicator_of_not_mem h]
  have pz : MeasurePreserving z μ (μ.map z) := ⟨mz, rfl⟩
  have intF2 : Integrable (fun p : Z × HPair a => F p.1 p.2) (μ.map z ⊗ₘ Q) :=
    (integrable_const (depthCost (l+1))).mono' mF2.aestronglyMeasurable (Eventually.of_forall fun p => Fb p.1 p.2)
  have indI : Integrable (fun p : Z × HPair a => E.indicator (fun _ => (1:ℝ)) p.1 *
      (hProjectedInformation l (θ p.1) p.2.1 * depthCost l)) (μ.map z ⊗ₘ Q) := by
    apply i1.bdd_mul ((measurable_const.indicator me).comp measurable_fst).aestronglyMeasurable
    exact ⟨1, fun p => by by_cases h : p.1 ∈ E <;> simp [h]⟩
  apply (integral_mono indI intF2 lowF).trans
  apply le_of_forall_pos_le_add; intro ε ep
  apply le_of_tendsto conv
  filter_upwards [upper ε ep] with n hn
  have upF (x : Ω) : F (z x) (Y (k n) x) ≤ (z ⁻¹' E).indicator (fun x =>
      hProjectedInformation (l+1) (θ (z x)) (Y (k n) x).1 * depthCost (l+1)) x := by
    rw [Fval]
    by_cases h : z x ∈ E
    · have h' : x ∈ z ⁻¹' E := h
      rw [indicator_of_mem h, indicator_of_mem h']; exact (bnd _ _).2
    · have h' : x ∉ z ⁻¹' E := h
      rw [indicator_of_not_mem h, indicator_of_not_mem h']
  have mY := my (k n)
  have intY : Integrable (fun x => F (z x) (Y (k n) x)) μ :=
    (integrable_const (depthCost (l+1))).mono' (mF2.comp (mz.prodMk mY)).aestronglyMeasurable
      (Eventually.of_forall fun x => Fb _ _)
  have intI : Integrable ((z ⁻¹' E).indicator (fun x =>
      hProjectedInformation (l+1) (θ (z x)) (Y (k n) x).1 * depthCost (l+1))) μ := by
    apply Integrable.indicator _ (mz me)
    apply Integrable.mul_const
    apply (integrable_const (1:ℝ)).mono'
      (measurable_hProjectedInformation_gen (l+1) (mθ.comp mz) mY.fst).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      have h := hProjectedInformation_bounds (l+1) (θ (z x)) (Y (k n) x).1
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  calc (∫ x, F (z x) (Y (k n) x) ∂μ) ≤ ∫ x, (z ⁻¹' E).indicator (fun x =>
        hProjectedInformation (l+1) (θ (z x)) (Y (k n) x).1 * depthCost (l+1)) x ∂μ :=
        integral_mono intY intI upF
    _ = _ := integral_indicator (mz me)
    _ ≤ B + ε := hn

set_option maxHeartbeats 1600000 in
/-- **Projected entropy estimate on a labelled event for an affine-piece
model.** The slope is recorded by the piece. Exact dimension `t` is assumed
for the projected source given the state and the piece. -/
theorem h_marked_piece_event_upper {Ω S W I : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSpace W] [MeasurableSpace I] [MeasurableSingletonClass I]
    [StandardBorelSpace I] [Countable I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {o u : Ω → Fin (a+1) → ℝ} {w : ℕ → Ω → W}
    (ms : Measurable s) (mo : Measurable o) (mu : Measurable u) (mw : ∀ n, Measurable (w n))
    {labelOf : ((S × (Fin (a+1) → ℝ)) × (Fin (a+1) → ℝ)) → I} (ml : Measurable labelOf)
    {θ : S × I → HSpace a} (mθ : Measurable θ) (κ : Kernel (S × I) ℝ) [IsMarkovKernel κ]
    {R t : ℝ} (hR : 0 ≤ R) (supp : ∀ v, ∀ᵐ y ∂κ v, y ∈ Icc (-R) R) (t1 : t ≤ 1)
    {J : Set I} (mJ : MeasurableSet J) :
    let mark x := ((s x, o x), u x)
    let st x := (s x, labelOf (mark x))
    let out x := hForm (θ (st x)) (u x)
    μ.map (fun x => (st x, out x)) = μ.map st ⊗ₘ κ →
    (∀ᵐ x ∂μ, Tendsto (fun r : ℝ => Real.log ((κ (st x)).real (ball (out x) r)) / Real.log r)
      (𝓝[>] 0) (𝓝 t)) →
    let len (n : ℕ) := n*n - 1
    let M := (windowDepthLaw len).prod μ
    let z := mark ∘ Prod.snd
    let Y n := sampledWindowPair μ len s o u (w n) n
    ∀ {k : ℕ → ℕ} {Q : Kernel _ (HPair a)} [IsMarkovKernel Q], StrictMono k → MarkedSampleLimit M z Y k Q →
      ∀ l : ℕ, (∫ p in Prod.fst ⁻¹' (labelOf ⁻¹' J),
          hProjectedInformation l (θ (p.1.1.1, labelOf p.1)) p.2.1 * depthCost l ∂(M.map z ⊗ₘ Q)) ≤
        μ.real (mark ⁻¹' (labelOf ⁻¹' J)) * (t * depthCost (l+1) + (2*a+5 : ℕ)) := by
  classical
  intro mark st out joint rate len M z Y k Q _ mono lim l
  let V := Fin (a+1) → ℝ
  let Ic := Fin (a+1) → ℤ
  let E := mark ⁻¹' (labelOf ⁻¹' J)
  have mm : Measurable mark := (ms.prodMk mo).prodMk mu
  have mlab : Measurable (fun x => labelOf (mark x)) := ml.comp mm
  have mst : Measurable st := ms.prodMk mlab
  have mout : Measurable out := measurable_hForm_gen (mθ.comp mst) mu
  have mE : MeasurableSet E := mlab mJ
  have mz : Measurable z := mm.comp measurable_snd
  have mY n := (selected_cell_pair μ len ms mo mu (mw n) n).1
  have mB : MeasurableSet (labelOf ⁻¹' J) := ml mJ
  let L := depthCost (l+1)
  have cost (j : ℕ) : depthCost j = ((j+1:ℕ):ℝ) * Real.log 2 := by simp [depthCost, Real.log_pow, Real.log_inv]
  have lp : 0 < L := by dsimp [L]; rw [cost]; positivity
  have prob : μ.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq measureReal_univ_eq_one
  let θm (q : (S × V) × V) := θ (q.1.1, labelOf q)
  have mθm : Measurable θm := mθ.comp (measurable_fst.fst.prodMk ml)
  -- the zero case
  by_cases ne : μ E = 0
  · have zero : (M.map z ⊗ₘ Q) (Prod.fst ⁻¹' (labelOf ⁻¹' J)) = 0 := by
      rw [← Measure.map_apply measurable_fst mB]
      change ((M.map z) ⊗ₘ Q).fst _ = 0
      rw [Measure.fst_compProd, Measure.map_apply mz mB]
      have : z ⁻¹' (labelOf ⁻¹' J) = (univ : Set (ℕ → ℕ)) ×ˢ E := by ext p; simp [z, E]
      rw [this, Measure.prod_prod, ne, mul_zero]
    rw [Measure.restrict_eq_zero.mpr zero, integral_zero_measure, Measure.real, ne]
    simp
  let Qe := ProbabilityTheory.cond μ E
  letI : IsProbabilityMeasure Qe := cond_isProbabilityMeasure ne
  have stE : st ⁻¹' (univ ×ˢ J) = E := by ext x; simp [st, E]
  have jointQ : Qe.map (fun x => (st x, out x)) = Qe.map st ⊗ₘ κ := by
    have H := conditional_joint_on_recorded_event μ mst mout κ joint (MeasurableSet.univ.prod mJ)
    simpa only [stE] using H
  have ac : Qe ≪ μ := cond_absolutelyContinuous
  have rateQ := ac.ae_le rate
  -- window bound for the conditioned source
  have cap := h_recorded_direction_window_upper Qe (s := st) mst mo mu mw mθ κ jointQ hR supp t1 rateQ (l+1)
  -- the cells
  let D0 n (x : Ω) := ((s x, o x), w n x)
  let Dst n (x : Ω) := ((st x, o x), w n x)
  have mD0 n : Measurable (D0 n) := (ms.prodMk mo).prodMk (mw n)
  have mDst n : Measurable (Dst n) := (mst.prodMk mo).prodMk (mw n)
  let F n j x := hProjectedInformation (l+1) (θ (st x)) (cellWindowPair μ (D0 n) o u (n+j) x).1 * L
  let G n j x := hProjectedInformation (l+1) (θ (st x)) (cellWindowPair Qe (Dst n) o u (n+j) x).1 * L
  have mF n j : Measurable (F n j) :=
    (measurable_hProjectedInformation_gen (l+1) (mθ.comp mst) (measurable_cell_pair μ (mD0 n) mo mu _).fst).mul_const _
  have mG n j : Measurable (G n j) :=
    (measurable_hProjectedInformation_gen (l+1) (mθ.comp mst) (measurable_cell_pair Qe (mDst n) mo mu _).fst).mul_const _
  have capb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖x * L‖ ≤ L := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 lp.le)]; exact mul_le_of_le_one_left lp.le hx.2
  have iF n j : Integrable (F n j) μ := (integrable_const L).mono' (mF n j).aestronglyMeasurable
    (Eventually.of_forall fun x => capb _ (hProjectedInformation_bounds _ _ _))
  have iG n j : Integrable (G n j) Qe := (integrable_const L).mono' (mG n j).aestronglyMeasurable
    (Eventually.of_forall fun x => capb _ (hProjectedInformation_bounds _ _ _))
  -- removing the label at every depth of the window
  have forget : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : ℕ,
      (∫ x in E, F n j x ∂μ) ≤ μ.real E * (∫ x, G n j x ∂Qe) + ε := by
    intro ε ep
    have each := h_uniform_deep_bound (H := fun n r => ∀ j, n + j = r →
        (∫ x in E, F n j x ∂μ) ≤ μ.real E * (∫ x, G n j x ∂Qe) + ε) (by
      intro r deep
      let data n := dyadicWindowData s o u (w n) (fun _ => r n)
      let v n x := translatedCellPoint (o x) (u x) (r n)
      let full n x : HLaw a := (conditionalWindowPair μ (data n) (v n) x).1
      let part n x : HLaw a := (conditionalWindowPair μ (fun y => (data n y, labelOf (mark y))) (v n) x).1
      have H := h_forget_window_label (a := a) μ ms mo mu (w := w) (r := fun n _ => r n) mw
        (fun n => measurable_const) (fun n _ => deep n) ml (mθ.comp mst) (l+1)
      filter_upwards [H.eventually_lt_const ep] with n hn
      intro j hj
      have mc : Measurable (fun x => translatedCell (o x) (u x) (r n)) :=
        (translated_cell_measurable mo mu _).1
      have mv : Measurable (v n) := (translated_cell_measurable mo mu _).2
      have md : Measurable (data n) := (ms.prodMk mo).prodMk ((measurable_const.prodMk mc).prodMk (mw n))
      have mpair : Measurable (fun y => (data n y, labelOf (mark y))) := md.prodMk mlab
      -- first identity: unlabelled cells
      have first : ∀ᵐ x ∂μ, F n j x = hProjectedInformation (l+1) (θ (st x)) (full n x) * L := by
        let raw x := (D0 n x, translatedCell (o x) (u x) (r n))
        have mraw : Measurable raw := (mD0 n).prodMk mc
        let f (q : ((S × V) × W) × Ic) := (q.1.1, ((r n, q.2), q.1.2))
        let g (q : (S × V) × (ℕ × Ic) × W) := ((q.1, q.2.2), q.2.1.2)
        have Hs := same_data_law μ mraw md mv (f := f) (g := g)
          (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop) (fun _ => rfl) (fun _ => rfl)
        filter_upwards [Hs] with x hx
        have e : cellWindowPair μ (D0 n) o u (n+j) x = conditionalWindowPair μ raw (v n) x := by
          rw [hj]; rfl
        change hProjectedInformation (l+1) (θ (st x)) (cellWindowPair μ (D0 n) o u (n+j) x).1 * L = _
        rw [e]
        exact congrArg (fun q : HLaw a => hProjectedInformation (l+1) (θ (st x)) q * L)
          (Subtype.ext hx.symm)
      -- second identity: labelled cells are the conditioned cells on the event
      have second : ∀ᵐ x ∂Qe, hProjectedInformation (l+1) (θ (st x)) (part n x) * L = G n j x := by
        let B' : Set (((S × V) × (ℕ × Ic) × W) × I) := {q | q.2 ∈ J}
        have mb' : MeasurableSet B' := measurable_snd mJ
        have pre : (fun y => (data n y, labelOf (mark y))) ⁻¹' B' = E := rfl
        let K := condDistrib (v n) (fun y => (data n y, labelOf (mark y))) μ
        have Jt := conditional_joint_on_recorded_event μ mpair mv K
          (compProd_map_condDistrib mv.aemeasurable).symm mb'
        rw [pre] at Jt
        have H1 := ae_of_ae_map mpair.aemeasurable
          (condDistrib_ae_eq_of_measure_eq_compProd (μ := Qe) mpair mv K Jt)
        let d' x := (Dst n x, translatedCell (o x) (u x) (r n))
        have md' : Measurable d' := (mDst n).prodMk mc
        let f (q : ((S × V) × (ℕ × Ic) × W) × I) := ((((q.1.1.1, q.2), q.1.1.2), q.1.2.2), q.1.2.1.2)
        let g (q : (((S × I) × V) × W) × Ic) := (((q.1.1.1.1, q.1.1.2), ((r n, q.2), q.1.2)), q.1.1.1.2)
        have H2 := same_data_law Qe mpair md' mv (f := f) (g := g)
          (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop) (fun _ => rfl) (fun _ => rfl)
        filter_upwards [H1, H2] with x h h'
        have e : cellWindowPair Qe (Dst n) o u (n+j) x = conditionalWindowPair Qe d' (v n) x := by
          rw [hj]; rfl
        change _ = hProjectedInformation (l+1) (θ (st x)) (cellWindowPair Qe (Dst n) o u (n+j) x).1 * L
        rw [e]
        exact congrArg (fun q : HLaw a => hProjectedInformation (l+1) (θ (st x)) q * L)
          (Subtype.ext (h'.trans h.symm).symm)
      let δ x := max 0 ((hProjectedInformation (l+1) (θ (st x)) (full n x) -
        hProjectedInformation (l+1) (θ (st x)) (part n x)) * L)
      have mfull : Measurable (full n) := (kernelLaw_measurable _).comp md
      have mpart : Measurable (part n) := (kernelLaw_measurable _).comp mpair
      have iP : Integrable (fun x => hProjectedInformation (l+1) (θ (st x)) (part n x) * L) μ :=
        (integrable_const L).mono' ((measurable_hProjectedInformation_gen (l+1) (mθ.comp mst) mpart).mul_const _).aestronglyMeasurable
          (Eventually.of_forall fun x => capb _ (hProjectedInformation_bounds _ _ _))
      have iFull : Integrable (fun x => hProjectedInformation (l+1) (θ (st x)) (full n x) * L) μ :=
        (integrable_const L).mono' ((measurable_hProjectedInformation_gen (l+1) (mθ.comp mst) mfull).mul_const _).aestronglyMeasurable
          (Eventually.of_forall fun x => capb _ (hProjectedInformation_bounds _ _ _))
      have iδ : Integrable δ μ := (integrable_zero _ _ _).sup (by
        simpa only [sub_mul] using iFull.sub iP)
      have δsmall : (∫ x, δ x ∂μ) < ε := by
        have e : (fun x => δ x) = fun x => max 0 ((hProjectedInformation (l+1) (θ (st x)) (full n x) -
            hProjectedInformation (l+1) (θ (st x)) (part n x)) * depthCost (l+1)) := rfl
        rw [e]; exact hn
      calc (∫ x in E, F n j x ∂μ) = ∫ x in E, hProjectedInformation (l+1) (θ (st x)) (full n x) * L ∂μ :=
            integral_congr_ae (ae_restrict_of_ae first)
        _ ≤ (∫ x in E, hProjectedInformation (l+1) (θ (st x)) (part n x) * L ∂μ) + ∫ x in E, δ x ∂μ := by
            rw [← integral_add iP.integrableOn iδ.integrableOn]
            apply integral_mono iFull.integrableOn (iP.integrableOn.add iδ.integrableOn)
            intro x
            have := le_max_right 0 ((hProjectedInformation (l+1) (θ (st x)) (full n x) -
              hProjectedInformation (l+1) (θ (st x)) (part n x)) * L)
            simp only [Pi.add_apply, δ]
            linarith
        _ ≤ μ.real E * (∫ x, G n j x ∂Qe) + ε := by
            rw [h_set_integral_eq_cond μ ne, integral_congr_ae second]
            have := integral_mono_measure Measure.restrict_le_self (μ := μ.restrict E)
              (f := δ) (ae_of_all _ fun x => le_max_left ..) iδ
            linarith)
    filter_upwards [each] with n hn j
    exact hn (n+j) (Nat.le_add_right n j) j rfl
  -- the window averages
  apply lim.h_variable_projected_upper_on M mz mY mθm mB l
  intro ε ep
  have capE := cap (ε/(2*L)) (by positivity)
  filter_upwards [mono.tendsto_atTop.eventually (forget (ε/2) (half_pos ep)),
    mono.tendsto_atTop.eventually capE, mono.tendsto_atTop.eventually (eventually_gt_atTop (0:ℕ))]
    with i hI hQ pos
  let n := k i
  have size : len n + 1 = n*n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero pos.ne' pos.ne'))
  have np : 0 < (n:ℝ)^2 := by have : 0 < n := pos; positivity
  let g j := E.indicator (F n j)
  have mg j : Measurable (g j) := (mF n j).indicator mE
  have bound j x : ‖g j x‖ ≤ L := by
    by_cases h : x ∈ E
    · dsimp [g]; rw [indicator_of_mem h]; exact capb _ (hProjectedInformation_bounds _ _ _)
    · simp [g, indicator_of_not_mem h, lp.le]
  have avg := integral_uniform_window_depth μ len n g mg L bound
  have mpre : MeasurableSet (z ⁻¹' (labelOf ⁻¹' J)) := mz mB
  have eqL : (∫ p in z ⁻¹' (labelOf ⁻¹' J), hProjectedInformation (l+1) (θm (z p)) (Y n p).1 * L ∂M) =
      (∑ j ∈ Finset.range (n*n), ∫ x in E, F n j x ∂μ) / (n:ℝ)^2 := by
    rw [← integral_indicator mpre]
    calc
      _ = ∫ p, g (p.1 n) p.2 ∂M := by
        apply integral_congr_ae; filter_upwards [(selected_cell_pair μ len ms mo mu (mw n) n).2] with p hp
        by_cases h : p.2 ∈ E
        · have hz : p ∈ z ⁻¹' (labelOf ⁻¹' J) := h
          rw [indicator_of_mem hz]; dsimp only [g]; rw [indicator_of_mem h]
          exact congrArg (fun q : HPair a => hProjectedInformation (l+1) (θ (st p.2)) q.1 * L) hp
        · have hz : p ∉ z ⁻¹' (labelOf ⁻¹' J) := h
          simp only [indicator_of_not_mem hz, g, indicator_of_not_mem h]
      _ = _ := by
        rw [avg, size]; simp only [g, integral_indicator mE, Nat.cast_mul, pow_two, div_eq_inv_mul]
  change (∫ p in z ⁻¹' (labelOf ⁻¹' J), hProjectedInformation (l+1) (θm (z p)) (Y n p).1 * L ∂M) ≤ _
  rw [eqL]
  -- the conditioned window average
  have Qavg : (∑ j ∈ Finset.range (n*n), ∫ x, G n j x ∂Qe) / (n:ℝ)^2 ≤
      (t + (2*a+5 : ℕ) / (((l+1+1:ℕ):ℝ) * Real.log 2) + ε/(2*L)) * L := by
    have eq2 : (∫ p, hProjectedInformation (l+1) (θ (st p.2))
        (sampledWindowPair Qe len st o u (w n) n p).1 ∂(windowDepthLaw len).prod Qe) =
        (∑ j ∈ Finset.range (n*n), ∫ x, G n j x ∂Qe) / (n:ℝ)^2 / L := by
      let g2 (j : ℕ) (x : Ω) := hProjectedInformation (l+1) (θ (st x)) (cellWindowPair Qe (Dst n) o u (n+j) x).1
      have mg2 j : Measurable (g2 j) := measurable_hProjectedInformation_gen (l+1) (mθ.comp mst)
        (measurable_cell_pair Qe (mDst n) mo mu _).fst
      have b2 j x : ‖g2 j x‖ ≤ 1 := by
        have h := hProjectedInformation_bounds (l+1) (θ (st x)) (cellWindowPair Qe (Dst n) o u (n+j) x).1
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
      have avg2 := integral_uniform_window_depth Qe len n g2 mg2 1 b2
      calc _ = ∫ p, g2 (p.1 n) p.2 ∂(windowDepthLaw len).prod Qe := by
            apply integral_congr_ae
            filter_upwards [(selected_cell_pair Qe len mst mo mu (mw n) n).2] with p hp
            exact congrArg (fun q : HPair a => hProjectedInformation (l+1) (θ (st p.2)) q.1) hp
        _ = _ := by
            rw [avg2, size]
            have e3 (j : ℕ) : ∫ x, G n j x ∂Qe = (∫ x, g2 j x ∂Qe) * L := integral_mul_const _ _
            simp only [e3, ← Finset.sum_mul]
            field_simp [lp.ne']
            ring
    have h := hQ
    change (∫ p, hProjectedInformation (l+1) (θ (st p.2))
        (sampledWindowPair Qe len st o u (w n) n p).1 ∂(windowDepthLaw len).prod Qe) ≤ _ at h
    rw [eq2, div_le_iff₀ lp] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have Lval : L = ((l+1+1:ℕ):ℝ) * Real.log 2 := cost (l+1)
  have target : (t + (2*a+5 : ℕ) / (((l+1+1:ℕ):ℝ) * Real.log 2) + ε/(2*L)) * L =
      t * depthCost (l+1) + (2*a+5 : ℕ) + ε/2 := by
    rw [← Lval]; field_simp [lp.ne']; ring
  rw [target] at Qavg
  have sum := Finset.sum_le_sum (s := Finset.range (n*n)) (fun j _ => hI j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_mul] at sum
  have Qb := mul_le_mul_of_nonneg_left ((div_le_iff₀ np).1 Qavg) (measureReal_nonneg (μ := μ) (s := E))
  apply (div_le_iff₀ np).2
  have err := mul_le_mul_of_nonneg_right prob (show 0 ≤ (ε/2)*(n:ℝ)^2 by positivity)
  have Epos : 0 ≤ μ.real E := measureReal_nonneg
  change (∑ j ∈ Finset.range (n*n), ∫ x in E, F n j x ∂μ) ≤
    (μ.real E * (t * depthCost (l+1) + (2*a+5 : ℕ)) + ε) * (n:ℝ)^2
  nlinarith only [sum, Qb, err, Epos, np]

end Takagi
