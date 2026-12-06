import Takagi.CPWindowEntropy

/-! Exact information balance along one fixed-prefix window. All
probabilities are conditional distributions of the original sample. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Information of the original translated cell, given the prefix state. -/
def prefixCellInformation {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Ω → S) (a : Fin d → ℝ) (u : Ω → Fin d → ℝ)
    (k : ℕ) (x : Ω) : ℝ :=
  -Real.log ((condDistrib u s μ (s x)) ((fun v => translatedCell a v k) ⁻¹' {translatedCell a (u x) k})).toReal

private theorem grid_step_cells {d : ℕ} (a : Fin d → ℝ) (k : ℕ) (x : Fin d → ℝ) :
    (fun v => translatedCellPoint a v k) ⁻¹' (childIndex ⁻¹' {childIndex (translatedCellPoint a x k)}) ∩
      ((fun v => translatedCell a v k) ⁻¹' {translatedCell a x k}) =
      (fun v => translatedCell a v (k+1)) ⁻¹' {translatedCell a x (k+1)} := by
  ext y
  change (childIndex (translatedCellPoint a y k)=childIndex (translatedCellPoint a x k) ∧
    translatedCell a y k=translatedCell a x k) ↔ translatedCell a y (k+1)=translatedCell a x (k+1)
  have rel z i := (translated_cell_child_relations a z k).1 i
  constructor
  · rintro ⟨step,cell⟩; funext i; rw [rel,rel,cell,step]
  · intro fine
    have coarse : translatedCell a y k=translatedCell a x k := by
      funext i
      have parent (z : Fin d → ℝ) : translatedCell a z (k+1) i / 2=translatedCell a z k i := by
        simpa using translatedCell_parent (Nat.le_succ k) a z i
      rw [←parent,←parent,fine]
    refine ⟨funext (fun i => ?_),coarse⟩
    have eq := congrFun fine i
    rw [rel,rel,coarse] at eq
    exact add_left_cancel eq

/-- The sum of the realized one-step informations is exactly the
difference between the information of the two original grid cells.
The same prefix is retained at all depths and the translation is fixed. -/
theorem prefix_window_information_telescope {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    (a : Fin d → ℝ) {u : Ω → Fin d → ℝ} (mu : Measurable u) :
    let P := cellWindowPair μ s (fun _ => a) u
    let I := prefixCellInformation μ s a u
    ∀ᵐ x ∂μ, ∀ K m : ℕ, (∑ j ∈ Finset.range m, cellInformation (dyadicWord 1) (P (K+j) x)) =
      I (K+m) x - I K x := by
  intro P I
  have law := ae_all_iff.2 (fun n => normalized_prefix_cell_law μ ms mu a n)
  filter_upwards [law] with x hx
  let η := condDistrib u s μ (s x)
  let cell (n : ℕ) := (fun z => translatedCell a z n) ⁻¹' {translatedCell a (u x) n}
  have eq (n : ℕ) : cellInformation (dyadicWord 1) (P n x) = I (n+1) x-I n x := by
    let v := translatedCellPoint a (u x) n
    let D := childIndex ⁻¹' {childIndex v}
    have md : MeasurableSet D := (measurable_pi_lambda _ fun i => Int.measurable_floor.comp
      (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)))) (measurableSet_singleton (childIndex v))
    have mpoint : Measurable (fun z => translatedCellPoint a z n) :=
      (translated_cell_measurable (a := fun _ : Fin d → ℝ => a) (u := id) measurable_const measurable_id n).2
    have digit : dyadicWord 1 ⁻¹' {dyadicWord 1 v}=D := by
      have same : cubeAddress (d := d) 1 = childIndex := by funext y i; simp [cubeAddress,childIndex]
      simpa only [zero_add,same,D] using dyadicWord_cell_eq_grid 0 v
    have mass : (P n x).1.val D=(η (cell n))⁻¹*η (cell (n+1)) := by
      change condDistrib (fun z => translatedCellPoint a (u z) n)
        (fun z => (s z,translatedCell a (u z) n)) μ (s x,translatedCell a (u x) n) D=_
      have e := (hx n).2
      change condDistrib (fun z => translatedCellPoint a (u z) n)
        (fun z => (s z,translatedCell a (u z) n)) μ (s x,translatedCell a (u x) n) =
          (η (cell n))⁻¹ • (η.restrict (cell n)).map (fun v => translatedCellPoint a v n) at e
      rw [e,Measure.smul_apply,smul_eq_mul,Measure.map_apply mpoint md,Measure.restrict_apply (mpoint md)]
      rw [show (fun z => translatedCellPoint a z n) ⁻¹' D ∩ cell n=cell (n+1) from grid_step_cells a n (u x)]
    have pos (j : ℕ) : (η (cell j)).toReal≠0 := (ENNReal.toReal_pos (hx j).1 (measure_ne_top _ _)).ne'
    change -Real.log ((P n x).1.val (dyadicWord 1 ⁻¹' {dyadicWord 1 v})).toReal =
      -Real.log (η (cell (n+1))).toReal - (-Real.log (η (cell n)).toReal)
    rw [digit,mass,ENNReal.toReal_mul,ENNReal.toReal_inv,Real.log_mul (inv_ne_zero (pos n)) (pos (n+1)),Real.log_inv]
    ring
  intro K m
  simp_rw [eq]
  simpa only [Nat.add_assoc,Nat.add_zero] using Finset.sum_range_sub (fun n => I (K+n) x) m

private theorem initial_pair_expected {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {data : Ω → S} (md : Measurable data)
    {v : Ω → ObservationCube d} (mv : Measurable v) :
    let Y := conditionalWindowPair μ data v
    Integrable (fun x => cellInformation (dyadicWord 1) (Y x)) μ ∧
    (∫ x, cellInformation (dyadicWord 1) (Y x) ∂μ) = ∫ x, dyadicEntropy 1 (Y x).1 ∂μ := by
  intro Y
  let law (s : S) : ProbabilityMeasure (ObservationCube d) := ⟨condDistrib v data μ s,inferInstance⟩
  have ml : Measurable law := kernelLaw_measurable _
  have my : Measurable Y := (ml.comp md).prodMk mv
  let P := μ.map Y
  letI : IsProbabilityMeasure P := isProbabilityMeasure_map my.aemeasurable
  have ad : AdaptedPairLaw P := by
    intro f
    let g (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d) := ∫ y, f (p.1,y) ∂p.1.val
    have mg' : Measurable (fun q : ProbabilityMeasure (ObservationCube d) => ∫ y, f (q,y) ∂resampleLaw q) :=
      f.continuous.stronglyMeasurable.integral_kernel_prod_right'.measurable
    have mg : Measurable g := mg'.comp measurable_fst
    change (∫ p, f p ∂μ.map Y) = ∫ p, g p ∂μ.map Y
    rw [integral_map my.aemeasurable f.continuous.aestronglyMeasurable,integral_map my.aemeasurable mg.aestronglyMeasurable]
    have joint : StronglyMeasurable (fun p : S × ObservationCube d => f (law p.1,p.2)) :=
      (f.continuous.measurable.comp ((ml.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
    have it : Integrable (fun x => f (Y x)) μ := (integrable_const ‖f‖).mono' (f.continuous.measurable.comp my).aestronglyMeasurable
      (Eventually.of_forall fun x => f.norm_coe_le_norm _)
    have ce := condExp_prod_ae_eq_integral_condDistrib md mv.aemeasurable joint it
    exact (integral_condExp md.comap_le).symm.trans (integral_congr_ae ce)
  obtain ⟨me,inte,eq⟩ := adapted_one_step_information ad
  have h : Measurable (fun p : ProbabilityMeasure (ObservationCube d) × ObservationCube d => dyadicEntropy 1 p.1) :=
    (measurable_dyadic_one_entropy d).comp measurable_fst
  refine ⟨(integrable_map_measure me.aestronglyMeasurable my.aemeasurable).1 inte,?_⟩
  rw [←integral_map my.aemeasurable me.aestronglyMeasurable]
  change (∫ p, cellInformation (dyadicWord 1) p ∂P) = _
  rw [eq,Measure.fst,integral_map measurable_fst.aemeasurable (measurable_dyadic_one_entropy d).aestronglyMeasurable]
  change (∫ p, dyadicEntropy 1 p.1 ∂μ.map Y) = _
  exact integral_map my.aemeasurable h.aestronglyMeasurable

/-- Mean one-step entropies sum to the expected difference of endpoint
information. The difference is integrable even for unbounded input. -/
theorem prefix_window_entropy_telescope {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    (a : Fin d → ℝ) {u : Ω → Fin d → ℝ} (mu : Measurable u) (K m : ℕ) :
    let P := cellWindowPair μ s (fun _ => a) u
    let I := prefixCellInformation μ s a u
    Integrable (fun x => I (K+m) x - I K x) μ ∧
    (∑ j ∈ Finset.range m, ∫ x, dyadicEntropy 1 (P (K+j) x).1 ∂μ) =
      ∫ x, I (K+m) x - I K x ∂μ := by
  intro P I
  have one k := initial_pair_expected μ
    (ms.prodMk (translated_cell_measurable (a := fun _ => a) measurable_const mu k).1)
    (translated_cell_measurable (a := fun _ => a) measurable_const mu k).2
  have both k : Integrable (fun x => cellInformation (dyadicWord 1) (P k x)) μ ∧
      (∫ x, cellInformation (dyadicWord 1) (P k x) ∂μ) = ∫ x, dyadicEntropy 1 (P k x).1 ∂μ := one k
  have eq := (prefix_window_information_telescope μ ms a mu).mono fun _ e => e K m
  have it := integrable_finset_sum (Finset.range m) (fun j _ => (both (K+j)).1)
  refine ⟨it.congr eq,?_⟩
  rw [←integral_congr_ae eq,integral_finset_sum _ (fun j _ => (both (K+j)).1)]
  exact Finset.sum_congr rfl fun j _ => (both (K+j)).2.symm

/-- The expected entropy of an actual uniformly sampled depth is the
normalized expected endpoint information difference. The shift may be
random and correlated with the input since it is recorded in the data. -/
theorem sampled_window_endpoint_entropy {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
    {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (length : ℕ → ℕ)
    {s : Ω → S} (ms : Measurable s) {a u : Ω → Fin d → ℝ} (ma : Measurable a) (mu : Measurable u)
    {w : Ω → W} (mw : Measurable w) (n : ℕ) :
    let data x := ((s x,a x),w x)
    let I := prefixCellInformation μ data 0 (fun x => u x-a x)
    let Y := sampledWindowPair μ length s a u w n
    (∫ p, dyadicEntropy 1 (Y p).1 ∂(windowDepthLaw length).prod μ) =
      ((length n+1:ℕ):ℝ)⁻¹ * ∫ x, I (n+(length n+1)) x-I n x ∂μ := by
  intro data I Y
  have move (k : ℕ) : cellWindowPair μ data a u k =
      cellWindowPair μ data (fun _ => 0) (fun x => u x-a x) k := by
    have cell (x : Ω) : translatedCell (a x) (u x) k=translatedCell 0 (u x-a x) k := by
      funext i; simp [translatedCell]
    have point (x : Ω) : translatedCellPoint (a x) (u x) k=translatedCellPoint 0 (u x-a x) k := by
      funext i; apply Subtype.ext; simp [translatedCellPoint]
    unfold cellWindowPair; simp_rw [cell,point]
  have eq := sampled_window_mean_entropy μ length ms ma mu mw n
  have tel := (prefix_window_entropy_telescope μ ((ms.prodMk ma).prodMk mw) 0 (mu.sub ma) n (length n+1)).2
  change (∫ p, dyadicEntropy 1 (Y p).1 ∂(windowDepthLaw length).prod μ) = _
  rw [eq]; congr 1
  change (∑ j ∈ Finset.range (length n+1), ∫ x, dyadicEntropy 1 (cellWindowPair μ data a u (n+j) x).1 ∂μ) = _
  simp_rw [move]; exact tel

/-- In the random-grid conditional CP theorem, the mean one-step entropy
of the limiting kernel is the limit of finite-window endpoint differences.
The prefix may change from one window to the next. -/
theorem conditional_cp_endpoint_entropy {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Ω → S} (ms : Measurable s) {u : Ω → Fin d → ℝ} (mu : Measurable u)
    (length : ℕ → ℕ) (grow : Tendsto length atTop atTop)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    {w : (n : ℕ) → Ω × (Fin d → PhaseCircle) → W n} (mw : ∀ n, Measurable (w n)) :
    let μ₀ := μ.prod (gridShiftLaw d)
    let M := (windowDepthLaw length).prod μ₀
    let A (p : Ω × (Fin d → PhaseCircle)) := fun i => unitRep (p.2 i)
    let Z (p : (ℕ → ℕ) × (Ω × (Fin d → PhaseCircle))) := ((s p.2.1,A p.2),u p.2.1)
    let Y n := sampledWindowPair μ₀ length (s ∘ Prod.fst) A (u ∘ Prod.fst) (w n) n
    let I n := prefixCellInformation μ₀ (fun p => ((s p.1,A p),w n p)) 0 (fun p => u p.1-A p)
    let E n := ((length n+1:ℕ):ℝ)⁻¹ * ∫ x, I n (n+(length n+1)) x-I n n x ∂μ₀
    ∃ (k : ℕ → ℕ) (Q : Kernel _ (ProbabilityMeasure (ObservationCube d) × ObservationCube d)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
      (∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces d ∧ p.1.val (rationalCubeFaces d)=0) ∧
      Tendsto (E ∘ k) atTop (𝓝 (∫ p, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q))) := by
  intro μ₀ M A Z Y I E
  obtain ⟨k,Q,mk,mQ,lim,prop,tests⟩ := conditional_dyadic_cp_entropy μ ms mu length grow mw
  refine ⟨k,Q,mk,mQ,lim,prop,?_⟩
  have ma : Measurable A := measurable_pi_lambda _ fun i =>
    unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have hh : Tendsto (fun n => ∫ x, dyadicEntropy 1 (Y (k n) x).1 ∂M) atTop
      (𝓝 (∫ p, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q))) := by
    simpa only [preimage_univ,Measure.restrict_univ] using tests univ MeasurableSet.univ
  exact hh.congr fun n => sampled_window_endpoint_entropy μ₀ length (ms.comp measurable_fst) ma (mu.comp measurable_fst) (mw (k n)) (k n)

end Takagi
