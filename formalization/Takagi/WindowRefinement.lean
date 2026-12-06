import Takagi.MarkedDyadicWindows
import Takagi.LabelConditioning
import Mathlib.MeasureTheory.Function.Floor

/-! Exact finite-window refinement. Recording the finer cell and
renormalizing the observed point transforms the regular conditional law
by restriction, normalization and pushforward. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

/-- Push forward a kernel restricted to the specified cell of a countable partition. -/
def cellImageKernel {S X I U : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSpace U] [Countable I] [MeasurableSingletonClass I]
    (κ : Kernel S X) (label : X → I) (ml : Measurable label) (T : X → U) (mT : Measurable T) :
    Kernel (S × I) U where
  toFun p := ((κ p.1).restrict (label ⁻¹' {p.2})).map T
  measurable' := by
    apply measurable_from_prod_countable; intro i
    exact (Measure.measurable_map T mT).comp (κ.restrict (ml (measurableSet_singleton i))).measurable

instance {S X I U : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSpace U] [Countable I] [MeasurableSingletonClass I]
    (κ : Kernel S X) [IsMarkovKernel κ] (label : X → I) (ml : Measurable label)
    (T : X → U) (mT : Measurable T) : IsFiniteKernel (cellImageKernel κ label ml T mT) := by
  refine ⟨1,by simp,fun p => ?_⟩
  change ((κ p.1).restrict _).map T univ ≤ 1
  rw [Measure.map_apply mT MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  exact prob_le_one

/-- Bayes' formula at a refinement of a countable cell partition. All
measures are the regular conditional laws of the original sample, including
when the coarse data have an atomless law. -/
theorem conditional_law_refine_cell {Ω S X I U : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    {v : Ω → X} (mv : Measurable v) {label : X → I} (ml : Measurable label)
    {T : X → U} (mT : Measurable T) :
    ∀ᵐ x ∂μ, let η := condDistrib v s μ (s x)
             let D := label ⁻¹' {label (v x)}
             η D ≠ 0 ∧ condDistrib (T ∘ v) (fun y => (s y,label (v y))) μ (s x,label (v x)) =
               (η D)⁻¹ • (η.restrict D).map T := by
  let m := μ.map s
  let κ := condDistrib v s μ
  let K := cellImageKernel κ label ml T mT
  let data x := (s x,label (v x))
  have md : Measurable data := ms.prodMk (ml.comp mv)
  let ref := Measure.sum (fun i : I => m.map (fun x => (x,i)))
  have eq : μ.map (fun x => (data x,T (v x))) = ref ⊗ₘ K := by
    have H := countable_label_joint μ m s ms (label ∘ v) (ml.comp mv) (T ∘ v) (mT.comp mv) K 1
    simp only [one_smul,one_mul] at H
    apply H
    intro i E mE
    let A : Set (S × X) := {p | label p.2=i} ∩ (fun p => (p.1,T p.2)) ⁻¹' E
    have mA : MeasurableSet A := ((ml.comp measurable_snd) (measurableSet_singleton i)).inter
      ((measurable_fst.prodMk (mT.comp measurable_snd)) mE)
    change μ ((fun x => (s x,v x)) ⁻¹' A) = _
    rw [←Measure.map_apply (ms.prodMk mv) mA,←compProd_map_condDistrib mv.aemeasurable,Measure.compProd_apply mA]
    apply lintegral_congr; intro p
    change κ p (Prod.mk p ⁻¹' A) = ((κ p).restrict (label ⁻¹' {i})).map T (Prod.mk p ⁻¹' E)
    rw [Measure.map_apply mT (measurable_prodMk_left mE),Measure.restrict_apply (mT (measurable_prodMk_left mE)),inter_comm]
    rfl
  have marginal : (ref ⊗ₘ K).fst = μ.map data := by
    rw [←eq]; exact Measure.fst_map_prodMk₀ (mT.comp mv).aemeasurable
  have law := normalize_compProd ref K
  rw [marginal,←eq] at law
  have same := ae_of_ae_map md.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd md (mT.comp mv) _ law)
  filter_upwards [same] with x hx
  let η := κ (s x)
  let D := label ⁻¹' {label (v x)}
  have mass : K (data x) univ = η D := by
    change (η.restrict D).map T univ = η D
    rw [Measure.map_apply mT MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  change ((K (data x) univ)⁻¹ • K (data x)) = _ at hx
  rw [mass] at hx
  refine ⟨?_,hx.symm⟩
  intro hz
  have H := congrArg (fun p : Measure U => p univ) hx
  change (η D)⁻¹ * K (data x) univ = _ at H
  rw [mass,hz] at H
  simp at H

/-- Mutually recoverable observations give the same conditional law at the sample. -/
theorem same_data_law {Ω S R X : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace R] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    {r : Ω → R} (mr : Measurable r) {v : Ω → X} (mv : Measurable v)
    {f : S → R} (mf : Measurable f) {g : R → S} (mg : Measurable g)
    (fr : ∀ x, f (s x) = r x) (gs : ∀ x, g (r x) = s x) :
    ∀ᵐ x ∂μ, condDistrib v r μ (r x) = condDistrib v s μ (s x) := by
  let K := (condDistrib v s μ).comap g mg
  have law : μ.map (fun x => (r x,v x)) = μ.map r ⊗ₘ K := by
    ext E he
    let A := (fun p : S × X => (f p.1,p.2)) ⁻¹' E
    have mA : MeasurableSet A := ((mf.comp measurable_fst).prodMk measurable_snd) he
    have eq : (fun x => (r x,v x)) ⁻¹' E = (fun x => (s x,v x)) ⁻¹' A := by
      ext x; change (_,_) ∈ E ↔ (f (s x),v x) ∈ E; rw [fr]
    rw [Measure.map_apply (mr.prodMk mv) he,eq,←Measure.map_apply (ms.prodMk mv) mA,
      ←compProd_map_condDistrib mv.aemeasurable,Measure.compProd_apply he,Measure.compProd_apply mA,
      lintegral_map (Kernel.measurable_kernel_prodMk_left mA) ms,
      lintegral_map (Kernel.measurable_kernel_prodMk_left he) mr]
    apply lintegral_congr; intro x
    change condDistrib v s μ (s x) ((fun y => (f (s x),y)) ⁻¹' E) = condDistrib v s μ (g (r x)) _
    rw [gs,fr]
  have h := ae_of_ae_map mr.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd mr mv K law)
  filter_upwards [h] with x hx
  change condDistrib v s μ (g (r x)) = _ at hx
  simpa only [gs] using hx.symm

/-- Child label in the first dyadic subdivision of the normalized cube. -/
def childIndex {d : ℕ} (p : ObservationCube d) : Fin d → ℤ :=
  fun i => ⌊2 * (p i : ℝ)⌋

/-- Normalize the point inside its first dyadic child. -/
def childPoint {d : ℕ} (p : ObservationCube d) : ObservationCube d :=
  fun i => ⟨Int.fract (2 * (p i : ℝ)),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

private lemma child_index_measurable (d : ℕ) : Measurable (childIndex (d := d)) :=
  measurable_pi_lambda _ fun i => Int.measurable_floor.comp
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)))
private lemma child_point_measurable (d : ℕ) : Measurable (childPoint (d := d)) :=
  measurable_pi_lambda _ fun i => (measurable_fract.comp
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)))).subtype_mk

private lemma twice_coords (x : ℝ) :
    ⌊2*x⌋=2*⌊x⌋+⌊2*Int.fract x⌋ ∧ Int.fract (2*x)=Int.fract (2*Int.fract x) := by
  have e : 2*x = 2*Int.fract x+(2*⌊x⌋:ℤ) := by push_cast; linarith [Int.fract_add_floor x]
  rw [e,Int.floor_add_intCast,Int.fract_add_intCast,add_comm]
  exact ⟨rfl,rfl⟩

theorem translated_cell_child_relations {d : ℕ} (a u : Fin d → ℝ) (k : ℕ) :
    (∀ i, translatedCell a u (k+1) i = 2*translatedCell a u k i + childIndex (translatedCellPoint a u k) i) ∧
    translatedCellPoint a u (k+1) = childPoint (translatedCellPoint a u k) := by
  have e (i : Fin d) : (2:ℝ)^(k+1)*(u i-a i)=2*((2:ℝ)^k*(u i-a i)) := by rw [pow_succ]; ring
  constructor
  · intro i; simpa only [translatedCell,translatedCellPoint,childIndex,e] using (twice_coords _).1
  · funext i; apply Subtype.ext; simpa only [translatedCellPoint,childPoint,e] using (twice_coords _).2

/-- For any fixed window prefix, the two actual conditional measures at
successive translated dyadic cells obey exactly one dyadic magnification.
The chosen cell has positive mass at almost every sample. -/
theorem dyadic_window_child_law {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    {a u : Ω → Fin d → ℝ} (ma : Measurable a) (mu : Measurable u) (k : ℕ) :
    let data n (x : Ω) := (s x,translatedCell (a x) (u x) n)
    let v n (x : Ω) := translatedCellPoint (a x) (u x) n
    ∀ᵐ x ∂μ, let η := condDistrib (v k) (data k) μ (data k x)
             let D := childIndex ⁻¹' {childIndex (v k x)}
             η D ≠ 0 ∧ condDistrib (v (k+1)) (data (k+1)) μ (data (k+1) x) =
               (η D)⁻¹ • (η.restrict D).map childPoint := by
  intro data v
  have md (n : ℕ) : Measurable (data n) := ms.prodMk (measurable_pi_lambda _ fun i =>
    Int.measurable_floor.comp (measurable_const.mul (((measurable_pi_apply i).comp mu).sub ((measurable_pi_apply i).comp ma))))
  have mv (n : ℕ) : Measurable (v n) := measurable_pi_lambda _ fun i => (measurable_fract.comp
    (measurable_const.mul (((measurable_pi_apply i).comp mu).sub ((measurable_pi_apply i).comp ma)))).subtype_mk
  let refined (x : Ω) := (data k x,childIndex (v k x))
  have mr : Measurable refined := (md k).prodMk ((child_index_measurable d).comp (mv k))
  let forward (p : (S × (Fin d → ℤ)) × (Fin d → ℤ)) := (p.1.1,fun i => 2*p.1.2 i+p.2 i)
  let back (p : S × (Fin d → ℤ)) := ((p.1,fun i => p.2 i / 2),fun i => p.2 i-2*(p.2 i / 2))
  have mf : Measurable forward := by dsimp [forward]; fun_prop
  have mb : Measurable back := by dsimp [back]; fun_prop
  have dec (x : Ω) (i : Fin d) : translatedCell (a x) (u x) (k+1) i / 2 = translatedCell (a x) (u x) k i :=
    by simpa using translatedCell_parent (Nat.le_succ k) (a x) (u x) i
  have rec := same_data_law μ mr (md (k+1)) (mv (k+1)) mf mb
    (fun x => Prod.ext rfl (funext fun i => ((translated_cell_child_relations (a x) (u x) k).1 i).symm))
    (fun x => Prod.ext (Prod.ext rfl (funext (dec x))) (funext fun i => by
      change translatedCell _ _ _ i - 2*(_ / 2)=_
      rw [dec, (translated_cell_child_relations (a x) (u x) k).1]; simp; rfl))
  have step := conditional_law_refine_cell μ (md k) (mv k) (child_index_measurable d) (child_point_measurable d)
  have point : childPoint ∘ v k = v (k+1) := funext fun x => (translated_cell_child_relations _ _ k).2.symm
  rw [point] at step
  filter_upwards [rec,step] with x hx h
  exact ⟨h.1,hx.trans h.2⟩

attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Dyadic magnification of the measure and point. On a zero-mass observed
cell the measure field is set to the input measure; adapted laws give
these pairs probability zero. -/
noncomputable def dyadicMagnify {d : ℕ} (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d) :
    ProbabilityMeasure (ObservationCube d) × ObservationCube d :=
  let D := childIndex ⁻¹' {childIndex p.2}
  let η := p.1.val
  (if h : η D = 0 then p.1 else
    ⟨(η D)⁻¹ • (η.restrict D).map childPoint,⟨by
      change (η D)⁻¹ * ((η.restrict D).map childPoint) univ = 1
      rw [Measure.map_apply (child_point_measurable d) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)⟩⟩,childPoint p.2)

/-- The normalized pair at every level for the same prefix throughout a window. -/
def cellWindowPair {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Ω → S) (a u : Ω → Fin d → ℝ) (k : ℕ) :=
  conditionalWindowPair μ (fun x => (s x,translatedCell (a x) (u x) k))
    (fun x => translatedCellPoint (a x) (u x) k)

/-- On one full-measure set the finite-window pairs magnify exactly.
For every starting depth and window length the shift of a continuous
test's empirical sum is precisely the difference of the two end tests. -/
theorem dyadic_window_magnification {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    {a u : Ω → Fin d → ℝ} (ma : Measurable a) (mu : Measurable u) :
    let P := cellWindowPair μ s a u
    ∀ᵐ x ∂μ, (∀ k, dyadicMagnify (P k x) = P (k+1) x) ∧
      ∀ K L (f : (ProbabilityMeasure (ObservationCube d) × ObservationCube d) →ᵇ ℝ),
        (∑ j ∈ Finset.range L, (f (dyadicMagnify (P (K+j) x)) - f (P (K+j) x))) =
          f (P (K+L) x) - f (P K x) := by
  intro P
  filter_upwards [ae_all_iff.2 (fun n => dyadic_window_child_law μ ms ma mu n)] with x hx
  have step (k : ℕ) : dyadicMagnify (P k x) = P (k+1) x := by
    obtain ⟨pos,eq⟩ := hx k
    apply Prod.ext
    · apply Subtype.ext
      have h0 : (P k x).1.val (childIndex ⁻¹' {childIndex (P k x).2}) ≠ 0 := pos
      simp only [dyadicMagnify,dif_neg h0]
      exact eq.symm
    · exact (translated_cell_child_relations (a x) (u x) k).2.symm
  refine ⟨step,?_⟩
  intro K L f
  simp_rw [step]
  simpa only [Nat.add_assoc,Nat.add_zero] using Finset.sum_range_sub (fun n => f (P (K+n) x)) L

end Takagi
