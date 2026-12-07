import Takagi.GoldenEventWindow
import Takagi.PieceWindowLimit

/-! Removing an observed event from the displayed measures in a quadratic window. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem score_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {v : Ω → PlanarLaw} (mv : Measurable v) (q : ℝ) (l : ℕ) :
    Integrable (fun x => projectedInformation l q (v x) * depthCost l) μ := by
  apply Integrable.mul_const
  apply (integrable_const (1:ℝ)).mono' (((measurable_projectedInformation l).comp
    (measurable_const.prodMk mv)).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖projectedInformation l q (v x)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (projectedInformation_bounds ..).1]
    exact (projectedInformation_bounds ..).2

private theorem set_integral_eq_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (ne : P E≠0) (f : Ω → ℝ) :
    (∫ x in E, f x ∂P) = P.real E * ∫ x, f x ∂ProbabilityTheory.cond P E := by
  simp only [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,Measure.real]
  rw [←mul_assoc,mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨ne,measure_ne_top P E⟩),one_mul]

/-- At every sequence of depths r(n) ≥ n, the original cell projection on a marked
event costs asymptotically at most its event-conditioned counterpart. -/
theorem forget_projection_event {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace W] (P : Measure Ω) [IsProbabilityMeasure P]
    {s : Ω → S} {a u : Ω → Fin 2 → ℝ} (ms : Measurable s) (ma : Measurable a) (mu : Measurable u)
    (w : ℕ → Ω → W) (mw : ∀ n, Measurable (w n)) (r : ℕ → ℕ) (deep : ∀ n, n≤r n)
    {B : Set ((S × (Fin 2 → ℝ)) × (Fin 2 → ℝ))} (mB : MeasurableSet B) (q : ℝ) (l : ℕ) :
    let mark x := ((s x,a x),u x)
    let E := mark ⁻¹' B
    ∀ (ne : P E≠0),
    let Q := ProbabilityTheory.cond P E
    let label := E.indicator (fun _ => (1:ℕ))
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure ne
    let d n x := ((((s x,label x),a x),translatedCell (a x) (u x) (r n)),w n x)
    let v n x := translatedCellPoint (a x) (u x) (r n)
    let G n x := projectedInformation l q (conditionalWindowPair Q (d n) (v n) x).1 * depthCost l
    let F n x := projectedInformation l q (cellWindowPair P (fun y => ((s y,a y),w n y)) a u (r n) x).1 * depthCost l
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, (∫ x in E, F n x ∂P) ≤ P.real E * (∫ x, G n x ∂Q)+ε := by
  classical
  intro mark E ne Q label d v G F ε ep
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure ne
  let V := Fin 2 → ℝ
  let I := Fin 2 → ℤ
  let D n := dyadicWindowData s a u (w n) (fun _ => r n)
  let c n x := translatedCell (a x) (u x) (r n)
  let raw n x := (((s x,a x),w n x),c n x)
  let pair n x := (D n x,label x)
  let score (η : PlanarLaw) := projectedInformation l q η*depthCost l
  let full n x := score (conditionalWindowPair P (D n) (v n) x).1
  let part n x := score (conditionalWindowPair P (pair n) (v n) x).1
  let δ n x := max 0 (full n x-part n x)
  have mm : Measurable mark := (ms.prodMk ma).prodMk mu
  have me : MeasurableSet E := mm mB
  have ml : Measurable label := measurable_const.indicator me
  have mc n : Measurable (c n) := (translated_cell_measurable ma mu _).1
  have mv n : Measurable (v n) := (translated_cell_measurable ma mu _).2
  have md n : Measurable (D n) := (ms.prodMk ma).prodMk ((measurable_const.prodMk (mc n)).prodMk (mw n))
  have mraw n : Measurable (raw n) := ((ms.prodMk ma).prodMk (mw n)).prodMk (mc n)
  have mp n : Measurable (pair n) := (md n).prodMk ml
  have md' n : Measurable (d n) := (((ms.prodMk ml).prodMk ma).prodMk (mc n)).prodMk (mw n)
  have excess : Tendsto (fun n => ∫ x, δ n x ∂P) atTop (𝓝 0) := by
    have H := forget_window_label P ms ma mu mw (fun n => measurable_const (a := r n)) (fun n _ => deep n)
      (show Measurable (B.indicator (fun _ => (1:ℕ))) from measurable_const.indicator mB) (measurable_const (a := q)) l
    convert H using 3
    funext x
    simp only [δ,full,part,score,←sub_mul]
    congr 5
  have first n : ∀ᵐ x ∂P, full n x=F n x := by
    let f (z : ((S × V) × W) × I) := (z.1.1,((r n,z.2),z.1.2))
    let g (z : (S × V) × (ℕ × I) × W) := ((z.1,z.2.2),z.2.1.2)
    have H := same_data_law P (mraw n) (md n) (mv n) (f := f) (g := g)
      (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop) (fun _ => rfl) (fun _ => rfl)
    exact H.mono fun x h => congrArg score (Subtype.ext h)
  have second n : ∀ᵐ x ∂Q, part n x=G n x := by
    let B' : Set (((S × V) × (ℕ × I) × W) × ℕ) := {z | z.2=1}
    have mb' : MeasurableSet B' := measurable_snd (measurableSet_singleton 1)
    have pre : pair n ⁻¹' B'=E := by
      ext x; change label x=1 ↔ x ∈ E; by_cases h : x ∈ E <;> simp [label,h]
    let K := condDistrib (v n) (pair n) P
    have J := conditional_joint_on_recorded_event P (mp n) (mv n) K (compProd_map_condDistrib (mv n).aemeasurable).symm mb'
    rw [pre] at J
    have H := ae_of_ae_map (mp n).aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd (μ := Q) (mp n) (mv n) K J)
    let f (z : ((S × V) × (ℕ × I) × W) × ℕ) := ((((z.1.1.1,z.2),z.1.1.2),z.1.2.1.2),z.1.2.2)
    let g (z : (((S × ℕ) × V) × I) × W) := (((z.1.1.1.1,z.1.1.2),((r n,z.1.2),z.2)),z.1.1.1.2)
    have H' := same_data_law Q (mp n) (md' n) (mv n) (f := f) (g := g)
      (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop) (fun _ => rfl) (fun _ => rfl)
    filter_upwards [H,H'] with x h h'
    exact congrArg score (Subtype.ext (h'.trans h.symm).symm)
  have iF n := score_integrable P ((kernelLaw_measurable _).comp (md n)) q l (v := fun x => (conditionalWindowPair P (D n) (v n) x).1)
  have iG n := score_integrable P ((kernelLaw_measurable _).comp (mp n)) q l (v := fun x => (conditionalWindowPair P (pair n) (v n) x).1)
  have iδ n : Integrable (δ n) P := (integrable_zero _ _ _).sup ((iF n).sub (iG n))
  filter_upwards [excess.eventually_lt_const ep] with n hn
  rw [← integral_congr_ae (ae_restrict_of_ae (first n)),←integral_congr_ae (second n),←set_integral_eq_cond P ne]
  have small := integral_mono_measure Measure.restrict_le_self (μ := P.restrict E)
    (f := δ n) (ae_of_all _ fun x => le_max_left ..) (iδ n)
  have bound : (∫ x in E, full n x ∂P) ≤ (∫ x in E, part n x ∂P)+(∫ x in E, δ n x ∂P) := by
    rw [←integral_add (iG n).integrableOn (iδ n).integrableOn]
    exact integral_mono (iF n).integrableOn ((iG n).integrableOn.add (iδ n).integrableOn)
      fun x => by have H := le_max_right 0 (full n x-part n x); change _ ≤ part n x+max 0 (full n x-part n x); linarith
  linarith

/-- Uniformity in the choice of a depth inside the window follows by selecting
one offending depth at each index where the assertion fails. -/
private theorem uniform_deep_bound {H : ℕ → ℕ → Prop}
    (sel : ∀ r : ℕ → ℕ, (∀ n, n≤r n) → ∀ᶠ n in atTop, H n (r n)) :
    ∀ᶠ n in atTop, ∀ k, n≤k → H n k := by
  classical
  let r (n : ℕ) := if h : ∃ k, n≤k ∧ ¬H n k then h.choose else n
  have hr n : n≤r n := by
    dsimp [r]; split <;> rename_i h
    · exact h.choose_spec.1
    · exact le_rfl
  filter_upwards [sel r hr] with n hn k hk
  by_contra fail
  have h : ∃ k, n≤k ∧ ¬H n k := ⟨k,hk,fail⟩
  exact h.choose_spec.2 (by simpa only [r,dif_pos h] using hn)

/-- An eventwise bound proved for the conditional source descends to
the original marked limit, on the very subsequence selected by the lower
estimate. Passing to the limit costs one dyadic level. -/
theorem marked_event_projection_transfer {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace W] (P : Measure Ω) [IsProbabilityMeasure P]
    {s : Ω → S} {a u : Ω → Fin 2 → ℝ} (ms : Measurable s) (ma : Measurable a) (mu : Measurable u)
    (w : ℕ → Ω → W) (mw : ∀ n, Measurable (w n))
    {B : Set ((S × (Fin 2 → ℝ)) × (Fin 2 → ℝ))} (mB : MeasurableSet B) (q : ℝ) (l : ℕ) (C : ℝ) :
    let mark x := ((s x,a x),u x)
    let E := mark ⁻¹' B
    ∀ (ne : P E≠0),
    let Q := ProbabilityTheory.cond P E
    let label := E.indicator (fun _ => (1:ℕ))
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure ne
    let d n k x := ((((s x,label x),a x),translatedCell (a x) (u x) k),w n x)
    let v k x := translatedCellPoint (a x) (u x) k
    let G n k x := projectedInformation (l+1) q (conditionalWindowPair Q (d n k) (v k) x).1 * depthCost (l+1)
    (∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      (∑ i ∈ Finset.range (n*n), ∫ x, G n (n+i) x ∂Q)/(n:ℝ)^2 ≤ C+ε) →
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod P
    let z := mark ∘ Prod.snd
    let Y n := sampledWindowPair P len s a u (w n) n
    ∀ {k : ℕ → ℕ} {K : Kernel _ PlanarPair} [IsMarkovKernel K], StrictMono k → MarkedSampleLimit M z Y k K →
      (∫ p in Prod.fst ⁻¹' B, projectedInformation l q p.2.1 * depthCost l ∂(M.map z ⊗ₘ K)) ≤ P.real E*C := by
  classical
  intro mark E ne Q label d v G cap len M z Y k K _ mono lim
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure ne
  let L := depthCost (l+1)
  let cell n j := cellWindowPair P (fun y => ((s y,a y),w n y)) a u j
  let F n j x := projectedInformation (l+1) q (cell n j x).1*L
  have mm : Measurable mark := (ms.prodMk ma).prodMk mu
  have me : MeasurableSet E := mm mB
  have mY n := (selected_cell_pair P len ms ma mu (mw n) n).1
  have mf n j : Measurable (F n j) := ((measurable_projectedInformation _).comp
    (measurable_const.prodMk (measurable_cell_pair P ((ms.prodMk ma).prodMk (mw n)) ma mu j).fst)).mul_const _
  have lp : 0<L := neg_pos.2 (Real.log_neg (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))
  have prob : P.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq measureReal_univ_eq_one
  apply lim.projected_upper M (mm.comp measurable_snd) mY mB q l
  intro ε ep
  have uniform := uniform_deep_bound (H := fun n j => (∫ x in E, F n j x ∂P) ≤
    P.real E*(∫ x, G n j x ∂Q)+ε/2) (fun r hr =>
      forget_projection_event P ms ma mu w mw r hr mB q (l+1) ne (ε/2) (half_pos ep))
  filter_upwards [mono.tendsto_atTop.eventually uniform,mono.tendsto_atTop.eventually (cap (ε/2) (half_pos ep)),
    mono.tendsto_atTop.eventually (eventually_gt_atTop (0:ℕ))] with i hI hQ pos
  let n := k i
  have size : len n+1=n*n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero pos.ne' pos.ne'))
  have np : 0<(n:ℝ)^2 := by have : 0<n := pos; positivity
  let g j := E.indicator (F n (n+j))
  have mg j : Measurable (g j) := (mf n _).indicator me
  have bound j x : ‖g j x‖≤L := by
    by_cases h : x ∈ E
    · dsimp [g]; rw [indicator_of_mem h]; change ‖projectedInformation (l+1) q _ * L‖≤L
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (projectedInformation_bounds ..).1 lp.le)]
      exact mul_le_of_le_one_left lp.le (projectedInformation_bounds ..).2
    · simp [g,indicator_of_not_mem h,lp.le]
  have avg := integral_uniform_window_depth P len n g mg L bound
  have mpre : MeasurableSet (z ⁻¹' B) := (mm.comp measurable_snd) mB
  have eq : (∫ p in z ⁻¹' B, projectedInformation (l+1) q (Y n p).1*L ∂M)=
      (∑ j ∈ Finset.range (n*n), ∫ x in E, F n (n+j) x ∂P)/(n:ℝ)^2 := by
    rw [←integral_indicator mpre]
    calc
      _ = ∫ p, g (p.1 n) p.2 ∂M := by
        apply integral_congr_ae; filter_upwards [(selected_cell_pair P len ms ma mu (mw n) n).2] with p hp
        by_cases h : p.2 ∈ E
        · have hz : p ∈ z ⁻¹' B := h
          rw [indicator_of_mem hz]; dsimp only [g]; rw [indicator_of_mem h]
          exact congrArg (fun a : PlanarPair => projectedInformation (l+1) q a.1*L) hp
        · have hz : p ∉ z ⁻¹' B := h
          simp only [indicator_of_not_mem hz,g,indicator_of_not_mem h]
      _ = _ := by
        rw [avg,size]; simp only [g,integral_indicator me,Nat.cast_mul,pow_two,div_eq_inv_mul]
  change (∫ p in z ⁻¹' B, projectedInformation (l+1) q (Y n p).1*L ∂M) ≤ _
  rw [eq]
  have sum := Finset.sum_le_sum (s := Finset.range (n*n)) (fun j _ => hI (n+j) (Nat.le_add_right n j))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul] at sum
  have Qb := mul_le_mul_of_nonneg_left ((div_le_iff₀ np).1 hQ) (measureReal_nonneg (μ := P) (s := E))
  apply (div_le_iff₀ np).2
  have err := mul_le_mul_of_nonneg_right prob (show 0≤(ε/2)*(n:ℝ)^2 by positivity)
  nlinarith only [sum,Qb,err]

end Takagi
