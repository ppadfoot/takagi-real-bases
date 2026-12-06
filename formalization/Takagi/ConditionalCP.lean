import Takagi.WindowSampling

/-! Conditional dyadic CP-distributions for a single randomly shifted dyadic
grid. The prefix stays fixed throughout each uniform window. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem translated_cell_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {a u : Ω → Fin d → ℝ}
    (ma : Measurable a) (mu : Measurable u) (k : ℕ) :
    Measurable (fun x => translatedCell (a x) (u x) k) ∧ Measurable (fun x => translatedCellPoint (a x) (u x) k) := by
  have coord (i : Fin d) : Measurable (fun x => (2:ℝ)^k * (u x i-a x i)) :=
    measurable_const.mul (((measurable_pi_apply i).comp mu).sub ((measurable_pi_apply i).comp ma))
  exact ⟨measurable_pi_lambda _ fun i => Int.measurable_floor.comp (coord i),
    measurable_pi_lambda _ fun i => (measurable_fract.comp (coord i)).subtype_mk⟩

/-- The law of the normalized observation in a realized translated cell is
the normalized restriction of the prefix law transported to the unit cube. -/
theorem normalized_prefix_cell_law {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Ω → S} (ms : Measurable s) {u : Ω → Fin d → ℝ} (mu : Measurable u)
    (a : Fin d → ℝ) (k : ℕ) :
    ∀ᵐ x ∂μ, let η := condDistrib u s μ (s x)
             let cell := fun z => translatedCell a z k
             let point := fun z => translatedCellPoint a z k
             let D := cell ⁻¹' {cell (u x)}
             η D ≠ 0 ∧ condDistrib (point ∘ u) (fun y => (s y,cell (u y))) μ (s x,cell (u x)) =
               (η D)⁻¹ • (η.restrict D).map point := by
  obtain ⟨mc,mp⟩ := translated_cell_measurable (a := fun _ : Fin d → ℝ => a)
    (u := id) measurable_const measurable_id k
  exact conditional_law_refine_cell μ ms mu mc mp

private lemma measurable_cell_pair {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    {a u : Ω → Fin d → ℝ} (ma : Measurable a) (mu : Measurable u) (k : ℕ) :
    Measurable (cellWindowPair μ s a u k) := by
  obtain ⟨mc,mv⟩ := translated_cell_measurable ma mu k
  exact ((kernelLaw_measurable (condDistrib _ _ μ)).comp (ms.prodMk mc)).prodMk mv

/-- Pair sampled by selecting a uniform offset, keeping that depth, the
state, the translation, the observed cell and the prefix as conditioning data. -/
def sampledWindowPair {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
    {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (length : ℕ → ℕ)
    (s : Ω → S) (a u : Ω → Fin d → ℝ) (w : Ω → W) (n : ℕ) :=
  let k (p : (ℕ → ℕ) × Ω) := n + p.1 n
  conditionalWindowPair ((windowDepthLaw length).prod μ)
    (dyadicWindowData (s ∘ Prod.snd) (a ∘ Prod.snd) (u ∘ Prod.snd) (w ∘ Prod.snd) k)
    (fun p => translatedCellPoint (a p.2) (u p.2) (k p))

theorem selected_cell_pair {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace W] {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (length : ℕ → ℕ)
    {s : Ω → S} (ms : Measurable s) {a u : Ω → Fin d → ℝ} (ma : Measurable a) (mu : Measurable u)
    {w : Ω → W} (mw : Measurable w) (n : ℕ) :
    Measurable (sampledWindowPair μ length s a u w n) ∧
    ∀ᵐ p ∂(windowDepthLaw length).prod μ, sampledWindowPair μ length s a u w n p =
      cellWindowPair μ (fun x => ((s x,a x),w x)) a u (n+p.1 n) p.2 := by
  let V := Fin d → ℝ
  let I := Fin d → ℤ
  let S₀ := ((S × V) × W) × I
  let k (t : ℕ → ℕ) := n + t n
  let A (i : ℕ) (x : Ω) : S₀ := (((s x,a x),w x),translatedCell (a x) (u x) i)
  let v (i : ℕ) (x : Ω) := translatedCellPoint (a x) (u x) i
  let P := (windowDepthLaw length).prod μ
  let d₁ (p : (ℕ → ℕ) × Ω) := (A (k p.1) p.2,k p.1)
  let move (p : S₀ × ℕ) := (p.1.1.1,((p.2,p.1.2),p.1.1.2))
  let back (q : (S × V) × (ℕ × I) × W) : S₀ × ℕ := (((q.1,q.2.2),q.2.1.2),q.2.1.1)
  let d₂ (p : (ℕ → ℕ) × Ω) := move (d₁ p)
  let obs (p : (ℕ → ℕ) × Ω) := v (k p.1) p.2
  have mk : Measurable k := measurable_const.add (measurable_pi_apply n)
  have mA (i : ℕ) : Measurable (A i) := ((ms.prodMk ma).prodMk mw).prodMk (translated_cell_measurable ma mu i).1
  have mv (i : ℕ) : Measurable (v i) := (translated_cell_measurable ma mu i).2
  have m₁ : Measurable d₁ := (measurable_selected mk mA).prodMk (mk.comp measurable_fst)
  have mf : Measurable move := by dsimp [move,S₀,V,I]; fun_prop
  have mb : Measurable back := by dsimp [back,S₀,V,I]; fun_prop
  have m₂ : Measurable d₂ := mf.comp m₁
  have mo : Measurable obs := measurable_selected mk mv
  refine ⟨((kernelLaw_measurable (condDistrib obs d₂ P)).comp m₂).prodMk mo,?_⟩
  have same := same_data_law P m₁ m₂ mo mf mb (fun _ => rfl) (fun _ => rfl)
  have mix := conditional_law_independent_index μ (windowDepthLaw length) mk mA mv
  filter_upwards [same,mix] with p h₁ h₂
  exact Prod.ext (Subtype.ext (h₁.trans h₂)) rfl

/-- A dyadic CP-distribution is an adapted probability law on measure-point
pairs which preserves its law under dyadic magnification. -/
def DyadicCP {d : ℕ} (P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)) : Prop :=
  IsProbabilityMeasure P ∧ AdaptedPairLaw P ∧ MeasurePreserving dyadicMagnify P P

/-- Stable convergence of the windows to CP fibers with null boundaries.
The shared marginal input specifies the unconditional law of a normalized
point at each depth. An independent uniform shift supplies it below. -/
theorem conditional_cp_of_point_law {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Ω → S} (ms : Measurable s) {a u : Ω → Fin d → ℝ} (ma : Measurable a) (mu : Measurable u)
    (length : ℕ → ℕ) (grow : Tendsto length atTop atTop)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {w : (n : ℕ) → Ω → W n} (mw : ∀ n, Measurable (w n))
    (ρ : Measure (ObservationCube d)) (null : ρ (rationalCubeFaces d) = 0)
    (uniform : ∀ k, MeasurePreserving (fun x => translatedCellPoint (a x) (u x) k) μ ρ) :
    let M := (windowDepthLaw length).prod μ
    let Z (p : (ℕ → ℕ) × Ω) := ((s p.2,a p.2),u p.2)
    let Y n := sampledWindowPair μ length s a u (w n) n
    ∃ (k : ℕ → ℕ) (Q : Kernel _ (ProbabilityMeasure (ObservationCube d) × ObservationCube d)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
        ∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧
          ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces d ∧ p.1.val (rationalCubeFaces d) = 0 := by
  intro M Z Y
  let base (x : Ω) := ((s x,a x),u x)
  have mb : Measurable base := (ms.prodMk ma).prodMk mu
  have mz : Measurable Z := mb.comp measurable_snd
  letI : IsProbabilityMeasure (M.map Z) := isProbabilityMeasure_map mz.aemeasurable
  let depth (n : ℕ) (p : (ℕ → ℕ) × Ω) := n + p.1 n
  have md (n : ℕ) : Measurable (depth n) := measurable_const.add ((measurable_pi_apply n).comp measurable_fst)
  let contextState (n : ℕ) (x : Ω) := ((s x,a x),w n x)
  have mp (n : ℕ) : Measurable (contextState n) := (ms.prodMk ma).prodMk (mw n)
  let P n := cellWindowPair μ (contextState n) a u
  have each (n : ℕ) := selected_cell_pair μ length ms ma mu (mw n) n
  have mY (n : ℕ) : Measurable (Y n) := (each n).1
  obtain ⟨k,Q,mono,mk,lim,adapt⟩ := translated_dyadic_window_adaptation M
    (ms.comp measurable_snd) (ma.comp measurable_snd) (mu.comp measurable_snd) depth md
    (fun n p => Nat.le_add_right n (p.1 n)) (fun n => w n ∘ Prod.snd) (fun n => (mw n).comp measurable_snd)
  letI : IsMarkovKernel Q := mk
  change MarkedSampleLimit M Z Y k Q at lim
  let point : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d,ObservationCube d) := ⟨Prod.snd,continuous_snd⟩
  have same (n : ℕ) : MeasurePreserving (fun p => point (Y n p)) M ρ := by
    refine ⟨(mY n).snd,?_⟩
    ext E he
    rw [Measure.map_apply (f := fun p => point (Y n p)) (mY n).snd he]
    rw [show M = (windowDepthLaw length).prod μ from rfl, Measure.prod_apply (s := (fun p => point (Y n p)) ⁻¹' E) ((mY n).snd he)]
    have slice (t : ℕ → ℕ) : μ (Prod.mk t ⁻¹' ((fun p => point (Y n p)) ⁻¹' E)) = ρ E :=
      (uniform (n+t n)).measure_preimage he.nullMeasurableSet
    simp only [slice,lintegral_const,measure_univ,mul_one]
  have marg := lim.point_marginal M point ρ same
  have points : ∀ᵐ z ∂M.map Z, ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces d := by
    apply Measure.ae_ae_of_ae_compProd (μ := M.map Z) (κ := Q) (p := fun p => p.2.2 ∉ rationalCubeFaces d)
    apply ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable (p := fun x => x ∉ rationalCubeFaces d)
    rw [show (M.map Z ⊗ₘ Q).map (Prod.snd ∘ Prod.snd) = ρ from marg]
    exact measure_zero_iff_ae_nmem.mp null
  have faces := (adapt.and points).mono (fun z hz => hz.2.and (hz.1.null_set _ hz.2))
  have cont := (adapt.and faces).mono (fun z hz => adapted_dyadicMagnify_continuous (Q z) hz.1 hz.2)
  have inv := lim.invariant M mz mY mono (dyadicMagnify_measurable d) cont
  apply Exists.intro k; apply Exists.intro Q
  refine ⟨mono,mk,lim,?_⟩
  suffices hi : ∀ᵐ z ∂M.map Z, MeasurePreserving dyadicMagnify (Q z) (Q z) by
    filter_upwards [adapt,faces,hi] with z hA hF hI
    exact ⟨⟨inferInstance,hA,hI⟩,hF⟩
  apply inv
  intro E me f
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have lt : Tendsto (fun n => ((length n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp grow)
  apply squeeze_zero (fun _ => norm_nonneg _) _ (lt.const_div_atTop (2*‖f‖))
  intro n
  have bound := uniform_window_shift_bound μ length n (P n) (measurable_cell_pair μ (mp n) ma mu)
    (dyadicMagnify_measurable d) ((dyadic_window_magnification μ (mp n) ma mu).mono fun _ h => h.1) (mb me) f
  let obs (p : (ℕ → ℕ) × Ω) := P n (n+p.1 n) p.2
  have eq : Y n =ᵐ[M] obs := (each n).2
  have sameInt (g : _ → ℝ) : (∫ p in Z ⁻¹' E, g (Y n p) ∂M) = ∫ p in Z ⁻¹' E, g (obs p) ∂M :=
    integral_congr_ae ((ae_restrict_of_ae eq).mono fun p h => congrArg g h)
  rw [sameInt (fun y => f (dyadicMagnify y)),sameInt f]
  exact bound

/-- Conditional dyadic CP-distributions of the article. The same shift
is used at every scale. The prefix may change between windows. The
subsequence works for every integrable measurable mark test, and almost
every conditional fiber is both adapted and invariant under magnification. -/
theorem conditional_dyadic_cp {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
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
    ∃ (k : ℕ → ℕ) (Q : Kernel _ (ProbabilityMeasure (ObservationCube d) × ObservationCube d)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
        ∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧
          ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces d ∧ p.1.val (rationalCubeFaces d) = 0 := by
  intro μ₀ M A Z Y
  have ma : Measurable A := measurable_pi_lambda _ fun i =>
    unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  exact conditional_cp_of_point_law μ₀ (ms.comp measurable_fst) ma (mu.comp measurable_fst)
    length grow mw (uniformObservationCube d) (rationalCubeFaces_null d)
    (fun k => random_grid_point_uniform μ mu (k := fun _ => k) measurable_const)

end Takagi
