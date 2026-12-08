import Takagi.LiftedEvent
import Takagi.PlanarCP
import Takagi.HorizontalGridEntropy

/-! # The lifted CP limit has mean entropy at least one bit

The cell information of the lifted window at the fine end is at least the
information of its horizontal coordinate, whose rate is one bit per level.
At the coarse end the record confines the lifted point to a box meeting
exponentially many cells, so its information is linear in the depth. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Conditional laws of a function of the observable. -/
theorem condDistrib_comp_ae {Ω S X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {v : Ω → X} (ms : Measurable s) (mv : Measurable v)
    {f : X → Y} (mf : Measurable f) :
    ∀ᵐ x ∂μ, condDistrib (f ∘ v) s μ (s x) = (condDistrib v s μ (s x)).map f := by
  have joint := observableKernel_joint μ (μ.map s) (condDistrib v s μ) s v ms mv
    (compProd_map_condDistrib mv.aemeasurable).symm (fun q => f q.2) (mf.comp measurable_snd)
  have e := condDistrib_ae_eq_of_measure_eq_compProd ms (mf.comp mv) _ joint
  filter_upwards [ae_of_ae_map ms.aemeasurable e] with x hx
  exact hx.symm

/-- **Entropy is at most the logarithm of the number of values.** -/
theorem observationEntropy_le_log_card {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → J}
    (mf : Measurable f) (S : Finset J) (hs : ∀ᵐ x ∂μ, f x ∈ S) :
    observationEntropy μ f ≤ Real.log S.card := by
  classical
  let p (j : J) := μ.real (f ⁻¹' {j})
  have p0 (j : J) : 0 ≤ p j := measureReal_nonneg
  have sum1 : ∑ j ∈ S, p j = 1 := by
    rw [show (∑ j ∈ S, p j) = μ.real (f ⁻¹' (S : Set J)) from
      sum_measureReal_preimage_singleton _ (fun j _ => mf (measurableSet_singleton j))]
    have mS : MeasurableSet (f ⁻¹' (S : Set J)) := mf S.finite_toSet.measurableSet
    have null : μ (f ⁻¹' (S : Set J))ᶜ = 0 := by
      rw [ae_iff] at hs; exact measure_mono_null (fun x hx => by simpa using hx) hs
    have := measureReal_compl (μ := μ) mS
    rw [measureReal_def, null, ENNReal.toReal_zero, measureReal_univ_eq_one] at this
    linarith
  have H : observationEntropy μ f = ∑ j ∈ S, p j * (-Real.log (p j)) :=
    finite_observation_sum μ mf S hs (fun j => -Real.log (p j))
  let T := S.filter (fun j => 0 < p j)
  have HT : ∑ j ∈ S, p j * (-Real.log (p j)) = ∑ j ∈ T, p j * Real.log (1 / p j) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro j _
    split_ifs with h
    · rw [one_div, Real.log_inv]
    · have : p j = 0 := le_antisymm (not_lt.1 h) (p0 j)
      simp [this]
  have sumT : ∑ j ∈ T, p j = 1 := by
    rw [← sum1, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro j _
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.1 h) (p0 j)).symm
  have jensen := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := T) (w := p) (p := fun j => 1 / p j)
    (fun j _ => p0 j) sumT (fun j hj => by
      have := (Finset.mem_filter.1 hj).2; exact one_div_pos.2 this)
  simp only [smul_eq_mul] at jensen
  have inner : ∑ j ∈ T, p j * (1 / p j) = T.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro j hj
    have := (Finset.mem_filter.1 hj).2
    field_simp
  rw [inner] at jensen
  have Tpos : 0 < T.card := by
    rcases Finset.eq_empty_or_nonempty T with e | ne
    · rw [e, Finset.sum_empty] at sumT; norm_num at sumT
    · exact ne.card_pos
  have mono : Real.log T.card ≤ Real.log S.card :=
    Real.log_le_log (by exact_mod_cast Tpos) (by exact_mod_cast Finset.card_filter_le S _)
  rw [H, HT]
  exact jensen.trans mono

/-- Lifted source: interval source with an independent four-dimensional grid. -/
abbrev LiftedSource := IntervalSource × (Fin 4 → PhaseCircle)

/-- Grid origin of the lifted source. -/
def gridOrigin4 (p : LiftedSource) : Fin 4 → ℝ := fun i => unitRep (p.2 i)

theorem measurable_gridOrigin4 : Measurable gridOrigin4 := measurable_pi_lambda _ fun i =>
  unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd)

/-- The record at prefix depth `N`. -/
def liftedRecord (b : ℝ) (N : ℕ) (p : LiftedSource) : (ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState :=
  ((parentObservation b 0 p.1, gridOrigin4 p), prefixGraphState b N p.1)

theorem measurable_liftedRecord (b : ℝ) (N : ℕ) : Measurable (liftedRecord b N) :=
  (((measurable_parentObservation b 0).comp measurable_fst).prodMk measurable_gridOrigin4).prodMk
    (((measurable_parentObservation b N).prodMk ((prefixInputOrigin_wholePast b N).mono (wholePast_le b N) le_rfl)).comp
      measurable_fst)

/-- The shifted lifted point. -/
def liftedPoint (b lam : ℝ) (c : ℂ) (p : LiftedSource) : Fin 4 → ℝ := liftedSample b lam c p.1 - gridOrigin4 p

theorem measurable_liftedPoint {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    Measurable (liftedPoint b lam c) :=
  ((measurable_liftedSample hb hs h1 hc).comp measurable_fst).sub measurable_gridOrigin4

/-- **The horizontal coordinate given the record.** -/
theorem lifted_horizontal_condDistrib {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (N : ℕ) :
    let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 4)
    ∀ᵐ p ∂P, condDistrib (fun p => liftedPoint b lam c p 0) (liftedRecord b N) P (liftedRecord b N p) =
      (parentKernel (prefixGraphState b N p.1).1).map
        (fun u => (prefixGraphState b N p.1).2 + (b⁻¹)^N * u - gridOrigin4 p 0) := by
  intro P
  let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
  let mk (z : IntervalSource) := (prefixInputOrigin b N z, parentObservation b 0 z)
  have hm : Measurable[wholePast b N] mk :=
    (prefixInputOrigin_wholePast b N).prodMk ((parentObservation_wholePast b 0).mono
      (wholePast_zero_le_prefix (zero_lt_one.trans hb).ne' N) le_rfl)
  have joint := parentObservation_marked_joint hb η stat N mk hm
  let sx (z : IntervalSource) := (parentObservation b N z, mk z)
  have msx : Measurable sx := (measurable_parentObservation b N).prodMk (hm.mono (wholePast_le b N) le_rfl)
  let recd (q : (ParentObservation × (ℝ × ParentObservation)) × (Fin 4 → PhaseCircle)) :
      (ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState :=
    ((q.1.2.2, fun i => unitRep (q.2 i)), (q.1.1, q.1.2.1))
  let back (r : (ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState) := (r.2.1, (r.2.2, r.1.1))
  let out (q : ((ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState) × ℝ) := q.1.2.2 + (b⁻¹)^N * q.2 - q.1.1.2 0
  have mr : Measurable recd := (measurable_fst.snd.snd.prodMk (measurable_pi_lambda _ fun i =>
    unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd))).prodMk
    (measurable_fst.fst.prodMk measurable_fst.snd.fst)
  have mb : Measurable back := measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst.fst)
  have mo : Measurable out := (measurable_fst.snd.snd.add (measurable_const.mul measurable_snd)).sub
    ((measurable_pi_apply 0).comp measurable_fst.fst.snd)
  have J := independent_record_joint P₀ (gridShiftLaw 4) msx (timeInput_measurable N) _ joint mr mb (fun _ => rfl) mo
  have md : Measurable (liftedRecord b N) := measurable_liftedRecord b N
  have outEq (p : LiftedSource) : out (liftedRecord b N p, timeInput N p.1) = liftedPoint b lam c p 0 := by
    simp only [out, liftedRecord, liftedPoint, prefixGraphState, liftedSample, Pi.sub_apply,
      Matrix.cons_val_zero]
    rw [prefix_input_pullback (zero_lt_one.trans hb).ne' N p.1]
  have J' : P.map (fun p => (liftedRecord b N p, liftedPoint b lam c p 0)) =
      P.map (liftedRecord b N) ⊗ₘ observableKernel ((parentKernel.comap Prod.fst measurable_fst).comap back mb) out mo := by
    have e : (fun p : LiftedSource => (liftedRecord b N p, liftedPoint b lam c p 0)) =
        fun p => (recd (sx p.1, p.2), out (recd (sx p.1, p.2), timeInput N p.1)) := by
      funext p; rw [← outEq]; rfl
    rw [e]
    exact J
  have mv : Measurable (fun p => liftedPoint b lam c p 0) := (measurable_pi_apply 0).comp
    (measurable_liftedPoint hb hs h1 hc)
  have eq := condDistrib_ae_eq_of_measure_eq_compProd md mv _ J'
  filter_upwards [ae_of_ae_map md.aemeasurable eq] with p hp
  rw [← hp]; rfl

end Takagi
