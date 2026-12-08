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

/-- Coordinates of the lifted sample are bounded. -/
theorem liftedSample_coord_bound {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (z : IntervalSource) (i : Fin 4), |liftedSample b lam c z i| ≤ R := by
  obtain ⟨RF, RFp, bound⟩ := torus_unit_bound hb hs h1
  set CD := 1 / (1 - ‖(lam:ℂ)*c‖)
  have ac := lam_c_lt_one hb hs h1 hc
  have CDp : 0 ≤ CD := by have : 0 < 1 - ‖(lam:ℂ)*c‖ := by linarith
                          positivity
  refine ⟨1 + CD + RF, by positivity, fun z i => ?_⟩
  have hX : |timeInput 0 z| ≤ 1 := by
    have h := (unitRep_spec (z.2 0)).1
    show |unitRep (z.2 0)| ≤ 1
    rw [abs_of_nonneg h.1]; exact h.2.le
  have hD : ‖liftedD b lam c z‖ ≤ CD := norm_complexCoordinate_le ac _ _ _
  have hre : |(liftedD b lam c z).re| ≤ CD := (Complex.abs_re_le_norm _).trans hD
  have him : |(liftedD b lam c z).im| ≤ CD := (Complex.abs_im_le_norm _).trans hD
  have hY : |sampledHeight b lam z| ≤ RF := by
    have h := (unitRep_spec (z.2 0)).1
    exact bound _ _ ⟨h.1, h.2.le⟩
  fin_cases i <;> simp only [liftedSample, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three] <;> simp <;> linarith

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

theorem liftedPoint_zero_mem (b lam : ℝ) (c : ℂ) (p : LiftedSource) : liftedPoint b lam c p 0 ∈ Ioo (-1:ℝ) 1 := by
  have X := (unitRep_spec (p.1.2 0)).1
  have G := (unitRep_spec (p.2 0)).1
  change timeInput 0 p.1 - unitRep (p.2 0) ∈ Ioo (-1:ℝ) 1
  change unitRep (p.1.2 0) - unitRep (p.2 0) ∈ Ioo (-1:ℝ) 1
  constructor <;> linarith [X.1, X.2, G.1, G.2]

/-- The horizontal cell index at depth `J`. -/
def hIndex (J : ℕ) (y : ℝ) : ℤ := ⌊(2:ℝ)^J * y⌋

theorem measurable_hIndex (J : ℕ) : Measurable (hIndex J) := Int.measurable_floor.comp (measurable_const.mul measurable_id)

theorem hIndex_affine {J : ℕ} {β : ℝ} (hβ : 0 < β) (d A u : ℝ) :
    hIndex J (d + β * u - A) = scalarGridIndex ((A - d) / β) (((2:ℝ)⁻¹)^J / β) u := by
  unfold hIndex scalarGridIndex
  congr 1
  have h2 : (0:ℝ) < 2^J := by positivity
  field_simp
  ring

/-- **Fine end.** The lifted cell information dominates the horizontal grid entropy
of the terminal parent kernel. -/
theorem lifted_fine_information {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (N J : ℕ) :
    let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 4)
    let I := prefixCellInformation P (liftedRecord b N) 0 (liftedPoint b lam c) J
    let G (p : LiftedSource) := scalarGridEntropy (parentKernel (parentObservation b N p.1))
      ((gridOrigin4 p 0 - prefixInputOrigin b N p.1) / (b⁻¹)^N) (((2:ℝ)⁻¹)^J / (b⁻¹)^N)
    Integrable I P ∧ Integrable G P ∧ (∫ p, G p ∂P) ≤ ∫ p, I p ∂P := by
  intro P I G
  have bp := zero_lt_one.trans hb
  have β0 : 0 < (b⁻¹)^N := pow_pos (inv_pos.2 bp) N
  set rec := liftedRecord b N
  set v := liftedPoint b lam c
  have mrec := measurable_liftedRecord b N
  have mv := measurable_liftedPoint (c := c) hb hs h1 hc
  have mv0 : Measurable (fun p => v p 0) := (measurable_pi_apply 0).comp mv
  -- integrability of I via the lifted finite range
  have cellLab : Measurable (fun y : Fin 4 → ℝ => translatedCell 0 y J) :=
    (translated_cell_measurable (a := fun _ : Fin 4 → ℝ => 0) (u := id) measurable_const measurable_id J).1
  obtain ⟨Rb, Rbp, bnd⟩ := liftedSample_coord_bound hb hs h1 hc
  -- the horizontal information
  let A0 := Finset.Icc (⌊(2:ℝ)^J * (-1)⌋) (⌊(2:ℝ)^J * 1⌋)
  have range0 : ∀ᵐ p ∂P, hIndex J (v p 0) ∈ A0 := Eventually.of_forall fun p => by
    have m := liftedPoint_zero_mem b lam c p
    have zp : (0:ℝ) ≤ 2^J := by positivity
    exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_left m.1.le zp),
      Int.floor_le_floor (mul_le_mul_of_nonneg_left m.2.le zp)⟩
  obtain ⟨iIx, iEx, eqx⟩ := finite_conditional_information P mrec mv0 (measurable_hIndex J) A0 range0
  set Ix := fun p => -Real.log ((condDistrib (fun p => v p 0) rec P (rec p)).real
    (hIndex J ⁻¹' {hIndex J (v p 0)}))
  -- the conditional horizontal law
  have law := lifted_horizontal_condDistrib hb hs h1 hc η stat N
  have entEq : (fun p => observationEntropy (condDistrib (fun p => v p 0) rec P (rec p)) (hIndex J)) =ᵐ[P] G := by
    filter_upwards [law] with p hp
    rw [hp]
    have mφ : Measurable (fun u => (prefixGraphState b N p.1).2 + (b⁻¹)^N * u - gridOrigin4 p 0) :=
      (measurable_const.add (measurable_const.mul measurable_id)).sub_const _
    rw [observationEntropy_map _ mφ (measurable_hIndex J)]
    simp only [G]
    unfold scalarGridEntropy observationEntropy
    congr 1; funext u
    have e (y : ℝ) : (hIndex J ∘ fun u => (prefixGraphState b N p.1).2 + (b⁻¹)^N * u - gridOrigin4 p 0) y =
        scalarGridIndex ((gridOrigin4 p 0 - prefixInputOrigin b N p.1) / (b⁻¹)^N) (((2:ℝ)⁻¹)^J / (b⁻¹)^N) y :=
      hIndex_affine β0 _ _ _
    simp only [scalarGridCell]
    have hset : (hIndex J ∘ fun u => (prefixGraphState b N p.1).2 + (b⁻¹)^N * u - gridOrigin4 p 0) ⁻¹'
        {(hIndex J ∘ fun u => (prefixGraphState b N p.1).2 + (b⁻¹)^N * u - gridOrigin4 p 0) u} =
        scalarGridIndex ((gridOrigin4 p 0 - prefixInputOrigin b N p.1) / (b⁻¹)^N) (((2:ℝ)⁻¹)^J / (b⁻¹)^N) ⁻¹'
        {scalarGridIndex ((gridOrigin4 p 0 - prefixInputOrigin b N p.1) / (b⁻¹)^N) (((2:ℝ)⁻¹)^J / (b⁻¹)^N) u} := by
      ext y; simp only [mem_preimage, mem_singleton_iff, e]
    rw [hset]
    rfl
  have iG : Integrable G P := iEx.congr entEq
  -- the lifted information
  let Acell := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (⌊(2:ℝ)^J * (-(Rb+2))⌋) (⌊(2:ℝ)^J * (Rb+2)⌋))
  have rangeL : ∀ᵐ p ∂P, translatedCell 0 (v p) J ∈ Acell := Eventually.of_forall fun p => by
    apply Fintype.mem_piFinset.2; intro i
    have zp : (0:ℝ) ≤ 2^J := by positivity
    have bi : |v p i| ≤ Rb + 2 := by
      have G0 := (unitRep_spec (p.2 i)).1
      have u0 : |liftedSample b lam c p.1 i| ≤ Rb + 1 := (bnd p.1 i).trans (by linarith)
      change |liftedSample b lam c p.1 i - unitRep (p.2 i)| ≤ Rb + 2
      have := abs_sub (liftedSample b lam c p.1 i) (unitRep (p.2 i))
      rw [abs_of_nonneg G0.1] at this
      linarith [G0.2]
    change ⌊(2:ℝ)^J * (v p i - 0)⌋ ∈ _
    rw [sub_zero]
    exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (v p i)]) zp),
      Int.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (v p i)]) zp)⟩
  obtain ⟨iI, _, _⟩ := finite_conditional_information P mrec mv cellLab Acell rangeL
  have iI' : Integrable I P := by
    refine iI.congr (Eventually.of_forall fun p => ?_)
    simp only [I, prefixCellInformation, Measure.real]
  refine ⟨iI', iG, ?_⟩
  -- pointwise comparison
  have pos := ae_condDistrib_cell_pos P mrec mv cellLab
  have comp := condDistrib_comp_ae P mrec mv (f := fun y : Fin 4 → ℝ => y 0) (measurable_pi_apply 0)
  have cmp : ∀ᵐ p ∂P, Ix p ≤ I p := by
    filter_upwards [pos, comp] with p hp hc'
    simp only [Ix, I, prefixCellInformation]
    have e : condDistrib (fun p => v p 0) rec P (rec p) = (condDistrib v rec P (rec p)).map (fun y => y 0) := hc'
    rw [e, Measure.real, Measure.map_apply (measurable_pi_apply 0) ((measurable_hIndex J) (measurableSet_singleton _))]
    apply neg_le_neg
    apply Real.log_le_log (ENNReal.toReal_pos hp (measure_ne_top _ _))
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro y hy
    simp only [mem_preimage, mem_singleton_iff] at hy ⊢
    have := congrFun hy 0
    simp only [translatedCell, Pi.zero_apply, sub_zero] at this
    exact this
  calc (∫ p, G p ∂P) = ∫ p, Ix p ∂P := by
        rw [eqx]; exact (integral_congr_ae entEq).symm
    _ ≤ ∫ p, I p ∂P := integral_mono_ae iIx iI' cmp

/-- Conditional laws carry the pointwise support constraints of the record. -/
theorem condDistrib_ae_mem {Ω S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {v : Ω → X} (ms : Measurable s) (mv : Measurable v)
    {B : Set (S × X)} (mB : MeasurableSet B) (hB : ∀ᵐ x ∂μ, (s x, v x) ∈ B) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condDistrib v s μ (s x), (s x, y) ∈ B := by
  have joint : μ.map (fun x => (s x, v x)) = μ.map s ⊗ₘ condDistrib v s μ :=
    (compProd_map_condDistrib mv.aemeasurable).symm
  have H : ∀ᵐ q ∂(μ.map s ⊗ₘ condDistrib v s μ), q ∈ B := by
    rw [← joint]; exact (ae_map_iff (p := fun q => q ∈ B) (ms.prodMk mv).aemeasurable mB).2 hB
  exact ae_of_ae_map ms.aemeasurable (Measure.ae_ae_of_ae_compProd H)

/-- **Coarse end.** The lifted cell information at depth `J` is at most the
logarithm of the number of cells meeting the box of the record. -/
theorem lifted_coarse_information {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N J : ℕ,
      let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 4)
      let I := prefixCellInformation P (liftedRecord b N) 0 (liftedPoint b lam c) J
      (∫ p, I p ∂P) ≤ Real.log (((2:ℝ)^J * (b⁻¹)^N + 2) * ((2:ℝ)^J * C + 2)^3) := by
  obtain ⟨RF, RFp, bound⟩ := torus_unit_bound hb hs h1
  obtain ⟨Rb, Rbp, bnd⟩ := liftedSample_coord_bound hb hs h1 hc
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  refine ⟨2 * Rb + 2 + 2 * RF, by positivity, ?_⟩
  intro N J P I
  set C := 2 * Rb + 2 + 2 * RF
  have Cp : 0 ≤ C := by positivity
  set rec := liftedRecord b N
  set v := liftedPoint b lam c
  have mrec := measurable_liftedRecord b N
  have mv := measurable_liftedPoint (c := c) hb hs h1 hc
  have cellLab : Measurable (fun y : Fin 4 → ℝ => translatedCell 0 y J) :=
    (translated_cell_measurable (a := fun _ : Fin 4 → ℝ => 0) (u := id) measurable_const measurable_id J).1
  set β := (b⁻¹)^N
  have βp : 0 < β := pow_pos (inv_pos.2 bp) N
  -- the box of a record
  let lo (r : (ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState) (i : Fin 4) : ℝ :=
    if i = 0 then r.2.2 - r.1.2 0
    else if i = 3 then prefixHeightOrigin b lam N r.2.1.1.1 r.2.2 - r.1.2 3 - lam^N * RF
    else -(Rb + 1)
  let wd (i : Fin 4) : ℝ := if i = 0 then β else if i = 3 then 2 * lam^N * RF else 2 * Rb + 1
  let box := {q : ((ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState) × (Fin 4 → ℝ) |
    ∀ i, lo q.1 i ≤ q.2 i ∧ q.2 i ≤ lo q.1 i + wd i}
  have mlo (i : Fin 4) : Measurable (fun r => lo r i) := by
    have mH : Measurable (fun r : (ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState =>
        prefixHeightOrigin b lam N r.2.1.1.1 r.2.2) := by
      have m1 : Measurable (fun r : (ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState =>
          (r.2.1.1.1, -r.2.2 / (b⁻¹)^N)) := measurable_snd.fst.fst.fst.prodMk (measurable_snd.snd.neg.div_const _)
      have h := (measurable_torusHeight hb hs h1).comp m1
      exact (measurable_const.mul h).neg
    by_cases h0 : i = 0
    · simp only [lo, h0, if_true]
      exact measurable_snd.snd.sub ((measurable_pi_apply 0).comp measurable_fst.snd)
    · by_cases h3 : i = 3
      · simp only [lo, h3, if_true, show (3 : Fin 4) ≠ 0 by decide, if_false]
        exact (mH.sub ((measurable_pi_apply 3).comp measurable_fst.snd)).sub_const _
      · simp only [lo, h0, h3, if_false]; exact measurable_const
  have mbox : MeasurableSet box := by
    simp only [box, setOf_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_le ((mlo i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)).inter
      (measurableSet_le ((measurable_pi_apply i).comp measurable_snd) (((mlo i).comp measurable_fst).add_const _))
  -- the sample lies in the box of its record
  have inbox (p : LiftedSource) : (rec p, v p) ∈ box := by
    intro i
    have X := (unitRep_spec (p.1.2 N)).1
    have Xn : timeInput N p.1 ∈ Icc (0:ℝ) 1 := ⟨X.1, X.2.le⟩
    have xpull := prefix_input_pullback bp.ne' N p.1
    have ypull := prefix_height_pullback hb hs h1 N p.1 (timeInput N p.1)
    have hb' := abs_le.1 (bound (timePhase b N p.1) _ Xn)
    have G := (unitRep_spec (p.2 i)).1
    have bi := bnd p.1 i
    fin_cases i
    · simp only [lo, wd, if_true, rec, liftedRecord, prefixGraphState, v, liftedPoint, Pi.sub_apply, liftedSample,
        Matrix.cons_val_zero]
      change prefixInputOrigin b N p.1 - gridOrigin4 p 0 ≤ timeInput 0 p.1 - gridOrigin4 p 0 ∧
        timeInput 0 p.1 - gridOrigin4 p 0 ≤ prefixInputOrigin b N p.1 - gridOrigin4 p 0 + β
      rw [xpull]
      constructor
      · nlinarith [mul_nonneg βp.le Xn.1]
      · nlinarith [mul_le_of_le_one_right βp.le Xn.2]
    · simp only [lo, wd, show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 3 by decide, if_false]
      change -(Rb+1) ≤ liftedSample b lam c p.1 1 - unitRep (p.2 1) ∧
        liftedSample b lam c p.1 1 - unitRep (p.2 1) ≤ -(Rb+1) + (2*Rb+1)
      have := abs_le.1 (bnd p.1 1)
      have G1 := (unitRep_spec (p.2 1)).1
      constructor <;> linarith [G1.1, G1.2]
    · simp only [lo, wd, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 3 by decide, if_false]
      change -(Rb+1) ≤ liftedSample b lam c p.1 2 - unitRep (p.2 2) ∧
        liftedSample b lam c p.1 2 - unitRep (p.2 2) ≤ -(Rb+1) + (2*Rb+1)
      have := abs_le.1 (bnd p.1 2)
      have G2 := (unitRep_spec (p.2 2)).1
      constructor <;> linarith [G2.1, G2.2]
    · simp only [lo, wd, show (3 : Fin 4) ≠ 0 by decide, if_true, if_false]
      have hy : sampledHeight b lam p.1 = prefixHeightOrigin b lam N (timePhase b N p.1) (prefixInputOrigin b N p.1) +
          lam^N * torusHeight b lam (timePhase b N p.1) (timeInput N p.1) := by
        change torusHeight b lam (timePhase b 0 p.1) (timeInput 0 p.1) = _
        rw [xpull]; exact ypull
      change prefixHeightOrigin b lam N (timePhase b N p.1) (prefixInputOrigin b N p.1) - gridOrigin4 p 3 - lam^N*RF ≤
          sampledHeight b lam p.1 - gridOrigin4 p 3 ∧
        sampledHeight b lam p.1 - gridOrigin4 p 3 ≤
          prefixHeightOrigin b lam N (timePhase b N p.1) (prefixInputOrigin b N p.1) - gridOrigin4 p 3 - lam^N*RF + 2*lam^N*RF
      rw [hy]
      have lN : 0 ≤ lam^N := pow_nonneg lp.le N
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb'.1 lN, mul_le_mul_of_nonneg_left hb'.2 lN]
  -- cell labels of a box
  let rangeI (r : (ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState) (i : Fin 4) : Finset ℤ :=
    Finset.Icc ⌊(2:ℝ)^J * lo r i⌋ ⌊(2:ℝ)^J * lo r i + (2:ℝ)^J * wd i⌋
  let A (r : (ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState) := Fintype.piFinset (rangeI r)
  have cellIn (r) (y : Fin 4 → ℝ) (hy : (r, y) ∈ box) : translatedCell 0 y J ∈ A r := by
    apply Fintype.mem_piFinset.2; intro i
    obtain ⟨l1, l2⟩ := hy i
    have zp : (0:ℝ) ≤ 2^J := by positivity
    change ⌊(2:ℝ)^J * (y i - 0)⌋ ∈ _
    rw [sub_zero]
    exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_left l1 zp),
      Int.floor_le_floor (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left l2 zp)⟩
  have wdp (i : Fin 4) : 0 ≤ wd i := by
    simp only [wd]; split_ifs
    · exact βp.le
    · positivity
    · positivity
  have cardA (r) : ((A r).card : ℝ) ≤ ((2:ℝ)^J * β + 2) * ((2:ℝ)^J * C + 2)^3 := by
    simp only [A, Fintype.card_piFinset, Fin.prod_univ_four, Nat.cast_mul]
    have c (i : Fin 4) : ((rangeI r i).card : ℝ) ≤ (2:ℝ)^J * wd i + 2 :=
      card_Icc_floor_le (mul_nonneg (by positivity) (wdp i))
    have w1 : wd 1 ≤ C := by
      simp only [wd, C, show (1:Fin 4) ≠ 0 by decide, show (1:Fin 4) ≠ 3 by decide, if_false]; linarith
    have w2 : wd 2 ≤ C := by
      simp only [wd, C, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 3 by decide, if_false]; linarith
    have w3 : wd 3 ≤ C := by
      simp only [wd, C, show (3 : Fin 4) ≠ 0 by decide, if_false, if_true]
      have : lam^N ≤ 1 := pow_le_one₀ lp.le h1.le
      have : 2 * lam^N * RF ≤ 2 * RF := by
        have := mul_le_mul_of_nonneg_right this RFp.le; linarith
      linarith
    have w0 : wd 0 = β := by simp [wd]
    have z2 : (0:ℝ) ≤ 2^J := by positivity
    have e1 : (2:ℝ)^J * wd 1 + 2 ≤ (2:ℝ)^J * C + 2 := by linarith [mul_le_mul_of_nonneg_left w1 z2]
    have e2 : (2:ℝ)^J * wd 2 + 2 ≤ (2:ℝ)^J * C + 2 := by linarith [mul_le_mul_of_nonneg_left w2 z2]
    have e3 : (2:ℝ)^J * wd 3 + 2 ≤ (2:ℝ)^J * C + 2 := by linarith [mul_le_mul_of_nonneg_left w3 z2]
    have c0 : ((rangeI r 0).card : ℝ) ≤ (2:ℝ)^J * β + 2 := by have := c 0; rwa [w0] at this
    have n0 : (0:ℝ) ≤ (rangeI r 0).card := Nat.cast_nonneg _
    have n1 : (0:ℝ) ≤ (rangeI r 1).card := Nat.cast_nonneg _
    have n2 : (0:ℝ) ≤ (rangeI r 2).card := Nat.cast_nonneg _
    have n3 : (0:ℝ) ≤ (rangeI r 3).card := Nat.cast_nonneg _
    calc ((rangeI r 0).card : ℝ) * (rangeI r 1).card * (rangeI r 2).card * (rangeI r 3).card
        ≤ ((2:ℝ)^J * β + 2) * ((2:ℝ)^J * C + 2) * ((2:ℝ)^J * C + 2) * ((2:ℝ)^J * C + 2) := by
          have q0 : (0:ℝ) ≤ (2:ℝ)^J * C + 2 := by positivity
          have q1 : (0:ℝ) ≤ (2:ℝ)^J * β + 2 := by positivity
          exact mul_le_mul (mul_le_mul (mul_le_mul c0 ((c 1).trans e1) n1 q1) ((c 2).trans e2) n2
            (mul_nonneg q1 q0)) ((c 3).trans e3) n3 (mul_nonneg (mul_nonneg q1 q0) q0)
      _ = _ := by ring
  -- integrability and the entropy identity with a global range
  obtain ⟨Rb', -, bnd'⟩ := liftedSample_coord_bound hb hs h1 hc
  let Acell := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (⌊(2:ℝ)^J * (-(Rb'+2))⌋) (⌊(2:ℝ)^J * (Rb'+2)⌋))
  have rangeL : ∀ᵐ p ∂P, translatedCell 0 (v p) J ∈ Acell := Eventually.of_forall fun p => by
    apply Fintype.mem_piFinset.2; intro i
    have zp : (0:ℝ) ≤ 2^J := by positivity
    have bi : |v p i| ≤ Rb' + 2 := by
      have G0 := (unitRep_spec (p.2 i)).1
      change |liftedSample b lam c p.1 i - unitRep (p.2 i)| ≤ Rb' + 2
      have := abs_sub (liftedSample b lam c p.1 i) (unitRep (p.2 i))
      rw [abs_of_nonneg G0.1] at this
      linarith [G0.2, bnd' p.1 i]
    change ⌊(2:ℝ)^J * (v p i - 0)⌋ ∈ _
    rw [sub_zero]
    exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (v p i)]) zp),
      Int.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (v p i)]) zp)⟩
  obtain ⟨iI, iE, eqI⟩ := finite_conditional_information P mrec mv cellLab Acell rangeL
  have eqI' : (∫ p, I p ∂P) = ∫ p, observationEntropy (condDistrib v rec P (rec p)) (fun y => translatedCell 0 y J) ∂P := by
    rw [← eqI]; rfl
  rw [eqI']
  have Kp : 0 < ((2:ℝ)^J * β + 2) * ((2:ℝ)^J * C + 2)^3 := by positivity
  have each : ∀ᵐ p ∂P, observationEntropy (condDistrib v rec P (rec p)) (fun y => translatedCell 0 y J) ≤
      Real.log (((2:ℝ)^J * β + 2) * ((2:ℝ)^J * C + 2)^3) := by
    filter_upwards [condDistrib_ae_mem P mrec mv mbox (Eventually.of_forall inbox)] with p hp
    have hs' : ∀ᵐ y ∂condDistrib v rec P (rec p), translatedCell 0 y J ∈ A (rec p) :=
      hp.mono fun y hy => cellIn _ _ hy
    refine (observationEntropy_le_log_card _ cellLab _ hs').trans ?_
    have pos : (0:ℝ) < (A (rec p)).card := by
      obtain ⟨y, hy⟩ := hs'.exists
      exact_mod_cast Finset.card_pos.2 ⟨_, hy⟩
    exact Real.log_le_log pos (cardA _)
  calc (∫ p, observationEntropy (condDistrib v rec P (rec p)) (fun y => translatedCell 0 y J) ∂P)
      ≤ ∫ _p, Real.log (((2:ℝ)^J * β + 2) * ((2:ℝ)^J * C + 2)^3) ∂P :=
        integral_mono_ae iE (integrable_const _) each
    _ = _ := by simp

/-- **Uniform horizontal rate over the grid.** -/
theorem lifted_fine_rate {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let r (n : ℕ) := ((2:ℝ)⁻¹)^(n+n*n) / (b⁻¹)^(N n)
    let H (n : ℕ) (g : Fin 4 → PhaseCircle) := ∫ z, scalarGridEntropy (parentKernel (parentObservation b (N n) z))
      ((unitRep (g 0) - prefixInputOrigin b (N n) z) / (b⁻¹)^(N n)) (r n) ∂intervalSourceLaw (η : Measure PhaseSpace)
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ g, (1 - δ) * (-Real.log (r n)) ≤ H n g := by
  classical
  intro N r H δ hδ
  have bp := zero_lt_one.trans hb
  have rp (n : ℕ) : 0 < r n := div_pos (pow_pos (by norm_num) _) (pow_pos (inv_pos.2 bp) _)
  have rform (n : ℕ) : r n = ((2:ℝ)⁻¹)^(n*n) * (((2:ℝ)⁻¹)^n * b^(N n)) := by
    simp only [r, pow_add, inv_pow, div_eq_mul_inv, inv_inv]; ring
  have r1 (n : ℕ) : r n ≤ 1 := by
    rw [rform]
    exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      (matched_grid_meshes hb hs n).2.2
  have square : Tendsto (fun n : ℕ => n*n) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id; intro n
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    · simpa using Nat.mul_le_mul_left n (show 1≤n from h)
  have tiny : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (rp n).le) (fun n => (show r n ≤ ((2:ℝ)⁻¹)^(n*n) from by
      rw [rform]; exact mul_le_of_le_one_right (by positivity) (matched_grid_meshes hb hs n).2.2))
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp square
  let ok (n : ℕ) (g : Fin 4 → PhaseCircle) := (1 - δ) * (-Real.log (r n)) ≤ H n g
  let pick (n : ℕ) : Fin 4 → PhaseCircle := if h : ∃ g, ¬ok n g then h.choose else fun _ => 0
  let a (n : ℕ) (z : IntervalSource) := (unitRep (pick n 0) - prefixInputOrigin b (N n) z) / (b⁻¹)^(N n)
  have ma (n : ℕ) : Measurable (a n) :=
    (measurable_const.sub ((prefixInputOrigin_wholePast b (N n)).mono (wholePast_le b (N n)) le_rfl)).div_const _
  have rate := terminal_input_entropy_rate hb η stat erg N a ma r (fun n => ⟨rp n, r1 n⟩) tiny
  have lpos : ∀ᶠ n in atTop, 0 < -Real.log (r n) := by
    filter_upwards [tiny.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
    exact neg_pos.2 (Real.log_neg (rp n) hn)
  filter_upwards [rate.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith)), lpos] with n hn hl
  have good : ok n (pick n) := by
    change (1 - δ) * (-Real.log (r n)) ≤ ∫ z, scalarGridEntropy (parentKernel (parentObservation b (N n) z))
      (a n z) (r n) ∂intervalSourceLaw (η : Measure PhaseSpace)
    have := (lt_div_iff₀ hl).1 hn
    linarith
  intro g
  by_contra bad
  have hex : ∃ x, ¬ok n x := ⟨g, bad⟩
  have hbad : ¬ok n (pick n) := by simpa only [pick, dif_pos hex] using hex.choose_spec
  exact hbad good

set_option maxHeartbeats 1600000 in
/-- **A CP limit of the lifted windows with mean entropy at least one bit.** -/
theorem lifted_cp_entropy_ge_one_bit {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let len (n : ℕ) := n*n-1
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 4)
    let M := (windowDepthLaw len).prod P
    let s (p : LiftedSource) := parentObservation b 0 p.1
    let o (p : LiftedSource) : Fin 4 → ℝ := fun i => unitRep (p.2 i)
    let u (p : LiftedSource) := liftedSample b lam c p.1
    let ws (n : ℕ) (p : LiftedSource) := prefixGraphState b (N n) p.1
    let mark (p : LiftedSource) : LiftedMark := ((s p, o p), u p)
    let z := mark ∘ Prod.snd
    let Y n := sampledWindowPair P len s o u (ws n) n
    ∃ (k : ℕ → ℕ) (Q : Kernel _ (HPair 3)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M z Y k Q ∧
      (∀ᵐ q ∂M.map z, DyadicCP (Q q) ∧ ∀ᵐ p ∂Q q, p.2 ∉ rationalCubeFaces 4 ∧ p.1.val (rationalCubeFaces 4)=0) ∧
      Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.2.1 ∂(M.map z ⊗ₘ Q) := by
  classical
  intro N len P₀ P M s o u ws mark z Y
  have bp := zero_lt_one.trans hb
  have grow : Tendsto len atTop atTop := by
    apply (tendsto_sub_atTop_nat 1).comp
    apply tendsto_atTop_mono _ tendsto_id; intro n
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    · simpa using Nat.mul_le_mul_left n (show 1≤n from h)
  have mw (n : ℕ) : Measurable (fun p : LiftedSource => prefixGraphState b (N n) p.1) :=
    (((measurable_parentObservation b (N n)).prodMk ((prefixInputOrigin_wholePast b (N n)).mono
      (wholePast_le b (N n)) le_rfl))).comp measurable_fst
  have good : MeasurableSet {p : ℝ × ℝ | 0≤p.1 ∧ p.1<p.2 ∧ p.2≤1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  letI : StandardBorelSpace PositiveInterval := good.standardBorel
  letI : StandardBorelSpace ParentObservation :=
    @StandardBorelSpace.prod (PhaseSpace × ℝ) _ PositiveInterval _
      (@StandardBorelSpace.prod PhaseSpace _ ℝ _ inferInstance inferInstance) inferInstance
  obtain ⟨k,Q,mk,mQ,lim,prop,conv⟩ := conditional_cp_endpoint_entropy P₀
    (measurable_parentObservation b 0) (measurable_liftedSample hb hs h1 hc) len grow mw
  refine ⟨k,Q,mk,mQ,lim,prop,?_⟩
  let I (n j : ℕ) := prefixCellInformation P (liftedRecord b (N n)) 0 (liftedPoint b lam c) j
  let E (n : ℕ) := ((len n+1:ℕ):ℝ)⁻¹ * ∫ p, I n (n+(len n+1)) p - I n n p ∂P
  change Tendsto (E ∘ k) atTop (𝓝 (∫ p, dyadicEntropy 1 p.2.1 ∂(M.map z ⊗ₘ Q))) at conv
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C, C0, coarse⟩ := lifted_coarse_information (c := c) hb hs h1 hc η
  set C' := Real.log (b + 2) + 3 * Real.log (C + 2)
  have coarse' (n : ℕ) : ∫ p, I n n p ∂P ≤ (n:ℝ) * (3 * Real.log 2) + C' := by
    refine (coarse (N n) n).trans ?_
    have z2 : (0:ℝ) < 2^n := by positivity
    have w0 : (2:ℝ)^n * (b⁻¹)^(N n) ≤ b := by
      have := (matched_grid_meshes hb hs n).1
      have e : (2:ℝ)^n * (b⁻¹)^(N n) = (((2:ℝ)⁻¹)^n * b^(N n))⁻¹ := by
        simp [inv_pow, mul_comm]
      rw [e]; exact this
    have hβ : 0 < (b⁻¹)^(N n) := pow_pos (inv_pos.2 bp) _
    have f1 : (2:ℝ)^n * (b⁻¹)^(N n) + 2 ≤ b + 2 := by linarith
    have one : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have f2 : (2:ℝ)^n * C + 2 ≤ (2:ℝ)^n * (C + 2) := by nlinarith
    have pos1 : 0 < (2:ℝ)^n * (b⁻¹)^(N n) + 2 := by positivity
    have pos2 : 0 < (2:ℝ)^n * C + 2 := by positivity
    have mono : ((2:ℝ)^n * (b⁻¹)^(N n) + 2) * ((2:ℝ)^n * C + 2)^3 ≤ (b + 2) * ((2:ℝ)^n * (C + 2))^3 :=
      mul_le_mul f1 (pow_le_pow_left₀ pos2.le f2 3) (by positivity) (by linarith)
    refine (Real.log_le_log (by positivity) mono).trans_eq ?_
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    simp only [C']; push_cast; ring
  have fineR := lifted_fine_rate hb hs η stat erg
  have C'0 : 0 ≤ C' := by
    have : 0 ≤ Real.log (b+2) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (C+2) := Real.log_nonneg (by linarith)
    simp only [C']; linarith
  have lower (q : ℝ) (q0 : 0 < q) (hq : q < Real.log 2) : ∀ᶠ n in atTop, q ≤ E n := by
    set δ := (Real.log 2 - q) / (2 * Real.log 2)
    have δp : 0 < δ := div_pos (by linarith) (by positivity)
    have δh : δ ≤ 1/2 := by
      simp only [δ]; rw [div_le_iff₀ (by positivity)]; linarith
    have err : Tendsto (fun n : ℕ => (3 * Real.log 2 + C') / (n:ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
    filter_upwards [fineR δ δp, err.eventually_lt_const (show (0:ℝ) < (Real.log 2 - q)/2 by linarith),
      eventually_ge_atTop 1] with n hn he hn1
    have npos : (0:ℝ) < n := by exact_mod_cast hn1
    have nn : len n + 1 = n * n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp hn1) (Nat.one_le_iff_ne_zero.mp hn1)))
    obtain ⟨iF, iG, fine⟩ := lifted_fine_information (c := c) hb hs h1 hc η stat (N n) (n + n*n)
    obtain ⟨iC, -, -⟩ := lifted_fine_information (c := c) hb hs h1 hc η stat (N n) n
    -- the grid average of the fine horizontal entropies
    set r := ((2:ℝ)⁻¹)^(n+n*n) / (b⁻¹)^(N n)
    have rle : r ≤ ((2:ℝ)⁻¹)^(n*n) := by
      have e : r = ((2:ℝ)⁻¹)^(n*n) * (((2:ℝ)⁻¹)^n * b^(N n)) := by
        simp only [r, pow_add, inv_pow, div_eq_mul_inv, inv_inv]; ring
      rw [e]; exact mul_le_of_le_one_right (by positivity) (matched_grid_meshes hb hs n).2.2
    have rp : 0 < r := div_pos (pow_pos (by norm_num) _) (pow_pos (inv_pos.2 bp) _)
    have logr : (n:ℝ)^2 * Real.log 2 ≤ -Real.log r := by
      have := Real.log_le_log rp rle
      rw [Real.log_pow, Real.log_inv] at this
      push_cast at this; nlinarith
    set G := fun p : LiftedSource => scalarGridEntropy (parentKernel (parentObservation b (N n) p.1))
      ((gridOrigin4 p 0 - prefixInputOrigin b (N n) p.1) / (b⁻¹)^(N n)) r
    have avg : (1 - δ) * (-Real.log r) ≤ ∫ p, G p ∂P := by
      rw [integral_prod_symm G iG]
      calc (1 - δ) * (-Real.log r) = ∫ _g, (1 - δ) * (-Real.log r) ∂(gridShiftLaw 4) := by simp
        _ ≤ ∫ g, ∫ x, G (x, g) ∂P₀ ∂(gridShiftLaw 4) :=
          integral_mono (integrable_const _) iG.integral_prod_right (fun g => hn g)
    -- assemble
    change q ≤ ((len n+1:ℕ):ℝ)⁻¹ * ∫ p, I n (n+(len n+1)) p - I n n p ∂P
    have sub : ∫ p, I n (n + n*n) p - I n n p ∂P = ∫ p, I n (n + n*n) p ∂P - ∫ p, I n n p ∂P :=
      integral_sub iF iC
    rw [nn, sub]
    push_cast
    have fineB : (n:ℝ)^2 * ((1 - δ) * Real.log 2) ≤ ∫ p, I n (n + n*n) p ∂P := by
      have h1' : (1 - δ) * ((n:ℝ)^2 * Real.log 2) ≤ (1 - δ) * (-Real.log r) :=
        mul_le_mul_of_nonneg_left logr (by linarith)
      have := (h1'.trans avg).trans fine
      linarith
    have cB := coarse' n
    have n2 : (0:ℝ) < (n:ℝ) * n := by positivity
    rw [← div_eq_inv_mul, le_div_iff₀ n2]
    have key : (1 - δ) * Real.log 2 = (Real.log 2 + q) / 2 := by
      simp only [δ]; field_simp; ring
    have he' : (3 * Real.log 2) * n + C' < ((Real.log 2 - q)/2) * ((n:ℝ) * n) := by
      have h2 := (div_lt_iff₀ npos).1 he
      have h3 : C' ≤ C' * n := le_mul_of_one_le_right C'0 (by exact_mod_cast hn1)
      have h5 := mul_lt_mul_of_pos_right h2 npos
      calc 3 * Real.log 2 * n + C' ≤ 3 * Real.log 2 * n + C' * n := by linarith
        _ = (3 * Real.log 2 + C') * n := by ring
        _ < (Real.log 2 - q) / 2 * n * n := h5
        _ = _ := by ring
    have fineB' : (n:ℝ) * n * ((Real.log 2 + q) / 2) ≤ ∫ p, I n (n + n*n) p ∂P := by
      rw [← key]; nlinarith
    have e1 : (n:ℝ) * n * ((Real.log 2 + q) / 2) - (Real.log 2 - q) / 2 * ((n:ℝ) * n) = q * ((n:ℝ) * n) := by ring
    have e2 : (n:ℝ) * (3 * Real.log 2) = 3 * Real.log 2 * n := by ring
    refine le_trans ?_ (sub_le_sub fineB' cB)
    rw [e2]
    linarith
  apply le_of_not_gt
  intro lt
  obtain ⟨q,hq₁,hq₂⟩ := exists_between (max_lt lt l2)
  exact (not_le_of_gt ((le_max_left _ _).trans_lt hq₁))
    (ge_of_tendsto conv (mk.tendsto_atTop.eventually (lower q ((le_max_right _ _).trans_lt hq₁) hq₂)))

end Takagi
