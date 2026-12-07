import Takagi.ColumnSlices
import Takagi.ComponentDeficit

/-! # Column-conditioned row information along cell windows

For the normalized conditional law in a dyadic cell of depth `k`, the
information of the realized row of relative depth `l` given the realized
column of relative depth `m` is computed from the original conditional
law, through the rectangles of depths `k+m` horizontally and `k+l` or `k`
vertically. Removing part of the conditioning state costs at most `1/L` in
the mean deficit. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Labels of the rectangle of depth `k+m` horizontally and `k+l` vertically. -/
def rectLabel (k m l : ℕ) (z : Fin 2 → ℝ) : ℤ × ℤ := (⌊(2:ℝ) ^ (k + m) * z 0⌋, ⌊(2:ℝ) ^ (k + l) * z 1⌋)

theorem measurable_rectLabel (k m l : ℕ) : Measurable (rectLabel k m l) :=
  (Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply 0))).prodMk
    (Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply 1)))

private theorem floor_scaled'' (x : ℝ) {q : ℤ} (hq : 0 < q) : ⌊x * q⌋ / q = ⌊x⌋ := by
  apply le_antisymm
  · apply Int.le_of_lt_add_one
    rw [Int.ediv_lt_iff_lt_mul hq, Int.floor_lt]
    push_cast
    exact mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) (by exact_mod_cast hq)
  · rw [Int.le_ediv_iff_mul_le hq, Int.le_floor, Int.cast_mul]
    exact mul_le_mul_of_nonneg_right (Int.floor_le _) (by exact_mod_cast hq.le)

/-- Refining a coordinate label below a coarse cell. -/
theorem refine_coordinate (w w' : ℝ) (k m : ℕ) :
    (⌊(2:ℝ) ^ k * w⌋ = ⌊(2:ℝ) ^ k * w'⌋ ∧
      ⌊(2:ℝ) ^ m * Int.fract ((2:ℝ) ^ k * w)⌋ = ⌊(2:ℝ) ^ m * Int.fract ((2:ℝ) ^ k * w')⌋) ↔
      ⌊(2:ℝ) ^ (k + m) * w⌋ = ⌊(2:ℝ) ^ (k + m) * w'⌋ := by
  have split (v : ℝ) : ⌊(2:ℝ) ^ (k + m) * v⌋ = ⌊(2:ℝ) ^ m * Int.fract ((2:ℝ) ^ k * v)⌋ + 2 ^ m * ⌊(2:ℝ) ^ k * v⌋ := by
    have e : (2:ℝ) ^ (k + m) * v = (2:ℝ) ^ m * Int.fract ((2:ℝ) ^ k * v) + ((2 ^ m * ⌊(2:ℝ) ^ k * v⌋ : ℤ) : ℝ) := by
      push_cast; rw [← mul_add, Int.fract_add_floor, pow_add]; ring
    rw [e, Int.floor_add_intCast]
  have par (v : ℝ) : ⌊(2:ℝ) ^ (k + m) * v⌋ / 2 ^ m = ⌊(2:ℝ) ^ k * v⌋ := by
    have := floor_scaled'' ((2:ℝ) ^ k * v) (q := 2 ^ m) (by positivity)
    rw [← this]; congr 2; push_cast; ring
  constructor
  · rintro ⟨h1, h2⟩; rw [split, split, h1, h2]
  · intro h
    have c : ⌊(2:ℝ) ^ k * w⌋ = ⌊(2:ℝ) ^ k * w'⌋ := by rw [← par w, ← par w', h]
    refine ⟨c, ?_⟩
    rw [split, split, c] at h
    linarith

/-- The pulled-back column and row of the normalized point are the rectangles. -/
theorem window_rect_preimage (k m l : ℕ) (u : Fin 2 → ℝ) :
    (fun z => translatedCell 0 z k) ⁻¹' {translatedCell 0 u k} ∩
      (fun z => translatedCellPoint 0 z k) ⁻¹' (cubeColumn m (translatedCellPoint 0 u k) ∩ cubeRow l (translatedCellPoint 0 u k)) =
      rectLabel k m l ⁻¹' {rectLabel k m l u} := by
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, cubeColumn, cubeRow, dyadicCell, dyadicLabel, cubeX, cubeY,
    translatedCellPoint, rectLabel, Prod.mk.injEq, Pi.zero_apply, sub_zero]
  constructor
  · rintro ⟨hc, hx, hy⟩
    have c0 := congrFun hc 0
    have c1 := congrFun hc 1
    simp only [translatedCell, Pi.zero_apply, sub_zero] at c0 c1
    exact ⟨(refine_coordinate _ _ k m).1 ⟨c0, hx⟩, (refine_coordinate _ _ k l).1 ⟨c1, hy⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨c0, hx'⟩ := (refine_coordinate _ _ k m).2 hx
    obtain ⟨c1, hy'⟩ := (refine_coordinate _ _ k l).2 hy
    refine ⟨funext fun i => ?_, hx', hy'⟩
    fin_cases i
    · simpa [translatedCell] using c0
    · simpa [translatedCell] using c1

theorem window_column_preimage (k m : ℕ) (u : Fin 2 → ℝ) :
    (fun z => translatedCell 0 z k) ⁻¹' {translatedCell 0 u k} ∩
      (fun z => translatedCellPoint 0 z k) ⁻¹' cubeColumn m (translatedCellPoint 0 u k) =
      rectLabel k m 0 ⁻¹' {rectLabel k m 0 u} := by
  have h := window_rect_preimage k m 0 u
  have row : ∀ z, translatedCellPoint 0 z k ∈ cubeRow 0 (translatedCellPoint 0 u k) ↔
      ⌊Int.fract ((2:ℝ) ^ k * z 1)⌋ = ⌊Int.fract ((2:ℝ) ^ k * u 1)⌋ := by
    intro z
    simp [cubeRow, dyadicCell, dyadicLabel, cubeY, translatedCellPoint]
  have triv : ∀ z : Fin 2 → ℝ, ⌊Int.fract ((2:ℝ) ^ k * z 1)⌋ = 0 :=
    fun z => Int.floor_eq_zero_iff.2 ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [← h]
  ext z
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, b, (row z).2 (by rw [triv, triv])⟩
  · rintro ⟨a, b, _⟩; exact ⟨a, b⟩


/-- Column-conditioned row information of a cell window in terms of the
original conditional law. -/
theorem window_columnSliceInfo {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s) {v : Ω → Fin 2 → ℝ}
    (mv : Measurable v) (k m l : ℕ) :
    ∀ᵐ x ∂μ, columnSliceInfo m l (cellWindowPair μ s (fun _ => 0) v k x) =
      -Real.log ((condDistrib v s μ (s x)).real (rectLabel k m l ⁻¹' {rectLabel k m l (v x)}) /
        (condDistrib v s μ (s x)).real (rectLabel k m 0 ⁻¹' {rectLabel k m 0 (v x)})) := by
  filter_upwards [normalized_prefix_cell_law μ ms mv 0 k] with x hx
  obtain ⟨pos, law⟩ := hx
  set η := condDistrib v s μ (s x)
  set D := (fun z => translatedCell 0 z k) ⁻¹' {translatedCell 0 (v x) k}
  have mp : Measurable (fun z : Fin 2 → ℝ => translatedCellPoint 0 z k) :=
    (translated_cell_measurable (a := fun _ : Fin 2 → ℝ => 0) (u := id) measurable_const measurable_id k).2
  have mcol : MeasurableSet (cubeColumn m (translatedCellPoint 0 (v x) k)) :=
    measurable_cubeX (measurableSet_dyadicCell _ _)
  have mrow : MeasurableSet (cubeRow l (translatedCellPoint 0 (v x) k)) :=
    measurable_cubeY (measurableSet_dyadicCell _ _)
  have Yval : (cellWindowPair μ s (fun _ => 0) v k x).1.val = (η D)⁻¹ • (η.restrict D).map (fun z => translatedCellPoint 0 z k) :=
    law
  have Ypt : (cellWindowPair μ s (fun _ => 0) v k x).2 = translatedCellPoint 0 (v x) k := rfl
  have mass (U : Set (ObservationCube 2)) (hU : MeasurableSet U) :
      (cellWindowPair μ s (fun _ => 0) v k x).1.val U = (η D)⁻¹ * η (D ∩ (fun z => translatedCellPoint 0 z k) ⁻¹' U) := by
    rw [Yval, Measure.smul_apply, Measure.map_apply mp hU, Measure.restrict_apply (mp hU), smul_eq_mul, inter_comm]
  have c1 : ((η D)⁻¹).toReal ≠ 0 := (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    (ENNReal.inv_ne_top.2 pos)).ne'
  unfold columnSliceInfo
  rw [Ypt, measureReal_def, measureReal_def, mass _ (mcol.inter mrow), mass _ mcol, window_rect_preimage,
    window_column_preimage, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_left _ _ c1]
  rfl

/-- Conditioning further on the column label of the point. -/
theorem condDistrib_rect_ratio {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ : Ω → U} (mσ : Measurable σ) {v : Ω → Fin 2 → ℝ}
    (mv : Measurable v) (k m l : ℕ) :
    ∀ᵐ x ∂μ, (condDistrib (fun y => rectLabel k m l (v y)) (fun y => (σ y, rectLabel k m 0 (v y))) μ
        (σ x, rectLabel k m 0 (v x))).real {rectLabel k m l (v x)} =
      (condDistrib v σ μ (σ x)).real (rectLabel k m l ⁻¹' {rectLabel k m l (v x)}) /
        (condDistrib v σ μ (σ x)).real (rectLabel k m 0 ⁻¹' {rectLabel k m 0 (v x)}) := by
  filter_upwards [conditional_law_refine_cell μ mσ mv (measurable_rectLabel k m 0) (measurable_rectLabel k m l)] with x hx
  obtain ⟨pos, law⟩ := hx
  change (condDistrib (rectLabel k m l ∘ v) (fun y => (σ y, rectLabel k m 0 (v y))) μ (σ x, rectLabel k m 0 (v x))).real
    {rectLabel k m l (v x)} = _
  rw [law, measureReal_def, Measure.smul_apply, Measure.map_apply (measurable_rectLabel k m l) (measurableSet_singleton _),
    Measure.restrict_apply (measurable_rectLabel k m l (measurableSet_singleton _)), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, measureReal_def, measureReal_def, inv_mul_eq_div]
  have hset : rectLabel k m l ⁻¹' {rectLabel k m l (v x)} ∩ rectLabel k m 0 ⁻¹' {rectLabel k m 0 (v x)} =
      rectLabel k m l ⁻¹' {rectLabel k m l (v x)} := by
    apply inter_eq_left.2
    intro z hz
    simp only [mem_preimage, mem_singleton_iff, rectLabel, Prod.mk.injEq] at hz ⊢
    refine ⟨hz.1, ?_⟩
    have := ((refine_coordinate (z 1) (v x 1) k l).2 hz.2).1
    simpa using this
  rw [hset]

/-- The realized value of a countable label has positive conditional probability. -/
theorem ae_condDistrib_label_pos {Ω U J : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] [Nonempty J] [StandardBorelSpace J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ : Ω → U} (mσ : Measurable σ) {j : Ω → J} (mj : Measurable j) :
    ∀ᵐ x ∂μ, condDistrib j σ μ (σ x) {j x} ≠ 0 := by
  have mset : MeasurableSet {z : U × J | condDistrib j σ μ z.1 {z.2} ≠ 0} :=
    (measurable_from_prod_countable fun i => (condDistrib j σ μ).measurable_coe (measurableSet_singleton i))
      (measurableSet_singleton 0).compl
  have H : ∀ᵐ z ∂(μ.map σ ⊗ₘ condDistrib j σ μ), condDistrib j σ μ z.1 {z.2} ≠ 0 := by
    apply Measure.ae_compProd_of_ae_ae mset
    apply Eventually.of_forall; intro a
    have null : condDistrib j σ μ a (⋃ i ∈ {i : J | condDistrib j σ μ a {i} = 0}, {i}) = 0 :=
      (measure_biUnion_null_iff (to_countable _)).2 fun i hi => hi
    filter_upwards [measure_zero_iff_ae_nmem.1 null] with i hi h0
    exact hi (mem_biUnion (x := i) h0 rfl)
  rw [compProd_map_condDistrib mj.aemeasurable, ae_map_iff (mσ.prodMk mj).aemeasurable mset] at H
  exact H

/-- Removing part of the conditioning state costs at most `1/L` in the mean
column deficit. -/
theorem coarsen_column {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {h : Ω → T} {v : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (mh : Measurable h) (mv : Measurable v) {read : T → S} (mr : Measurable read)
    (recover : ∀ x, read (h x) = s x) (k m l : ℕ) {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) :
    (∫ x, max 0 (t - columnSliceInfo m l (cellWindowPair μ s (fun _ => 0) v k x) / L) ∂μ) ≤
      (∫ x, max 0 (t - columnSliceInfo m l (cellWindowPair μ h (fun _ => 0) v k x) / L) ∂μ) + 1 / L := by
  let col (x : Ω) := rectLabel k m 0 (v x)
  let j (x : Ω) := rectLabel k m l (v x)
  have mcol : Measurable col := (measurable_rectLabel k m 0).comp mv
  have mj : Measurable j := (measurable_rectLabel k m l).comp mv
  let fine (x : Ω) := (h x, col x)
  let coarse (x : Ω) := (s x, col x)
  have mfine : Measurable fine := mh.prodMk mcol
  have mcoarse : Measurable coarse := ms.prodMk mcol
  let R (p : T × (ℤ × ℤ)) := (read p.1, p.2)
  have mR : Measurable R := (mr.comp measurable_fst).prodMk measurable_snd
  have fr (x : Ω) : R (fine x) = coarse x := Prod.ext (recover x) rfl
  let κ := condDistrib j fine μ
  let q := (condDistrib j coarse μ).comap R mR
  have joint : μ.map (fun x => (fine x, j x)) = μ.map fine ⊗ₘ κ := (compProd_map_condDistrib mj.aemeasurable).symm
  -- the conditional probability of the fine label given the column label
  have posq : ∀ᵐ x ∂μ, q (fine x) {j x} ≠ 0 := by
    filter_upwards [ae_condDistrib_label_pos μ mcoarse mj] with x hx
    change condDistrib j coarse μ (R (fine x)) {j x} ≠ 0
    rw [fr]; exact hx
  have H := coarsened_information_deficit μ mfine mj κ q joint ((ae_condDistrib_label_pos μ mfine mj).and posq) hL ht
  have eqF : ∀ᵐ x ∂μ, columnSliceInfo m l (cellWindowPair μ h (fun _ => 0) v k x) = -Real.log ((κ (fine x)).real {j x}) := by
    filter_upwards [window_columnSliceInfo μ mh mv k m l, condDistrib_rect_ratio μ mh mv k m l] with x h1 h2
    rw [h1]; change _ = -Real.log ((condDistrib j (fun y => (h y, col y)) μ (h x, col x)).real {j x}); rw [h2]
  have eqC : ∀ᵐ x ∂μ, columnSliceInfo m l (cellWindowPair μ s (fun _ => 0) v k x) = -Real.log ((q (fine x)).real {j x}) := by
    filter_upwards [window_columnSliceInfo μ ms mv k m l, condDistrib_rect_ratio μ ms mv k m l] with x h1 h2
    rw [h1]
    change _ = -Real.log ((condDistrib j coarse μ (R (fine x))).real {j x})
    rw [fr]; change _ = -Real.log ((condDistrib j (fun y => (s y, col y)) μ (s x, col x)).real {j x}); rw [h2]
  calc (∫ x, max 0 (t - columnSliceInfo m l (cellWindowPair μ s (fun _ => 0) v k x) / L) ∂μ)
      = ∫ x, max 0 (t - (-Real.log ((q (fine x)).real {j x})) / L) ∂μ :=
        integral_congr_ae (eqC.mono fun x hx => by simp only [hx])
    _ ≤ (∫ x, max 0 (t - (-Real.log ((κ (fine x)).real {j x})) / L) ∂μ) + 1 / L := H
    _ = _ := by congr 1; exact integral_congr_ae (eqF.mono fun x hx => by simp only [hx])

end Takagi
