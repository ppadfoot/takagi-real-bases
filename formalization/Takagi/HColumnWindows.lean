import Takagi.ColumnLimit
import Takagi.HColumns

/-! # Horizontal columns along cell windows, in any dimension

The column-conditioned row information of a normalized cell window is read
from the original conditional law through boxes of depth `k+m` in the
horizontal coordinates and `k+l` in the vertical coordinate. Removing part of
the conditioning state costs at most `1/L` in the mean deficit. The deficit
is continuous at boundary-free adapted pairs, so window averages pass to the
marked limit. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

variable {a : ℕ}

/-- Labels of the box of depth `k+m` horizontally and `k+l` vertically. -/
def hRectLabel (k m l : ℕ) (z : Fin (a+1) → ℝ) : (Fin a → ℤ) × ℤ :=
  (fun i => ⌊(2:ℝ)^(k+m) * z i.castSucc⌋, ⌊(2:ℝ)^(k+l) * z (Fin.last a)⌋)

theorem measurable_hRectLabel (k m l : ℕ) : Measurable (hRectLabel (a := a) k m l) :=
  (measurable_pi_lambda _ fun i => Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply _))).prodMk
    (Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply _)))

theorem translatedCell_zero_apply {d : ℕ} (z : Fin d → ℝ) (k : ℕ) (i : Fin d) :
    translatedCell 0 z k i = ⌊(2:ℝ)^k * z i⌋ := by simp [translatedCell]

theorem translatedCellPoint_zero_apply {d : ℕ} (z : Fin d → ℝ) (k : ℕ) (i : Fin d) :
    (translatedCellPoint 0 z k i : ℝ) = Int.fract ((2:ℝ)^k * z i) := by simp [translatedCellPoint]

theorem mem_hCubeColumn_iff (m : ℕ) (v w : ObservationCube (a+1)) :
    w ∈ hCubeColumn m v ↔ ∀ i : Fin a, ⌊(2:ℝ)^m * (w i.castSucc : ℝ)⌋ = ⌊(2:ℝ)^m * (v i.castSucc : ℝ)⌋ := by
  simp only [hCubeColumn, hDyadicCell, hDyadicLabel, mem_preimage, mem_singleton_iff, funext_iff, cubeH, toH_apply,
    dyadicLabel]

theorem mem_hCubeRow_iff (l : ℕ) (v w : ObservationCube (a+1)) :
    w ∈ hCubeRow l v ↔ ⌊(2:ℝ)^l * (w (Fin.last a) : ℝ)⌋ = ⌊(2:ℝ)^l * (v (Fin.last a) : ℝ)⌋ := by
  simp only [hCubeRow, dyadicCell, dyadicLabel, mem_preimage, mem_singleton_iff, cubeV]

/-- The pulled-back column and row of the normalized point are the boxes. -/
theorem window_hRect_preimage (k m l : ℕ) (u : Fin (a+1) → ℝ) :
    (fun z => translatedCell 0 z k) ⁻¹' {translatedCell 0 u k} ∩
      (fun z => translatedCellPoint 0 z k) ⁻¹' (hCubeColumn m (translatedCellPoint 0 u k) ∩
        hCubeRow l (translatedCellPoint 0 u k)) =
      hRectLabel k m l ⁻¹' {hRectLabel k m l u} := by
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_hCubeColumn_iff, mem_hCubeRow_iff,
    translatedCellPoint_zero_apply, hRectLabel, Prod.mk.injEq, funext_iff, translatedCell_zero_apply]
  constructor
  · rintro ⟨hc, hx, hy⟩
    exact ⟨fun i => (refine_coordinate _ _ k m).1 ⟨hc i.castSucc, hx i⟩,
      (refine_coordinate _ _ k l).1 ⟨hc (Fin.last a), hy⟩⟩
  · rintro ⟨hx, hy⟩
    refine ⟨fun i => ?_, fun i => ((refine_coordinate _ _ k m).2 (hx i)).2, ((refine_coordinate _ _ k l).2 hy).2⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ((refine_coordinate _ _ k l).2 hy).1
    · exact ((refine_coordinate _ _ k m).2 (hx j)).1

theorem window_hColumn_preimage (k m : ℕ) (u : Fin (a+1) → ℝ) :
    (fun z => translatedCell 0 z k) ⁻¹' {translatedCell 0 u k} ∩
      (fun z => translatedCellPoint 0 z k) ⁻¹' hCubeColumn m (translatedCellPoint 0 u k) =
      hRectLabel k m 0 ⁻¹' {hRectLabel k m 0 u} := by
  rw [← window_hRect_preimage k m 0 u]
  have triv : ∀ z : Fin (a+1) → ℝ, ⌊(2:ℝ)^0 * Int.fract ((2:ℝ) ^ k * z (Fin.last a))⌋ = 0 :=
    fun z => Int.floor_eq_zero_iff.2 ⟨by simpa using Int.fract_nonneg _, by simpa using Int.fract_lt_one _⟩
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_hCubeRow_iff, translatedCellPoint_zero_apply]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, b, by rw [triv, triv]⟩
  · rintro ⟨a, b, _⟩; exact ⟨a, b⟩

/-- Column-conditioned row information of a cell window in terms of the
original conditional law. -/
theorem window_hColumnSliceInfo {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s) {v : Ω → Fin (a+1) → ℝ}
    (mv : Measurable v) (k m l : ℕ) :
    ∀ᵐ x ∂μ, hColumnSliceInfo m l (cellWindowPair μ s (fun _ => 0) v k x) =
      -Real.log ((condDistrib v s μ (s x)).real (hRectLabel k m l ⁻¹' {hRectLabel k m l (v x)}) /
        (condDistrib v s μ (s x)).real (hRectLabel k m 0 ⁻¹' {hRectLabel k m 0 (v x)})) := by
  filter_upwards [normalized_prefix_cell_law μ ms mv 0 k] with x hx
  obtain ⟨pos, law⟩ := hx
  set η := condDistrib v s μ (s x)
  set D := (fun z => translatedCell 0 z k) ⁻¹' {translatedCell 0 (v x) k}
  have mp : Measurable (fun z : Fin (a+1) → ℝ => translatedCellPoint 0 z k) :=
    (translated_cell_measurable (a := fun _ : Fin (a+1) → ℝ => 0) (u := id) measurable_const measurable_id k).2
  have mcol : MeasurableSet (hCubeColumn m (translatedCellPoint 0 (v x) k)) :=
    measurable_cubeH (measurableSet_hDyadicCell _ _)
  have mrow : MeasurableSet (hCubeRow l (translatedCellPoint 0 (v x) k)) :=
    measurable_cubeV (measurableSet_dyadicCell _ _)
  have Yval : (cellWindowPair μ s (fun _ => 0) v k x).1.val =
      (η D)⁻¹ • (η.restrict D).map (fun z => translatedCellPoint 0 z k) := law
  have Ypt : (cellWindowPair μ s (fun _ => 0) v k x).2 = translatedCellPoint 0 (v x) k := rfl
  have mass (U : Set (ObservationCube (a+1))) (hU : MeasurableSet U) :
      (cellWindowPair μ s (fun _ => 0) v k x).1.val U =
        (η D)⁻¹ * η (D ∩ (fun z => translatedCellPoint 0 z k) ⁻¹' U) := by
    rw [Yval, Measure.smul_apply, Measure.map_apply mp hU, Measure.restrict_apply (mp hU), smul_eq_mul, inter_comm]
  have c1 : ((η D)⁻¹).toReal ≠ 0 := (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    (ENNReal.inv_ne_top.2 pos)).ne'
  unfold hColumnSliceInfo
  rw [Ypt, measureReal_def, measureReal_def, mass _ (mcol.inter mrow), mass _ mcol, window_hRect_preimage,
    window_hColumn_preimage, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_left _ _ c1]
  rfl

theorem hRectLabel_coarse {k m l : ℕ} {z u : Fin (a+1) → ℝ} (h : hRectLabel k m l z = hRectLabel k m l u) :
    hRectLabel k m 0 z = hRectLabel k m 0 u := by
  simp only [hRectLabel, Prod.mk.injEq] at h ⊢
  refine ⟨h.1, ?_⟩
  have := ((refine_coordinate (z (Fin.last a)) (u (Fin.last a)) k l).2 h.2).1
  simpa using this

/-- Conditioning further on the column label of the point. -/
theorem condDistrib_hRect_ratio {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ : Ω → U} (mσ : Measurable σ) {v : Ω → Fin (a+1) → ℝ}
    (mv : Measurable v) (k m l : ℕ) :
    ∀ᵐ x ∂μ, (condDistrib (fun y => hRectLabel k m l (v y)) (fun y => (σ y, hRectLabel k m 0 (v y))) μ
        (σ x, hRectLabel k m 0 (v x))).real {hRectLabel k m l (v x)} =
      (condDistrib v σ μ (σ x)).real (hRectLabel k m l ⁻¹' {hRectLabel k m l (v x)}) /
        (condDistrib v σ μ (σ x)).real (hRectLabel k m 0 ⁻¹' {hRectLabel k m 0 (v x)}) := by
  filter_upwards [conditional_law_refine_cell μ mσ mv (measurable_hRectLabel k m 0) (measurable_hRectLabel k m l)]
    with x hx
  obtain ⟨pos, law⟩ := hx
  change (condDistrib (hRectLabel k m l ∘ v) (fun y => (σ y, hRectLabel k m 0 (v y))) μ
    (σ x, hRectLabel k m 0 (v x))).real {hRectLabel k m l (v x)} = _
  rw [law, measureReal_def, Measure.smul_apply, Measure.map_apply (measurable_hRectLabel k m l) (measurableSet_singleton _),
    Measure.restrict_apply (measurable_hRectLabel k m l (measurableSet_singleton _)), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, measureReal_def, measureReal_def, inv_mul_eq_div]
  have hset : hRectLabel k m l ⁻¹' {hRectLabel k m l (v x)} ∩ hRectLabel k m 0 ⁻¹' {hRectLabel k m 0 (v x)} =
      hRectLabel k m l ⁻¹' {hRectLabel k m l (v x)} :=
    inter_eq_left.2 fun z hz => hRectLabel_coarse (a := a) hz
  rw [hset]

/-- Removing part of the conditioning state costs at most `1/L` in the mean
column deficit. -/
theorem coarsen_hColumn {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {h : Ω → T} {v : Ω → Fin (a+1) → ℝ}
    (ms : Measurable s) (mh : Measurable h) (mv : Measurable v) {read : T → S} (mr : Measurable read)
    (recover : ∀ x, read (h x) = s x) (k m l : ℕ) {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) :
    (∫ x, max 0 (t - hColumnSliceInfo m l (cellWindowPair μ s (fun _ => 0) v k x) / L) ∂μ) ≤
      (∫ x, max 0 (t - hColumnSliceInfo m l (cellWindowPair μ h (fun _ => 0) v k x) / L) ∂μ) + 1 / L := by
  let col (x : Ω) := hRectLabel k m 0 (v x)
  let j (x : Ω) := hRectLabel k m l (v x)
  have mcol : Measurable col := (measurable_hRectLabel k m 0).comp mv
  have mj : Measurable j := (measurable_hRectLabel k m l).comp mv
  let fine (x : Ω) := (h x, col x)
  let coarse (x : Ω) := (s x, col x)
  have mfine : Measurable fine := mh.prodMk mcol
  have mcoarse : Measurable coarse := ms.prodMk mcol
  let R (p : T × ((Fin a → ℤ) × ℤ)) := (read p.1, p.2)
  have mR : Measurable R := (mr.comp measurable_fst).prodMk measurable_snd
  have fr (x : Ω) : R (fine x) = coarse x := Prod.ext (recover x) rfl
  let κ := condDistrib j fine μ
  let q := (condDistrib j coarse μ).comap R mR
  have joint : μ.map (fun x => (fine x, j x)) = μ.map fine ⊗ₘ κ := (compProd_map_condDistrib mj.aemeasurable).symm
  have posq : ∀ᵐ x ∂μ, q (fine x) {j x} ≠ 0 := by
    filter_upwards [ae_condDistrib_label_pos μ mcoarse mj] with x hx
    change condDistrib j coarse μ (R (fine x)) {j x} ≠ 0
    rw [fr]; exact hx
  have H := coarsened_information_deficit μ mfine mj κ q joint ((ae_condDistrib_label_pos μ mfine mj).and posq) hL ht
  have eqF : ∀ᵐ x ∂μ, hColumnSliceInfo m l (cellWindowPair μ h (fun _ => 0) v k x) =
      -Real.log ((κ (fine x)).real {j x}) := by
    filter_upwards [window_hColumnSliceInfo μ mh mv k m l, condDistrib_hRect_ratio μ mh mv k m l] with x h1 h2
    rw [h1]; change _ = -Real.log ((condDistrib j (fun y => (h y, col y)) μ (h x, col x)).real {j x}); rw [h2]
  have eqC : ∀ᵐ x ∂μ, hColumnSliceInfo m l (cellWindowPair μ s (fun _ => 0) v k x) =
      -Real.log ((q (fine x)).real {j x}) := by
    filter_upwards [window_hColumnSliceInfo μ ms mv k m l, condDistrib_hRect_ratio μ ms mv k m l] with x h1 h2
    rw [h1]
    change _ = -Real.log ((condDistrib j coarse μ (R (fine x))).real {j x})
    rw [fr]; change _ = -Real.log ((condDistrib j (fun y => (s y, col y)) μ (s x, col x)).real {j x}); rw [h2]
  calc (∫ x, max 0 (t - hColumnSliceInfo m l (cellWindowPair μ s (fun _ => 0) v k x) / L) ∂μ)
      = ∫ x, max 0 (t - (-Real.log ((q (fine x)).real {j x})) / L) ∂μ :=
        integral_congr_ae (eqC.mono fun x hx => by simp only [hx])
    _ ≤ (∫ x, max 0 (t - (-Real.log ((κ (fine x)).real {j x})) / L) ∂μ) + 1 / L := H
    _ = _ := by congr 1; exact integral_congr_ae (eqF.mono fun x hx => by simp only [hx])

/-! ### Continuity and passage to the marked limit -/

theorem coord_label_locally_constant_d {d : ℕ} (l : ℕ) (i : Fin d) {x : ObservationCube d}
    (hx : x ∉ rationalCubeFaces d) :
    ∀ᶠ y in 𝓝 x, dyadicLabel l (y i : ℝ) = dyadicLabel l (x i : ℝ) := by
  let c : ℝ := 2^l
  have nonint : c*(x i:ℝ) ≠ (⌊c*(x i:ℝ)⌋:ℝ) := by
    intro eq; apply hx
    refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨(⌊c*(x i:ℝ)⌋:ℚ)/(2:ℚ)^l,?_⟩⟩
    change (x i:ℝ)=((_:ℚ):ℝ)
    push_cast; apply (eq_div_iff (by positivity)).2; simpa [c,mul_comm] using eq
  have cc : Continuous (fun v : ObservationCube d => c*(v i:ℝ)) :=
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
  have low := (cc.continuousAt (x := x)).eventually (lt_mem_nhds ((Int.floor_le _).lt_of_ne nonint.symm))
  have high := (cc.continuousAt (x := x)).eventually (gt_mem_nhds (Int.lt_floor_add_one _))
  filter_upwards [low,high] with y lo hi; exact Int.floor_eq_iff.2 ⟨lo.le,hi⟩

/-- Pair of horizontal column and vertical row labels of a point of the cube. -/
def hCubeLabelPair (m l : ℕ) (v : ObservationCube (a+1)) : (Fin a → ℤ) × ℤ :=
  (hDyadicLabel m (cubeH v), dyadicLabel l (cubeV v))

theorem measurable_hCubeLabelPair (m l : ℕ) : Measurable (hCubeLabelPair (a := a) m l) :=
  ((measurable_hDyadicLabel m).comp measurable_cubeH).prodMk ((measurable_dyadicLabel l).comp measurable_cubeV)

theorem hCubeLabelPair_cell (m l : ℕ) (v : ObservationCube (a+1)) :
    hCubeColumn m v ∩ hCubeRow l v = hCubeLabelPair m l ⁻¹' {hCubeLabelPair m l v} := by
  ext w; simp [hCubeColumn, hCubeRow, hDyadicCell, dyadicCell, hCubeLabelPair, Prod.mk.injEq]

theorem hColumnLabel_locally_constant (m : ℕ) {x : ObservationCube (a+1)} (hx : x ∉ rationalCubeFaces (a+1)) :
    ∀ᶠ y in 𝓝 x, hDyadicLabel m (cubeH y) = hDyadicLabel m (cubeH x) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i : Fin a, dyadicLabel m (y i.castSucc : ℝ) = dyadicLabel m (x i.castSucc : ℝ) :=
    eventually_all.2 fun i => coord_label_locally_constant_d m i.castSucc hx
  filter_upwards [h] with y hy
  funext i; simpa [hDyadicLabel, cubeH] using hy i

theorem hLabelPair_locally_constant (m l : ℕ) {x : ObservationCube (a+1)} (hx : x ∉ rationalCubeFaces (a+1)) :
    ∀ᶠ y in 𝓝 x, hCubeLabelPair m l y = hCubeLabelPair m l x := by
  filter_upwards [hColumnLabel_locally_constant m hx, coord_label_locally_constant_d l (Fin.last a) hx] with y h0 h1
  exact Prod.ext h0 h1

theorem hColumn_locally_constant (m : ℕ) {x : ObservationCube (a+1)} (hx : x ∉ rationalCubeFaces (a+1)) :
    ∀ᶠ y in 𝓝 x, hCubeColumn m y = hCubeColumn m x := by
  filter_upwards [hColumnLabel_locally_constant m hx] with y h0
  ext w; simp only [hCubeColumn, hDyadicCell, mem_preimage, mem_singleton_iff]; rw [h0]

theorem frontier_label_subset_d {d : ℕ} {J : Type*} [TopologicalSpace J] (f : ObservationCube d → J)
    (loc : ∀ x ∉ rationalCubeFaces d, ∀ᶠ y in 𝓝 x, f y = f x) (j : J) :
    frontier (f ⁻¹' {j}) ⊆ rationalCubeFaces d := by
  intro x hx; by_contra nf
  have lc := loc x nf
  by_cases h : f x = j
  · exact hx.2 (mem_interior_iff_mem_nhds.2 (lc.mono fun _ e => e.trans h))
  · obtain ⟨y,hy,hit⟩ := mem_closure_iff_nhds.1 hx.1 _ lc
    exact h (hy.symm.trans hit)

theorem hColumnSliceDeficit_continuousAt (t : ℝ) (m l : ℕ) (p : HPair a)
    (point : p.2 ∉ rationalCubeFaces (a+1)) (faces : p.1.val (rationalCubeFaces (a+1))=0)
    (pos : p.1.val (hCubeLabelPair m l ⁻¹' {hCubeLabelPair m l p.2}) ≠ 0) :
    ContinuousAt (hColumnSliceDeficit t m l) p := by
  let A := hCubeLabelPair m l ⁻¹' {hCubeLabelPair m l p.2}
  let B := hCubeColumn m p.2
  have Bdef : B = (fun v => hDyadicLabel m (cubeH v)) ⁻¹' {hDyadicLabel m (cubeH p.2)} := rfl
  have fA : p.1.val (frontier A) = 0 :=
    measure_mono_null (frontier_label_subset_d _ (fun x hx => hLabelPair_locally_constant m l hx) _) faces
  have fB : p.1.val (frontier B) = 0 := by
    rw [Bdef]
    exact measure_mono_null (frontier_label_subset_d _ (fun x hx => hColumnLabel_locally_constant m hx) _) faces
  have mA := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (continuous_fst.tendsto p) fA
  have mB := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (continuous_fst.tendsto p) fB
  have AB : A ⊆ B := by
    show hCubeLabelPair m l ⁻¹' {hCubeLabelPair m l p.2} ⊆ hCubeColumn m p.2
    rw [← hCubeLabelPair_cell]; exact inter_subset_left
  have nA : p.1.val.real A ≠ 0 := (ENNReal.toReal_pos pos (measure_ne_top _ _)).ne'
  have nB : p.1.val.real B ≠ 0 :=
    (ENNReal.toReal_pos (fun h => pos (measure_mono_null AB h)) (measure_ne_top _ _)).ne'
  have tA := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp mA
  have tB := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp mB
  have ratio := (tA.div tB nB).log (div_ne_zero nA nB)
  have lim := (tendsto_const_nhds (x := (0:ℝ))).max
    ((tendsto_const_nhds (x := t)).sub (ratio.neg.div_const ((l:ℝ)*Real.log 2)))
  have lc := (continuous_snd.tendsto p).eventually (hLabelPair_locally_constant m l point)
  have lcB := (continuous_snd.tendsto p).eventually (hColumn_locally_constant m point)
  have val : hColumnSliceDeficit t m l p =
      max 0 (t - -Real.log ((p.1.val A).toReal / (p.1.val B).toReal) / ((l:ℝ) * Real.log 2)) := by
    unfold hColumnSliceDeficit hColumnSliceInfo
    rw [hCubeLabelPair_cell]; rfl
  unfold ContinuousAt; rw [val]
  apply lim.congr'
  filter_upwards [lc, lcB] with y hy hyB
  unfold hColumnSliceDeficit hColumnSliceInfo
  rw [hCubeLabelPair_cell, hy, hyB]
  rfl

theorem MarkedSampleLimit.h_column_deficit {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Y : ℕ → Ω → HPair a} (my : ∀ n, Measurable (Y n)) {k : ℕ → ℕ} {Q : Kernel Z (HPair a)} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Y k Q)
    (prop : ∀ᵐ e ∂μ.map z, DyadicCP (Q e) ∧
      ∀ᵐ p ∂Q e, p.2 ∉ rationalCubeFaces (a+1) ∧ p.1.val (rationalCubeFaces (a+1))=0)
    {t : ℝ} (ht : 0≤t) (m l : ℕ) :
    Tendsto (fun n => ∫ x, hColumnSliceDeficit t m l (Y (k n) x) ∂μ) atTop
      (𝓝 (∫ p, hColumnSliceDeficit t m l p.2 ∂(μ.map z ⊗ₘ Q))) := by
  let I := Icc (0:ℝ) t
  let T (p : HPair a) : I := ⟨_,hColumnSliceDeficit_bounds ht m l p⟩
  have mt : Measurable T := (measurable_hColumnSliceDeficit t m l).subtype_mk
  have reg : ∀ᵐ e ∂μ.map z, ∀ᵐ p ∂Q e, ContinuousAt T p := by
    filter_upwards [prop] with e he
    filter_upwards [he.2,observed_cell_ne_zero _ (measurable_hCubeLabelPair m l) he.1.2.1] with p f nz
    exact tendsto_subtype_rng.2 (hColumnSliceDeficit_continuousAt t m l p f.1 f.2 nz)
  let f : I →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨Subtype.val,continuous_subtype_val⟩
  simpa only [preimage_univ,Measure.restrict_univ] using lim.map_event μ mz my mt reg MeasurableSet.univ f

end Takagi
