import Takagi.ColumnHeightWindows
import Takagi.PlanarCPLower

/-! # Column deficits pass to the marked CP limit

The column-conditioned row deficit is continuous at adapted boundary-free
pairs, so its window averages converge to its mean under the marked limit.
Together with the window estimate this gives the column deficit hypothesis
of the planar conclusion. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem coord_label_locally_constant (l : ℕ) (i : Fin 2) {x : ObservationCube 2} (hx : x ∉ rationalCubeFaces 2) :
    ∀ᶠ y in 𝓝 x, dyadicLabel l (y i : ℝ) = dyadicLabel l (x i : ℝ) := by
  let a : ℝ := 2^l
  have nonint : a*(x i:ℝ) ≠ (⌊a*(x i:ℝ)⌋:ℝ) := by
    intro eq; apply hx
    refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨(⌊a*(x i:ℝ)⌋:ℚ)/(2:ℚ)^l,?_⟩⟩
    change (x i:ℝ)=((_:ℚ):ℝ)
    push_cast; apply (eq_div_iff (by positivity)).2; simpa [a,mul_comm] using eq
  have c : Continuous (fun v : ObservationCube 2 => a*(v i:ℝ)) :=
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
  have low := (c.continuousAt (x := x)).eventually (lt_mem_nhds ((Int.floor_le _).lt_of_ne nonint.symm))
  have high := (c.continuousAt (x := x)).eventually (gt_mem_nhds (Int.lt_floor_add_one _))
  filter_upwards [low,high] with y lo hi; exact Int.floor_eq_iff.2 ⟨lo.le,hi⟩

/-- Pair of column and row labels of a point of the square. -/
def cubeLabelPair (m l : ℕ) (v : ObservationCube 2) : ℤ × ℤ := (dyadicLabel m (cubeX v), dyadicLabel l (cubeY v))

theorem measurable_cubeLabelPair (m l : ℕ) : Measurable (cubeLabelPair m l) :=
  ((measurable_dyadicLabel m).comp measurable_cubeX).prodMk ((measurable_dyadicLabel l).comp measurable_cubeY)

theorem cubeLabelPair_cell (m l : ℕ) (v : ObservationCube 2) :
    cubeColumn m v ∩ cubeRow l v = cubeLabelPair m l ⁻¹' {cubeLabelPair m l v} := by
  ext w; simp [cubeColumn, cubeRow, dyadicCell, cubeLabelPair, Prod.mk.injEq]

theorem labelPair_locally_constant (m l : ℕ) {x : ObservationCube 2} (hx : x ∉ rationalCubeFaces 2) :
    ∀ᶠ y in 𝓝 x, cubeLabelPair m l y = cubeLabelPair m l x := by
  filter_upwards [coord_label_locally_constant m 0 hx, coord_label_locally_constant l 1 hx] with y h0 h1
  exact Prod.ext h0 h1

theorem column_locally_constant (m : ℕ) {x : ObservationCube 2} (hx : x ∉ rationalCubeFaces 2) :
    ∀ᶠ y in 𝓝 x, cubeColumn m y = cubeColumn m x := by
  filter_upwards [coord_label_locally_constant m 0 hx] with y h0
  ext w; simp only [cubeColumn, dyadicCell, mem_preimage, mem_singleton_iff, cubeX]; rw [h0]

theorem frontier_label_subset {J : Type*} [TopologicalSpace J] (f : ObservationCube 2 → J)
    (loc : ∀ x ∉ rationalCubeFaces 2, ∀ᶠ y in 𝓝 x, f y = f x) (j : J) :
    frontier (f ⁻¹' {j}) ⊆ rationalCubeFaces 2 := by
  intro x hx; by_contra nf
  have lc := loc x nf
  by_cases h : f x = j
  · exact hx.2 (mem_interior_iff_mem_nhds.2 (lc.mono fun _ e => e.trans h))
  · obtain ⟨y,hy,hit⟩ := mem_closure_iff_nhds.1 hx.1 _ lc
    exact h (hy.symm.trans hit)

theorem columnSliceDeficit_continuousAt (t : ℝ) (m l : ℕ) (p : PlanarPair)
    (point : p.2 ∉ rationalCubeFaces 2) (faces : p.1.val (rationalCubeFaces 2)=0)
    (pos : p.1.val (cubeLabelPair m l ⁻¹' {cubeLabelPair m l p.2}) ≠ 0) :
    ContinuousAt (columnSliceDeficit t m l) p := by
  let A := cubeLabelPair m l ⁻¹' {cubeLabelPair m l p.2}
  let B := cubeColumn m p.2
  have Bdef : B = (fun v => dyadicLabel m (cubeX v)) ⁻¹' {dyadicLabel m (cubeX p.2)} := rfl
  have fA : p.1.val (frontier A) = 0 :=
    measure_mono_null (frontier_label_subset _ (fun x hx => labelPair_locally_constant m l hx) _) faces
  have fB : p.1.val (frontier B) = 0 := by
    rw [Bdef]
    exact measure_mono_null (frontier_label_subset _ (fun x hx => coord_label_locally_constant m 0 hx) _) faces
  have mA := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (continuous_fst.tendsto p) fA
  have mB := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (continuous_fst.tendsto p) fB
  have AB : A ⊆ B := by
    show cubeLabelPair m l ⁻¹' {cubeLabelPair m l p.2} ⊆ cubeColumn m p.2
    rw [← cubeLabelPair_cell]; exact inter_subset_left
  have nA : p.1.val.real A ≠ 0 := (ENNReal.toReal_pos pos (measure_ne_top _ _)).ne'
  have nB : p.1.val.real B ≠ 0 :=
    (ENNReal.toReal_pos (fun h => pos (measure_mono_null AB h)) (measure_ne_top _ _)).ne'
  have tA := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp mA
  have tB := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp mB
  have ratio := (tA.div tB nB).log (div_ne_zero nA nB)
  have lim := (tendsto_const_nhds (x := (0:ℝ))).max
    ((tendsto_const_nhds (x := t)).sub (ratio.neg.div_const ((l:ℝ)*Real.log 2)))
  have lc := (continuous_snd.tendsto p).eventually (labelPair_locally_constant m l point)
  have lcB := (continuous_snd.tendsto p).eventually (column_locally_constant m point)
  have val : columnSliceDeficit t m l p =
      max 0 (t - -Real.log ((p.1.val A).toReal / (p.1.val B).toReal) / ((l:ℝ) * Real.log 2)) := by
    unfold columnSliceDeficit columnSliceInfo
    rw [cubeLabelPair_cell]; rfl
  unfold ContinuousAt; rw [val]
  apply lim.congr'
  filter_upwards [lc, lcB] with y hy hyB
  unfold columnSliceDeficit columnSliceInfo
  rw [cubeLabelPair_cell, hy, hyB]
  rfl

theorem MarkedSampleLimit.column_deficit {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Y : ℕ → Ω → PlanarPair} (my : ∀ n, Measurable (Y n)) {k : ℕ → ℕ} {Q : Kernel Z PlanarPair} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Y k Q)
    (prop : ∀ᵐ a ∂μ.map z, DyadicCP (Q a) ∧ ∀ᵐ p ∂Q a, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0)
    {t : ℝ} (ht : 0≤t) (m l : ℕ) :
    Tendsto (fun n => ∫ x, columnSliceDeficit t m l (Y (k n) x) ∂μ) atTop
      (𝓝 (∫ p, columnSliceDeficit t m l p.2 ∂(μ.map z ⊗ₘ Q))) := by
  let I := Icc (0:ℝ) t
  let T (p : PlanarPair) : I := ⟨_,columnSliceDeficit_bounds ht m l p⟩
  have mt : Measurable T := (measurable_columnSliceDeficit t m l).subtype_mk
  have reg : ∀ᵐ a ∂μ.map z, ∀ᵐ p ∂Q a, ContinuousAt T p := by
    filter_upwards [prop] with a ha
    filter_upwards [ha.2,observed_cell_ne_zero _ (measurable_cubeLabelPair m l) ha.1.2.1] with p f nz
    exact tendsto_subtype_rng.2 (columnSliceDeficit_continuousAt t m l p f.1 f.2 nz)
  let f : I →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨Subtype.val,continuous_subtype_val⟩
  simpa only [preimage_univ,Measure.restrict_univ] using lim.map_event μ mz my mt reg MeasurableSet.univ f


/-- The marked CP limit of the Takagi windows has vanishing column deficits
relative to its stationary height rate, in addition to the conclusions of
`takagi_planar_cp_lower`. -/
theorem takagi_planar_cp_column {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let len (n : ℕ) := n*n-1
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let M := (windowDepthLaw len).prod P
    let s (p : IntervalSource × (Fin 2 → PhaseCircle)) := parentObservation b 0 p.1
    let a (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarGridOrigin p.2
    let u (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarSample b lam p.1
    let w (n : ℕ) (p : IntervalSource × (Fin 2 → PhaseCircle)) := prefixGraphState b (N n) p.1
    let Z (p : (ℕ → ℕ) × (IntervalSource × (Fin 2 → PhaseCircle))) := ((s p.2,a p.2),u p.2)
    let Y n := sampledWindowPair P len s a u (w n) n
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real
        (Metric.ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∃ (k : ℕ → ℕ) (Q : Kernel _ (ProbabilityMeasure (ObservationCube 2) × ObservationCube 2)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
      (∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) ∧
      Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, (∫ p, columnSliceDeficit t m l p.2 ∂(M.map Z ⊗ₘ Q)) ≤ ε := by
  intro N len P₀ P M s a u w Z Y
  obtain ⟨t,tp,t1,hr,k,Q,mk,mQ,lim,prop,mean,_,_⟩ := takagi_planar_cp_lower hb hs h1 μ hμ erg
  obtain ⟨t',_,_,hr',col⟩ := planar_column_deficit hb hs h1 μ hμ erg
  have tt : t = t' := by
    obtain ⟨z,hz⟩ := (hr.and hr').exists
    exact tendsto_nhds_unique hz.1 hz.2
  subst tt
  letI := mQ
  refine ⟨t,tp,t1,hr,k,Q,mk,mQ,lim,prop,mean,?_⟩
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable a := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample hb hs h1).comp measurable_fst
  have mw (n : ℕ) : Measurable (w n) :=
    (((measurable_parentObservation b (N n)).prodMk ((prefixInputOrigin_wholePast b (N n)).mono (wholePast_le b (N n)) le_rfl))).comp measurable_fst
  have mz : Measurable Z := ((ms.prodMk ma).prodMk mu).comp measurable_snd
  have my n : Measurable (Y n) := (selected_cell_pair P len ms ma mu (mw n) n).1
  have cmp (n j : ℕ) : N n ≤ heightPrefixDepth lam (n+j) := by
    have lp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
    have li := (one_lt_inv₀ lp).2 h1
    have ib : lam⁻¹≤b := by simpa using (inv_le_inv₀ lp (inv_pos.mpr (zero_lt_one.trans hb))).2 hs.le
    apply Nat.floor_mono
    apply mul_le_mul (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (Real.log_pos li)
      (Real.log_le_log (inv_pos.mpr lp) ib)) (by exact_mod_cast Nat.le_add_right n j) (Nat.cast_nonneg _)
      (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos li).le)
  intro ε hp
  filter_upwards [col (ε/2) (half_pos hp)] with l hl
  intro m
  have conv := lim.column_deficit M mz my prop tp.le m l
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hl m)
  have far : ∀ᶠ i in atTop, K0 ≤ k i := mk.tendsto_atTop.eventually_ge_atTop K0
  have ev : ∀ᶠ i in atTop, (∫ x, columnSliceDeficit t m l (Y (k i) x) ∂M) ≤ ε/2 := by
    filter_upwards [far] with i hi
    let n := k i
    have bound p : ‖columnSliceDeficit t m l p‖≤t := by
      have z := columnSliceDeficit_bounds tp.le m l p
      simpa only [Real.norm_eq_abs,abs_of_nonneg z.1] using z.2
    have avg := sampled_window_mean_test P len ms ma mu (mw n) n _ (measurable_columnSliceDeficit t m l) t bound
    change (∫ x, columnSliceDeficit t m l (Y n x) ∂M) ≤ _
    rw [avg]
    let data x := ((s x,a x),w n x)
    have each (j : ℕ) : (∫ x, columnSliceDeficit t m l (cellWindowPair P data a u (n+j) x) ∂P) ≤ ε/2 := by
      have cell (x : ShiftedPlanarSource) : translatedCell (a x) (u x) (n+j)=translatedCell 0 (shiftedPlanarPoint b lam x) (n+j) := by
        funext i; simp [translatedCell,shiftedPlanarPoint,u,a]
      have point (x : ShiftedPlanarSource) : translatedCellPoint (a x) (u x) (n+j)=translatedCellPoint 0 (shiftedPlanarPoint b lam x) (n+j) := by
        funext i; apply Subtype.ext; simp [translatedCellPoint,shiftedPlanarPoint,u,a]
      unfold cellWindowPair; simp_rw [cell,point]
      exact hK0 (n+j) (hi.trans (Nat.le_add_right _ _)) (N n) (cmp n j)
    have avgb := Finset.sum_le_sum (s := Finset.range (len n+1)) (fun j _ => each j)
    have size : 0<((len n+1:ℕ):ℝ) := by positivity
    rw [←div_eq_inv_mul]; apply (div_le_iff₀ size).2
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm (ε/2)] using avgb
  exact (le_of_tendsto conv ev).trans (half_le_self hp.le)

end Takagi
