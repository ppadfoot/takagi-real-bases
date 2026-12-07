import Takagi.ColumnWindows

/-! # Column-conditioned row information for the Takagi planar sample

At the auxiliary prefix whose height is on the coarse dyadic scale, the
conditional law of the shifted planar sample is a graph piece of horizontal
width far below every fixed column width. Hence the realized column cell
carries bounded information, and the realized row carries at least the
height ball information. Removing the auxiliary prefix gives the column
deficit at the original prefix. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem ae_parentKernel_unit (s : ParentObservation) : ∀ᵐ u ∂parentKernel s, u ∈ Icc (0:ℝ) 1 := by
  change ∀ᵐ x ∂(ENNReal.ofReal (s.2.val.2-s.2.val.1))⁻¹ • volume.restrict (Icc s.2.val.1 s.2.val.2), x ∈ Icc (0:ℝ) 1
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
  exact ⟨s.2.property.1.trans hx.1, hx.2.trans s.2.property.2.2⟩

private theorem mass_log_le_one' (a : ℝ≥0∞) (ha : a ≤ 1) : a * ENNReal.ofReal (-Real.log a.toReal) ≤ 1 := by
  have ht : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  set r := a.toReal
  have ea : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal ht).symm
  rw [ea, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_one.2
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  by_cases h : r = 0
  · simp [h]
  · have := mul_le_mul_of_nonneg_left (neg_le_neg (Real.neg_inv_le_log hr)) hr
    simpa [mul_inv_cancel₀ h] using this

/-- Expected realized information of a countable label is at most the number
of values it takes almost surely. -/
theorem lintegral_label_info_le {X J : Type*} [MeasurableSpace X] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] (η : Measure X) [IsProbabilityMeasure η] {lab : X → J} (ml : Measurable lab)
    (A : Finset J) (hA : ∀ᵐ z ∂η, lab z ∈ A) :
    ∫⁻ z, ENNReal.ofReal (-Real.log (η (lab ⁻¹' {lab z})).toReal) ∂η ≤ A.card := by
  let C (j : J) := lab ⁻¹' {j}
  have mC (j : J) : MeasurableSet (C j) := ml (measurableSet_singleton j)
  have cover : (⋃ j, C j) = univ := by ext y; simp [C]
  have disj : Pairwise (fun a b => Disjoint (C a) (C b)) := fun a b hab => Disjoint.preimage _ (disjoint_singleton.2 hab)
  have split : ∫⁻ z, ENNReal.ofReal (-Real.log (η (lab ⁻¹' {lab z})).toReal) ∂η =
      ∑' j, η (C j) * ENNReal.ofReal (-Real.log (η (C j)).toReal) := by
    rw [← setLIntegral_univ, ← cover, lintegral_iUnion mC disj]
    congr 1; funext j
    rw [setLIntegral_congr_fun (mC j) (Eventually.of_forall fun y (hy : y ∈ C j) => by
      rw [show lab y = j from hy]), setLIntegral_const, mul_comm]
  have out (j : J) (hj : j ∉ A) : η (C j) = 0 := by
    rw [ae_iff] at hA
    exact measure_mono_null (fun y (hy : lab y = j) => by simp only [mem_setOf_eq]; rw [hy]; exact hj) hA
  rw [split, tsum_eq_sum (s := A) (fun j hj => by rw [out j hj, zero_mul])]
  calc ∑ j ∈ A, η (C j) * ENNReal.ofReal (-Real.log (η (C j)).toReal) ≤ ∑ _j ∈ A, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun j _ => mass_log_le_one' _ prob_le_one
    _ = A.card := by simp

/-- Integer labels of an interval of length `w`. -/
theorem floor_mem_Icc {x y w : ℝ} (hy : y ∈ Icc x (x + w)) : ⌊y⌋ ∈ Finset.Icc ⌊x⌋ ⌊x + w⌋ :=
  Finset.mem_Icc.2 ⟨Int.floor_le_floor hy.1, Int.floor_le_floor hy.2⟩

theorem card_Icc_floor_le {x w : ℝ} (hw : 0 ≤ w) : ((Finset.Icc ⌊x⌋ ⌊x + w⌋).card : ℝ) ≤ w + 2 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le (x + w)
  have h2 := Int.lt_floor_add_one x
  have : (⌊x + w⌋ : ℝ) + 1 - ⌊x⌋ ≤ w + 2 := by linarith
  have nn : 0 ≤ ⌊x + w⌋ + 1 - ⌊x⌋ := by
    have := Int.floor_le_floor (show x ≤ x + w by linarith); omega
  have e : ((⌊x + w⌋ + 1 - ⌊x⌋).toNat : ℝ) = ((⌊x + w⌋ + 1 - ⌊x⌋ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg nn]
  rw [e]; push_cast; linarith


/-- Tower property for nonnegative functions of the state and the point. -/
theorem lintegral_condDistrib_tower {Ω S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {v : Ω → X} (ms : Measurable s) (mv : Measurable v)
    {F : S × X → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ x, F (s x, v x) ∂μ = ∫⁻ x, ∫⁻ z, F (s x, z) ∂(condDistrib v s μ (s x)) ∂μ := by
  have mi : Measurable (fun σ : S => ∫⁻ z, F (σ, z) ∂(condDistrib v s μ σ)) := mF.lintegral_kernel_prod_right'
  rw [← lintegral_map mF (ms.prodMk mv), ← compProd_map_condDistrib mv.aemeasurable,
    Measure.lintegral_compProd mF, lintegral_map mi ms]

/-- The realized column cell at the auxiliary prefix carries bounded
information, once the columns are wide compared with the graph pieces. -/
theorem column_coarse_cost {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : ProbabilityMeasure PhaseSpace), μ ∈ stationaryLaws b → ∀ m : ℕ, ∀ᶠ k in atTop,
      ∫⁻ p, ENNReal.ofReal (-Real.log ((condDistrib (shiftedPlanarPoint b lam) (planarPrefixRecord b (heightPrefixDepth lam k))
        ((intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2))
        (planarPrefixRecord b (heightPrefixDepth lam k) p)).real
        (rectLabel k m 0 ⁻¹' {rectLabel k m 0 (shiftedPlanarPoint b lam p)})))
        ∂((intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)) ≤ ENNReal.ofReal C := by
  obtain ⟨R, Rp, bound⟩ := torus_unit_bound hb hs h1
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  refine ⟨3 * (2 * R / lam + 2), by positivity, ?_⟩
  intro μ hμ m
  -- the columns are eventually wider than the graph pieces
  have wide : ∀ᶠ k in atTop, (2:ℝ) ^ (k + m) * (b⁻¹) ^ (heightPrefixDepth lam k) ≤ 1 := by
    have li := (one_lt_inv₀ lp).2 h1
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ll : 0 < Real.log lam⁻¹ := Real.log_pos li
    have lb : Real.log lam⁻¹ < Real.log b := by
      apply Real.log_lt_log (inv_pos.mpr lp)
      have := (inv_lt_inv₀ lp (inv_pos.mpr bp)).2 hs; simpa using this
    set c := Real.log 2 / Real.log lam⁻¹
    have gap : 0 < c * Real.log b - Real.log 2 := by
      have : c * Real.log b - Real.log 2 = Real.log 2 * (Real.log b / Real.log lam⁻¹ - 1) := by
        simp only [c]; field_simp; ring
      rw [this]; apply mul_pos l2; rw [sub_pos, one_lt_div ll]; exact lb
    have lim : Tendsto (fun k : ℕ => (k:ℝ) * (c * Real.log b - Real.log 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const gap
    filter_upwards [lim.eventually_ge_atTop (m * Real.log 2 + Real.log b)] with k hk
    have fl : c * k - 1 < (heightPrefixDepth lam k : ℝ) := by
      have := Nat.lt_floor_add_one (c * k); unfold heightPrefixDepth; linarith
    have pos : 0 < (2:ℝ) ^ (k + m) * (b⁻¹) ^ (heightPrefixDepth lam k) := by positivity
    apply (Real.log_le_log_iff pos one_pos).1
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv]
    push_cast
    nlinarith [Real.log_pos hb]
  filter_upwards [wide] with k hk
  set N := heightPrefixDepth lam k
  set P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
  set v := shiftedPlanarPoint b lam
  set data := planarPrefixRecord b N
  set lab := rectLabel k m 0
  have mv : Measurable v := ((measurable_planarSample hb hs h1).comp measurable_fst).sub
    (measurable_planarGridOrigin.comp measurable_snd)
  have md := measurable_planarPrefixRecord b N
  have ml := measurable_rectLabel k m 0
  let F (z : PlanarPrefixRecord × (Fin 2 → ℝ)) :=
    ENNReal.ofReal (-Real.log ((condDistrib v data P z.1).real (lab ⁻¹' {lab z.2})))
  have mF : Measurable F := by
    have h : Measurable (fun w : PlanarPrefixRecord × (ℤ × ℤ) => condDistrib v data P w.1 (lab ⁻¹' {w.2})) :=
      measurable_from_prod_countable fun j => (condDistrib v data P).measurable_coe (ml (measurableSet_singleton j))
    exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (h.comp (measurable_fst.prodMk (ml.comp measurable_snd))).ennreal_toReal).neg
  change ∫⁻ p, F (data p, v p) ∂P ≤ _
  rw [lintegral_condDistrib_tower P md mv mF]
  have mesh := (matched_grid_meshes (b := lam⁻¹) (lam := 1) ((one_lt_inv₀ lp).2 h1) (by simpa using h1) k).1
  have hmesh : (2:ℝ) ^ k * lam ^ N ≤ lam⁻¹ := by
    have e : (((2:ℝ)⁻¹) ^ k * lam⁻¹ ^ (⌊(Real.log 2 / Real.log lam⁻¹) * k⌋₊))⁻¹ = (2:ℝ) ^ k * lam ^ N := by
      simp only [N, heightPrefixDepth, inv_pow, mul_inv_rev, inv_inv]; ring
    rw [← e]; exact mesh
  calc ∫⁻ p, ∫⁻ z, F (data p, z) ∂(condDistrib v data P (data p)) ∂P ≤ ∫⁻ _p, ENNReal.ofReal (3 * (2 * R / lam + 2)) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [random_grid_prefix_condDistrib hb hs h1 μ hμ N] with p hp
        set s := prefixGraphState b N p.1
        set g := planarGridOrigin p.2
        set x0 := s.2 - g 0
        set y0 := prefixHeightOrigin b lam N s.1.1.1 s.2 - g 1
        let A := Finset.Icc ⌊(2:ℝ) ^ (k + m) * x0⌋ ⌊(2:ℝ) ^ (k + m) * x0 + (2:ℝ) ^ (k + m) * (b⁻¹) ^ N⌋ ×ˢ
          Finset.Icc ⌊(2:ℝ) ^ k * (y0 - lam ^ N * R)⌋ ⌊(2:ℝ) ^ k * (y0 - lam ^ N * R) + (2:ℝ) ^ k * (2 * lam ^ N * R)⌋
        haveI : IsProbabilityMeasure (condDistrib v data P (data p)) := inferInstance
        have hp' : condDistrib v data P (data p) =
            (prefixGraphMeasure b lam N s).map (fun q => planarCoordinates q - g) := hp
        have mA : MeasurableSet {z : Fin 2 → ℝ | lab z ∈ A} := ml (A.finite_toSet.measurableSet)
        have supp : ∀ᵐ z ∂(condDistrib v data P (data p)), lab z ∈ A := by
          rw [hp']
          have mf : Measurable (fun q : ℝ × ℝ => planarCoordinates q - g) := measurable_planarCoordinates.sub measurable_const
          rw [ae_map_iff mf.aemeasurable mA, prefixGraphMeasure,
            ae_map_iff (p := fun q : ℝ × ℝ => lab (planarCoordinates q - g) ∈ A)
              (f := fun u => prefixGraphPoint b lam N (s, u))
              ((measurable_prefixGraphPoint hb hs h1 N).comp measurable_prodMk_left).aemeasurable (mf mA)]
          filter_upwards [ae_parentKernel_unit s.1] with u hu
          have hb' := abs_le.1 (bound s.1.1.1 u hu)
          simp only [mem_setOf_eq, mem_preimage, lab, rectLabel, prefixGraphPoint, planarCoordinates, add_zero,
            Pi.sub_apply, Fin.isValue, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
          refine Finset.mem_product.2 ⟨floor_mem_Icc ⟨?_, ?_⟩, floor_mem_Icc ⟨?_, ?_⟩⟩
          · have : 0 ≤ (b⁻¹) ^ N * u := mul_nonneg (by positivity) hu.1
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ (k + m))
            simp only [x0]; nlinarith
          · have : (b⁻¹) ^ N * u ≤ (b⁻¹) ^ N := mul_le_of_le_one_right (by positivity) hu.2
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ (k + m))
            simp only [x0]; nlinarith
          · have : -R ≤ torusHeight b lam s.1.1.1 u := hb'.1
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ lam ^ N)
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ k)
            simp only [y0]; nlinarith
          · have : torusHeight b lam s.1.1.1 u ≤ R := hb'.2
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ lam ^ N)
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ k)
            simp only [y0]; nlinarith
        have card : (A.card : ℝ≥0∞) ≤ ENNReal.ofReal (3 * (2 * R / lam + 2)) := by
          rw [← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          rw [Finset.card_product]; push_cast
          have c1 := card_Icc_floor_le (x := (2:ℝ) ^ (k + m) * x0) (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (k + m) * (b⁻¹) ^ N)
          have c2 := card_Icc_floor_le (x := (2:ℝ) ^ k * (y0 - lam ^ N * R))
            (by positivity : (0:ℝ) ≤ (2:ℝ) ^ k * (2 * lam ^ N * R))
          have e2 : (2:ℝ) ^ k * (2 * lam ^ N * R) ≤ 2 * R / lam := by
            have : (2:ℝ) ^ k * (2 * lam ^ N * R) = 2 * R * ((2:ℝ) ^ k * lam ^ N) := by ring
            rw [this, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hmesh (by positivity)
          have n1 : (0:ℝ) ≤ (Finset.Icc ⌊(2:ℝ) ^ (k + m) * x0⌋ ⌊(2:ℝ) ^ (k + m) * x0 + (2:ℝ) ^ (k + m) * (b⁻¹) ^ N⌋).card :=
            Nat.cast_nonneg _
          have n2 : (0:ℝ) ≤ (Finset.Icc ⌊(2:ℝ) ^ k * (y0 - lam ^ N * R)⌋
            ⌊(2:ℝ) ^ k * (y0 - lam ^ N * R) + (2:ℝ) ^ k * (2 * lam ^ N * R)⌋).card := Nat.cast_nonneg _
          have hk' : (2:ℝ) ^ (k + m) * (b⁻¹) ^ N ≤ 1 := hk
          exact mul_le_mul (by linarith) (by linarith) n2 (by norm_num)
        exact (lintegral_label_info_le _ ml A supp).trans card
    _ = ENNReal.ofReal (3 * (2 * R / lam + 2)) := by simp

end Takagi
