import Takagi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

def graphMap (b lam : ℝ) (phase : ℕ → ℝ) (x : ℝ) : ℂ := ⟨x, series b lam phase x⟩

def graphMeasure (b lam : ℝ) (phase : ℕ → ℝ) (I : Set ℝ) : Measure ℂ :=
  Measure.map (graphMap b lam phase) ((volume I)⁻¹ • volume.restrict I)

def ExactDimensional (μ : Measure ℂ) (d : ℝ) : Prop :=
  ∀ᵐ z ∂μ, Tendsto (fun r : ℝ => Real.log (μ (ball z r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 d)

theorem graphMap_continuous {lam : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1) (b : ℝ) (p : ℕ → ℝ) :
    Continuous (graphMap b lam p) := by
  change Continuous (fun x : ℝ => (⟨x, series b lam p x⟩ : ℂ))
  simp only [Complex.mk_eq_add_mul_I]
  exact Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp (continuous_series hl h1 b p)).mul continuous_const)

/-- The probability obtained by lifting normalized interval length to the graph of f. -/
def functionGraphMeasure (f : ℝ → ℝ) (I : Set ℝ) : Measure ℂ :=
  Measure.map (fun x : ℝ => (⟨x, f x⟩ : ℂ)) ((volume I)⁻¹ • volume.restrict I)

private theorem functionGraph_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x : ℝ => (⟨x,f x⟩ : ℂ)) := by
  simp only [Complex.mk_eq_add_mul_I]
  exact Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp hf).mul continuous_const)

theorem graphMeasure_probability {b lam : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    IsProbabilityMeasure (graphMeasure b lam p I) := by
  constructor
  rw [graphMeasure, Measure.map_apply (graphMap_continuous hl h1 b p).measurable MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Measure.measure_pos_of_nonempty_interior volume hi).ne' (hI.measure_lt_top (μ:=volume)).ne

private theorem log_power_limit {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Tendsto (fun r : ℝ => Real.log (c*r^s)/Real.log r) (𝓝[>] 0) (𝓝 s) := by
  have t : Tendsto (fun r : ℝ => Real.log c / Real.log r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero
  apply (show Tendsto _ _ (𝓝 s) from (zero_add s) ▸ t.add_const s).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hr.1 s).ne', Real.log_rpow hr.1]
  rw [add_div, mul_div_cancel_right₀ _ (Real.log_neg hr.1 hr.2).ne]

private theorem ball_comparison {f : ℝ → ℝ} (hf : Continuous f) {a C : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hC : 0<C) (holder : ∀ x y, |f x-f y| ≤ C*|x-y|^a)
    {I : Set ℝ} {x : ℝ} (hx : x ∈ interior I) (hI : Bornology.IsBounded I) :
    ∃ c d : ℝ, 0<c ∧ 0<d ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      c*r^(1/a) ≤ (functionGraphMeasure f I (ball (⟨x,f x⟩ : ℂ) r)).toReal ∧
      (functionGraphMeasure f I (ball (⟨x,f x⟩ : ℂ) r)).toReal ≤ d*r := by
  let G (x : ℝ) : ℂ := ⟨x,f x⟩
  let A := 1+C
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA0 := zero_lt_one.trans_le hA
  let v := ((volume I)⁻¹).toReal
  have hv : 0<v := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (hI.measure_lt_top (μ:=volume)).ne)
      (ENNReal.inv_ne_top.mpr (Measure.measure_pos_of_nonempty_interior volume ⟨x,hx⟩).ne')
  refine ⟨v*2/A^(1/a),v*2,by positivity,by positivity,?_⟩
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0:ℝ)<1) hδ)] with r hr
  have hr0 := hr.1
  have hr1 := hr.2.trans_le (min_le_left _ _)
  let t := (r/A)^(1/a)
  have ht0 : 0<t := Real.rpow_pos_of_pos (div_pos hr0 hA0) _
  have hta : t^a = r/A := by rw [show t^a = (r/A)^((1/a)*a) by rw [Real.rpow_mul (div_pos hr0 hA0).le]]; simp [ha.ne']
  have ht1 : t ≤ 1 := Real.rpow_le_one (div_pos hr0 hA0).le ((div_le_one hA0).mpr (hr1.le.trans hA)) (by positivity)
  have ht : t ≤ r/A := hta ▸ Real.self_le_rpow_of_le_one ht0.le ht1 ha1
  let U := G ⁻¹' ball (G x) r
  have up : U ⊆ ball x r := fun y hy => (Complex.abs_re_le_norm (G y - G x)).trans_lt hy
  have lo : ball x t ⊆ U := by
    intro y hy
    have H : |y-x| < t := hy
    have H' := Real.rpow_lt_rpow (abs_nonneg _) H ha
    rw [hta] at H'
    have hheight := holder y x
    change ‖G y - G x‖ < r
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    change |y-x| + |f y - f x| < r
    calc
      _ < r/A+C*(r/A) := add_lt_add (H.trans_le ht) (hheight.trans_lt (mul_lt_mul_of_pos_left H' hC))
      _ = r := by dsimp [A]; field_simp [(by linarith : 1+C ≠ 0)]; ring
  have hUI : U ⊆ I := up.trans ((ball_subset_ball (hr.2.trans_le (min_le_right _ _)).le).trans hi)
  have hm := (functionGraph_continuous hf).measurable
  rw [functionGraphMeasure,Measure.map_apply hm isOpen_ball.measurableSet, Measure.smul_apply,
    Measure.restrict_apply (hm isOpen_ball.measurableSet), smul_eq_mul, inter_eq_left.mpr hUI,
    ENNReal.toReal_mul]
  have finite : volume U ≠ ⊤ := ((measure_mono up).trans_lt (measure_ball_lt_top (μ:=volume))).ne
  have lower := ENNReal.toReal_mono finite (measure_mono lo)
  have upper := ENNReal.toReal_mono (measure_ball_lt_top (μ:=volume)).ne (measure_mono up)
  rw [Real.volume_ball,ENNReal.toReal_ofReal (by positivity)] at lower upper
  change _ ≤ v*(volume U).toReal ∧ v*(volume U).toReal ≤ _
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left lower hv.le)
    dsimp [t]
    rw [Real.div_rpow hr0.le hA0.le]; apply le_of_eq; ring
  · calc
      _ ≤ v*(2*r) := mul_le_mul_of_nonneg_left upper hv.le
      _ = _ := by ring

/-- A graph with Hölder bounds for every exponent strictly between zero and one
has exact dimensional length image on every bounded nondegenerate interval. -/
theorem functionGraphMeasure_exact_one {f : ℝ → ℝ} (hf : Continuous f)
    (holder : ∀ a ∈ Ioo (0:ℝ) 1, ∃ C>0, ∀ x y, |f x-f y| ≤ C*|x-y|^a)
    {I : Set ℝ} (hc : I.OrdConnected) (hi : (interior I).Nonempty)
    (hI : Bornology.IsBounded I) : ExactDimensional (functionGraphMeasure f I) 1 := by
  have emb := (functionGraph_continuous hf).measurableEmbedding (fun _ _ h => congrArg Complex.re h)
  apply emb.ae_map_iff.mpr
  apply Measure.ae_smul_measure
  apply (ae_restrict_iff' hc.measurableSet).mpr
  have pt (q : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ q := by
    apply ae_iff.mpr
    simp
  filter_upwards [pt (sInf I), pt (sSup I)] with x hbot htop
  intro hx
  have ends := subset_Icc_csInf_csSup hI.bddBelow hI.bddAbove hx
  have hsub := (show IsConnected I from ⟨hi.mono interior_subset,hc.isPreconnected⟩).Ioo_csInf_csSup_subset hI.bddBelow hI.bddAbove
  have hin : x ∈ interior I := (interior_maximal hsub isOpen_Ioo)
    ⟨lt_of_le_of_ne ends.1 hbot.symm,lt_of_le_of_ne ends.2 htop⟩
  let m (r : ℝ) := (functionGraphMeasure f I (ball (⟨x,f x⟩ : ℂ) r)).toReal
  have bounds (s : ℝ) (hs' : 1<s) : ∃ c d : ℝ, 0<c ∧ 0<d ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, c*r^s ≤ m r ∧ m r ≤ d*r := by
    have ha : 1/s < 1 := by rw [one_div]; exact (inv_lt_one₀ (zero_lt_one.trans hs')).mpr hs'
    have hpos := one_div_pos.mpr (zero_lt_one.trans hs')
    obtain ⟨C,cpos,H⟩ := holder (1/s) ⟨hpos,ha⟩
    simpa [m,one_div] using ball_comparison hf hpos ha.le cpos H hin hI
  change Tendsto (fun r : ℝ => Real.log (m r)/Real.log r) _ _
  apply tendsto_order.mpr
  constructor
  · intro l h
    obtain ⟨c,d,hc',hd,H⟩ := bounds 2 (by norm_num)
    filter_upwards [H,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
      (log_power_limit hd 1).eventually (lt_mem_nhds h)] with r hB hr hlim
    have hm : 0<m r := (mul_pos hc' (Real.rpow_pos_of_pos hr.1 _)).trans_le hB.1
    rw [Real.rpow_one] at hlim
    exact hlim.trans_le (div_le_div_of_nonpos_of_le (Real.log_neg hr.1 hr.2).le (Real.log_le_log hm hB.2))
  · intro u hu
    obtain ⟨s,hs',hsu⟩ := exists_between hu
    obtain ⟨c,d,hc',hd,H⟩ := bounds s hs'
    filter_upwards [H,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
      (log_power_limit hc' s).eventually (gt_mem_nhds hsu)] with r hB hr hlim
    exact lt_of_le_of_lt (div_le_div_of_nonpos_of_le (Real.log_neg hr.1 hr.2).le
      (Real.log_le_log (mul_pos hc' (Real.rpow_pos_of_pos hr.1 _)) hB.1)) hlim
/-- Natural measure clause of Theorem A below and at the critical amplitude. -/
theorem graphMeasure_exact_one {b lam : ℝ} (hb : 1<b) (hl : 0<lam) (hs : lam≤b⁻¹)
    (p : ℕ → ℝ) {I : Set ℝ} (hc : I.OrdConnected) (hi : (interior I).Nonempty)
    (hI : Bornology.IsBounded I) : ExactDimensional (graphMeasure b lam p I) 1 := by
  have hb0 := zero_lt_one.trans hb
  have h1 := hs.trans_lt ((inv_lt_one₀ hb0).mpr hb)
  apply functionGraphMeasure_exact_one (continuous_series hl.le h1 b p) _ hc hi hI
  intro a ha
  have hz : lam*b^a<1 := calc
    _ < lam*b^ (1:ℝ) := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hb ha.2) hl
    _ ≤ 1 := by rw [Real.rpow_one]; exact (mul_le_mul_of_nonneg_right hs hb0.le).trans (inv_mul_cancel₀ hb0.ne').le
  exact ⟨_,inv_pos.mpr (sub_pos.mpr hz),series_increment_rpow hb0 hl.le h1 ha.1.le ha.2.le hz p⟩

end Takagi
