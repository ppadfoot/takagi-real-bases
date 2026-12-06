import Takagi.StationarySquareRate

/-! Passing from centred square masses to the actual Euclidean graph
probability on any bounded interval, with a Lipschitz correction of height. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

private theorem shifted_normalized_rate (a : ℕ → ℝ) (pos : ∀ n, 0<a n) {L c : ℝ} (cp : 0<c)
    (rate : Tendsto (fun n : ℕ => -Real.log (a n)/n) atTop (𝓝 L)) (j : ℕ) :
    Tendsto (fun n : ℕ => -Real.log (c*a (n+j))/n) atTop (𝓝 L) := by
  have scale : Tendsto (fun n : ℕ => ((n+j:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    simpa [inv_div] using (tendsto_natCast_div_add_atTop (j:ℝ)).inv₀ (one_ne_zero : (1:ℝ)≠0)
  have H := ((tendsto_const_nhds (x := -Real.log c)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add
    ((rate.comp (tendsto_add_atTop_nat j)).mul scale)
  rw [mul_one,zero_add] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change -Real.log c/(n:ℝ)+(-Real.log (a (n+j))/(n+j:ℕ))*(((n+j:ℕ):ℝ)/n)=_
  rw [Real.log_mul cp.ne' (pos _).ne']
  have m : (0:ℝ)<n := by exact_mod_cast hn
  push_cast; field_simp [m.ne',show (n:ℝ)+(j:ℝ)≠0 by positivity]; ring

private theorem shear_distances {f g : ℝ → ℝ} {K : ℝ≥0}
    (lip : LipschitzWith K (fun x => g x-f x)) (x y : ℝ) :
    let G (w : ℝ) := (⟨w,g w⟩ : ℂ)
    let m := max |y-x| |f y-f x|
    dist (G y) (G x)≤(K+2)*m ∧ m≤(K+2)*dist (G y) (G x) := by
  intro G m
  let d := dist (G y) (G x)
  have xM : |y-x|≤m := le_max_left ..
  have fM : |f y-f x|≤m := le_max_right ..
  have xd : |y-x|≤d := Complex.abs_re_le_norm (G y-G x)
  have gd : |g y-g x|≤d := Complex.abs_im_le_norm (G y-G x)
  have dc : d≤|y-x|+|g y-g x| := Complex.norm_le_abs_re_add_abs_im (G y-G x)
  have he := lip.dist_le_mul y x
  simp only [Real.dist_eq] at he
  let diff := (g y-f y)-(g x-f x)
  have hdiff : |diff|≤K*|y-x| := he
  have gr : |g y-g x|≤|f y-f x|+|diff| := by
    have H := abs_add_le (f y-f x) diff
    convert H using 2; dsimp [diff]; ring
  have fr : |f y-f x|≤|g y-g x|+|diff| := by
    have H := abs_sub (g y-g x) diff
    convert H using 2; dsimp [diff]; ring
  have dn : 0≤d := dist_nonneg
  change d≤(K+2)*m ∧ m≤(K+2)*d
  constructor
  · calc
      d ≤ m+(m+(K:ℝ)*m) := dc.trans (add_le_add xM (gr.trans
        (add_le_add fM (hdiff.trans (mul_le_mul_of_nonneg_left xM K.2)))))
      _ = ((K:ℝ)+2)*m := by ring
  · have widen : d+(K:ℝ)*d≤((K:ℝ)+2)*d := by
      calc
        d+(K:ℝ)*d ≤ d+(K:ℝ)*d+d := le_add_of_nonneg_right dn
        _ = _ := by ring
    exact max_le ((xd.trans (le_add_of_nonneg_right (mul_nonneg K.2 dn))).trans widen)
      ((fr.trans (add_le_add gd (hdiff.trans (mul_le_mul_of_nonneg_left xd K.2)))).trans widen)

private theorem shear_ball_dimension {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {K : ℝ≥0}
    (lip : LipschitzWith K (fun x => g x-f x)) {I : Set ℝ} {x : ℝ} (hx : x∈interior I)
    (hI : Bornology.IsBounded I) {q L : ℝ} (qp : 0<q) (q1 : q<1)
    (rate : Tendsto (fun n : ℕ => -Real.log (graphSquareMass f x (q^n)).toReal/n) atTop (𝓝 L)) :
    let μ := functionGraphMeasure g I
    let z := (⟨x,g x⟩ : ℂ)
    Tendsto (fun r : ℝ => Real.log (μ (ball z r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 (L/(-Real.log q))) := by
  intro μ z
  let G (w : ℝ) := (⟨w,g w⟩ : ℂ)
  have cg : Continuous G := by
    simp only [G,Complex.mk_eq_add_mul_I]
    exact Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  have ip := Measure.measure_pos_of_mem_nhds volume (mem_interior_iff_mem_nhds.1 hx)
  have fin := (hI.measure_lt_top (μ := volume)).ne
  letI : IsProbabilityMeasure μ := ⟨by
    change ((Measure.map G ((volume I)⁻¹ • volume.restrict I)) univ)=1
    simp only [μ,functionGraphMeasure,Measure.map_apply cg.measurable MeasurableSet.univ,preimage_univ,
      Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,ENNReal.inv_mul_cancel ip.ne' fin]⟩
  let c := (volume I).toReal⁻¹
  have cp : 0<c := inv_pos.2 (ENNReal.toReal_pos ip.ne' fin)
  let C : ℝ := K+2
  have Cp : 0<C := by dsimp [C]; positivity
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one qp.le q1).eventually_lt_const (inv_pos.2 Cp)).exists
  let R := q^j
  have Rp : 0<R := pow_pos qp j
  have small : C*R≤1 := by simpa only [mul_inv_cancel₀ Cp.ne'] using mul_le_mul_of_nonneg_left hj.le Cp.le
  let B (n : ℕ) := closedBall z (R*q^n)
  let S (n : ℕ) := {y : ℝ | |y-x|≤q^n ∧ |f y-f x|≤q^n}
  have eq (n : ℕ) : (μ (B n)).toReal=c*(volume ((G ⁻¹' B n)∩I)).toReal := by
    change ((Measure.map G ((volume I)⁻¹ • volume.restrict I)) (B n)).toReal=_
    rw [Measure.map_apply cg.measurable measurableSet_closedBall,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply (cg.measurable measurableSet_closedBall),ENNReal.toReal_mul,ENNReal.toReal_inv]
  have bp (n : ℕ) : 0<μ (B n) := by
    have nh : (G ⁻¹' B n)∩I∈𝓝 x := inter_mem ((cg.continuousAt (x := x)).eventually (closedBall_mem_nhds _ (mul_pos Rp (pow_pos qp n)))) (mem_interior_iff_mem_nhds.1 hx)
    apply (ENNReal.toReal_pos_iff.1 ?_).1
    rw [eq]; exact mul_pos cp (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume nh).ne'
      ((hI.subset inter_subset_right).measure_lt_top (μ := volume)).ne)
  apply dimension_of_geometric_rate μ z Rp qp q1 bp
  obtain ⟨δ,dp,ins⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have pair : ∀ᶠ n : ℕ in atTop, S (n+(j+j))⊆(G ⁻¹' B n)∩I ∧ (G ⁻¹' B n)∩I⊆S n := by
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one qp.le q1).eventually_lt_const dp] with n hn
    have a : q^(n+(j+j))=R*(R*q^n) := by simp only [pow_add,R]; ring
    have cut : C*(R*q^n)≤q^n := by simpa only [←mul_assoc,one_mul] using mul_le_mul_of_nonneg_right small (pow_nonneg qp.le n)
    have cut' : C*(R*(R*q^n))≤R*q^n := by simpa only [←mul_assoc,one_mul] using mul_le_mul_of_nonneg_right small (mul_nonneg Rp.le (pow_nonneg qp.le n))
    constructor
    · intro y hy
      have inside : |y-x|<δ := (hy.1.trans (pow_le_pow_of_le_one qp.le q1.le (Nat.le_add_right ..))).trans_lt hn
      refine ⟨?_,ins inside⟩
      exact ((shear_distances lip x y).1.trans (mul_le_mul_of_nonneg_left (max_le hy.1 hy.2) Cp.le)).trans (a ▸ cut')
    · rintro y ⟨hy,_⟩
      have h := (shear_distances lip x y).2.trans ((mul_le_mul_of_nonneg_left (show dist (G y) z≤R*q^n from hy) Cp.le).trans cut)
      exact max_le_iff.1 h
  let v (n : ℕ) := (graphSquareMass f x (q^n)).toReal
  have vp (n : ℕ) : 0<v n := graphSquareMass_pos hf x (pow_pos qp _)
  have hilo := shifted_normalized_rate v vp cp rate (j+j)
  have lo := shifted_normalized_rate v vp cp rate 0
  simp only [Nat.add_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hilo
  · filter_upwards [pair] with n h
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply neg_le_neg
    apply Real.log_le_log (ENNReal.toReal_pos (bp n).ne' (measure_ne_top μ _))
    rw [eq]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ENNReal.toReal_pos_iff.1 (vp n)).2.ne (measure_mono h.2)) cp.le
  · filter_upwards [pair] with n h
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply neg_le_neg
    apply Real.log_le_log (mul_pos cp (vp _))
    rw [eq]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ((hI.subset inter_subset_right).measure_lt_top (μ := volume)).ne (measure_mono h.1)) cp.le

/-- The same phase and the same full set of horizontal inputs work for
every bounded interval and for any Lipschitz shear of the height. -/
theorem exact_graph_of_square_rate {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {K : ℝ≥0}
    (lip : LipschitzWith K (fun x => g x-f x)) {q L : ℝ} (qp : 0<q) (q1 : q<1)
    (rate : ∀ᵐ x : ℝ ∂volume, Tendsto (fun n : ℕ => -Real.log (graphSquareMass f x (q^n)).toReal/n) atTop (𝓝 L))
    {I : Set ℝ} (hc : I.OrdConnected) (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    ExactDimensional (functionGraphMeasure g I) (L/(-Real.log q)) := by
  let G (x : ℝ) := (⟨x,g x⟩ : ℂ)
  have cg : Continuous G := by
    simp only [G,Complex.mk_eq_add_mul_I]
    exact Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  have emb := cg.measurableEmbedding (fun _ _ h => congrArg Complex.re h)
  apply emb.ae_map_iff.mpr
  apply Measure.ae_smul_measure
  apply (ae_restrict_iff' hc.measurableSet).mpr
  have pt (u : ℝ) : ∀ᵐ x : ℝ ∂volume, x≠u := by apply ae_iff.mpr; simp
  filter_upwards [rate,pt (sInf I),pt (sSup I)] with x lim left right
  intro hx
  have ends := subset_Icc_csInf_csSup hI.bddBelow hI.bddAbove hx
  have sub := (show IsConnected I from ⟨hi.mono interior_subset,hc.isPreconnected⟩).Ioo_csInf_csSup_subset hI.bddBelow hI.bddAbove
  have interior := (interior_maximal sub isOpen_Ioo) ⟨lt_of_le_of_ne ends.1 left.symm,lt_of_le_of_ne ends.2 right⟩
  exact shear_ball_dimension hf hg lip interior hI qp q1 lim

end Takagi
