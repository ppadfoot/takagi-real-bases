import Takagi.Oscillation
import Takagi.MassDistribution

/-! A direct Hausdorff lower bound strictly greater than one. The sharp
oscillation forces a fixed fraction of descendants to miss a narrow strip
throughout a positive proportion of the scales. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

private theorem grid_cell {l s t : ℝ} {A : ℕ} (hA : 0 < A) (hs : 0 < s)
    (ht : t ∈ Ico l (l+s)) : ∃ i : Fin A,
      t ∈ Ico (l+i.val*(s/A)) (l+i.val*(s/A)+s/A) := by
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  have hstep := div_pos hs ha
  let z := (t-l)/(s/A)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ht.1) hstep.le
  have hza : z < A := by
    apply (div_lt_iff₀ hstep).mpr
    rw [show (A:ℝ)*(s/A) = s by field_simp]; linarith [ht.2]
  let i : Fin A := ⟨⌊z⌋₊,(Nat.floor_lt hz).mpr hza⟩
  refine ⟨i,?_,?_⟩
  · have hh := (le_div_iff₀ hstep).mp (Nat.floor_le hz)
    change ↑⌊z⌋₊*(s/A) ≤ t-l at hh
    change l+↑⌊z⌋₊*(s/A) ≤ t; linarith
  · have hh := (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one z)
    change t < l+↑⌊z⌋₊*(s/A)+s/A; linarith

/-- Removing at least one of A equal children per generation bounds the surviving length. -/
theorem recursive_strip_bound {A : ℕ} (hA : 2 ≤ A) (E : Set ℝ)
    (n : ℕ) {s : ℝ} (hs : 0 < s)
    (holes : ∀ j : ℕ, j < n → ∀ l : ℝ, ∃ i : Fin A,
      E ∩ Ico (l+i.val*(s/(A:ℝ)^(j+1))) (l+i.val*(s/(A:ℝ)^(j+1)) + s/(A:ℝ)^(j+1)) = ∅)
    (l : ℝ) : volume (E ∩ Ico l (l+s)) ≤ ENNReal.ofReal (s*(((A:ℝ)-1)/A)^n) := by
  classical
  have ha : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hqa : 0 ≤ ((A:ℝ)-1)/A := div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ A by omega))) ha.le
  induction n generalizing s l with
  | zero => simpa [Real.volume_Ico] using
      (measure_mono (inter_subset_right : E ∩ Ico l (l+s) ⊆ Ico l (l+s)) : _ ≤ volume _)
  | succ n ih =>
    let w := s / A
    have hw : 0 < w := div_pos hs ha
    let B (i : Fin A) := E ∩ Ico (l+i.val*w) (l+i.val*w+w)
    obtain ⟨i₀,hi₀⟩ := holes 0 (Nat.zero_lt_succ n) l
    have empty : B i₀ = ∅ := by simpa [B,w] using hi₀
    have next (j : ℕ) (hj : j < n) (x : ℝ) : ∃ i : Fin A,
        E ∩ Ico (x+i.val*(w/(A:ℝ)^(j+1))) (x+i.val*(w/(A:ℝ)^(j+1)) + w/(A:ℝ)^(j+1)) = ∅ := by
      have e : w/(A:ℝ)^(j+1) = s/(A:ℝ)^(j+1+1) := by
        dsimp [w]; rw [div_div,pow_succ (A:ℝ) (j+1),mul_comm]
      rw [e]; exact holes (j+1) (by omega) x
    have bound (i : Fin A) := ih hw next (l+i.val*w)
    have cover : E ∩ Ico l (l+s) ⊆ ⋃ i : Fin A, B i := by
      intro t ht; obtain ⟨i,hi⟩ := grid_cell (by omega : 0 < A) hs ht.2
      exact mem_iUnion.mpr ⟨i,ht.1,hi⟩
    let q := ((A:ℝ)-1)/A
    calc
      _ ≤ ∑ i : Fin A, volume (B i) := (measure_mono cover).trans (measure_iUnion_fintype_le _ _)
      _ = ∑ i ∈ Finset.univ.erase i₀, volume (B i) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),empty,measure_empty,add_zero]
      _ ≤ ∑ _i ∈ Finset.univ.erase i₀, ENNReal.ofReal (w*q^n) := Finset.sum_le_sum (fun i _ => bound i)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i₀),Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ A),Nat.cast_one,pow_succ]
        dsimp [w,q]; ring

/-- Two-sided oscillation creates a whole missing child for every thin horizontal strip. -/
theorem oscillation_strip_hole {ι : Type*} {F : ι → ℝ → ℝ} {a c C r₀ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (osc : ∀ (θ : ι) (x r : ℝ), 0 < r → r ≤ r₀ →
      (∃ u : ℝ, |u| ≤ r ∧ c*r^a ≤ |F θ (x+u)-F θ x|) ∧
      (∀ u : ℝ, |u| ≤ r → |F θ (x+u)-F θ x| ≤ C*r^a)) :
    ∃ (A : ℕ) (κ : ℝ), 2 ≤ A ∧ 0 < κ ∧ ∀ (θ : ι) (y l s r : ℝ),
      0 < s → s ≤ r₀ → r ≤ κ*s^a → ∃ i : Fin A,
        {t | |F θ t - y| ≤ r} ∩
          Ico (l+i.val*(s/A)) (l+i.val*(s/A) + s/A) = ∅ := by
  let κ := c*(1/4:ℝ)^a/8
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hlim : Tendsto (fun n : ℕ => C*((n:ℝ)⁻¹)^a) atTop (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const ha.le).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,Real.zero_rpow ha.ne',mul_zero] using hh.const_mul C
  obtain ⟨A,hA,hsmall⟩ := (eventually_ge_atTop 2 |>.and (hlim.eventually (gt_mem_nhds hk))).exists
  have ha1 : 1 ≤ (A:ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have hA0 := zero_lt_one.trans_le ha1
  refine ⟨A,κ,hA,hk,?_⟩
  intro θ y l s r hs hs' hr
  let x := l+s/2
  obtain ⟨u,hu,hu'⟩ := (osc θ x (s/4) (by positivity) (by linarith)).1
  have hpower : c*(s/4)^a = 8*κ*s^a := by
    rw [show s/4 = (1/4)*s by ring,Real.mul_rpow (by norm_num) hs.le]; dsimp [κ]; ring
  rw [hpower] at hu'
  have exist_t : ∃ t ∈ Ico l (l+s), 4*κ*s^a ≤ |F θ t-y| := by
    by_cases h : 4*κ*s^a ≤ |F θ x-y|
    · exact ⟨x, ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩,h⟩
    · refine ⟨x+u, ⟨by dsimp [x]; linarith [(abs_le.mp hu).1],
          by dsimp [x]; linarith [(abs_le.mp hu).2]⟩,?_⟩
      have hh := abs_sub (F θ (x+u)-y) (F θ x-y)
      rw [sub_sub_sub_cancel_right] at hh
      linarith
  obtain ⟨t,ht,hty⟩ := exist_t
  obtain ⟨i,hi⟩ := grid_cell (by omega : 0 < A) hs ht
  refine ⟨i,Set.eq_empty_iff_forall_not_mem.mpr ?_⟩
  intro z hz
  obtain ⟨hzr,hz₁,hz₂⟩ := hz
  change |F θ z-y| ≤ r at hzr
  have hzt : |z-t| ≤ s/A := by
    rw [abs_le]; constructor <;> linarith [hi.1,hi.2]
  have hw := (osc θ t (s/A) (div_pos hs hA0)
    ((div_le_self hs.le ha1).trans hs')).2 (z-t) hzt
  rw [show t+(z-t)=z by ring, div_eq_mul_inv, Real.mul_rpow hs.le (inv_nonneg.mpr hA0.le)] at hw
  change C*((A:ℝ)⁻¹)^a < κ at hsmall
  have hsm := mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hs a)
  have tri := abs_sub (F θ t-F θ z) (y-F θ z)
  rw [sub_sub_sub_cancel_right,abs_sub_comm (F θ t) (F θ z),abs_sub_comm y (F θ z)] at tri
  linarith [show 0 < κ*s^a by positivity,
    show C*(s^a*((A:ℝ)⁻¹)^a) = C*((A:ℝ)⁻¹)^a*s^a by ring]

/-- A common power gain for the lengths of square preimages. The center of
the square need not lie on the graph. The decay parameters and the threshold
are uniform in the chosen phase. -/
private theorem geometric_square_gain {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ p q : ℝ, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (θ : ℕ → ℝ) (z : ℂ), volume (graphMap b lam θ ⁻¹' ball z (p^n)) ≤
        ENNReal.ofReal (2*(p*q)^n) := by
  let a := -Real.log lam / Real.log b
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have ha : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hl h1)) (Real.log_pos hb)
  have ha1 : a < 1 := by
    apply (div_lt_one (Real.log_pos hb)).mpr
    have hh := Real.log_lt_log (inv_pos.mpr hb0) hs
    rw [Real.log_inv] at hh
    linarith
  obtain ⟨c,C,r₀,hc,hC,hr₀,osc⟩ := tent_series_oscillation hb hs h1
  obtain ⟨A,κ,hA,hk,hole⟩ := oscillation_strip_hole (a:=a) ha hc osc
  have ha2 : 2 ≤ (A:ℝ) := by exact_mod_cast hA
  have ha0 : 0 < (A:ℝ) := by linarith
  let q := ((A:ℝ)-1)/A
  have hq : 0 < q := div_pos (by linarith) ha0
  have hq1 : q < 1 := (div_lt_one ha0).mpr (by linarith)
  have hlim : Tendsto (fun p : ℝ => p^(1-a)*(A:ℝ)^a) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun p : ℝ => p^(1-a)*(A:ℝ)^a) :=
      (Real.continuous_rpow_const (sub_nonneg.mpr ha1.le)).mul continuous_const
    simpa only [Real.zero_rpow (sub_pos.mpr ha1).ne',zero_mul] using
      (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have tiny : ∀ᶠ p : ℝ in 𝓝[>] 0, p ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨p,hp01,hpQ⟩ := (tiny.and (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists
  have hp := hp01.1
  let u := p/A
  have hu : 0 < u := div_pos hp ha0
  have ratio : p/u^a = p^(1-a)*(A:ℝ)^a := by
    dsimp [u]; rw [Real.rpow_sub hp,Real.rpow_one,Real.div_rpow hp.le ha0.le]
    field_simp
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp.le (Real.rpow_nonneg hu.le a))
    (ratio.trans_lt hpQ)
  have hpn := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp01.2
  refine ⟨p,q,hp,hp01.2,hq,hq1,?_⟩
  filter_upwards [hg.eventually (gt_mem_nhds hk), hpn.eventually (gt_mem_nhds (half_pos hr₀))] with n hn hn'
  intro θ z
  let s := 2*p^n
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hsr : s ≤ r₀ := by dsimp [s]; linarith
  have hmin : p^n ≤ κ*(u^n)^a := by
    rw [div_pow] at hn
    rw [← Real.rpow_pow_comm hu.le]
    exact ((div_lt_iff₀ (pow_pos (Real.rpow_pos_of_pos hu a) _)).mp hn).le
  let E := {t : ℝ | |series b lam θ t - z.im| ≤ p^n}
  have holes (j : ℕ) (hj : j < n) (l : ℝ) := by
    have w0 : 0 < s/(A:ℝ)^j := div_pos hs0 (pow_pos ha0 _)
    have wle : s/(A:ℝ)^j ≤ s := div_le_self hs0.le (one_le_pow₀ (by linarith : 1 ≤ (A:ℝ)))
    have minw : u^n ≤ s/(A:ℝ)^j := by
      rw [show u^n = p^n/(A:ℝ)^n by rw [← div_pow]]
      apply (div_le_div_of_nonneg_left (pow_nonneg hp.le _) (pow_pos ha0 _) (pow_le_pow_right₀ (by linarith) hj.le)).trans
      apply div_le_div_of_nonneg_right _ (pow_nonneg ha0.le _)
      dsimp [s]; linarith [pow_pos hp n]
    have height_le := hmin.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg hu.le _) minw ha.le) hk.le)
    exact hole θ z.im l _ _ w0 (wle.trans hsr) height_le
  have H (j : ℕ) (hj : j < n) (l : ℝ) : ∃ i : Fin A, E ∩
      Ico (l+i.val*(s/(A:ℝ)^(j+1))) (l+i.val*(s/(A:ℝ)^(j+1))+s/(A:ℝ)^(j+1)) = ∅ := by
    simpa only [pow_succ,← div_div,E] using holes j hj l
  have cover : graphMap b lam θ ⁻¹' ball z (p^n) ⊆ E ∩ Ico (z.re-p^n) (z.re-p^n+s) := by
    intro t ht
    change ‖graphMap b lam θ t-z‖ < p^n at ht
    have hR := (Complex.abs_re_le_norm (graphMap b lam θ t-z)).trans_lt ht
    have hI := (Complex.abs_im_le_norm (graphMap b lam θ t-z)).trans_lt ht
    change |t-z.re| < p^n at hR
    refine ⟨hI.le,by linarith [(abs_lt.mp hR).1],?_⟩
    dsimp [s]; linarith [(abs_lt.mp hR).2]
  apply (measure_mono cover).trans
  simpa only [s,q,mul_pow,mul_assoc] using recursive_strip_bound hA E n hs0 H (z.re-p^n)

/-- A Frostman estimate with exponent strictly greater than one at every
center. The exponent is common to all phases and intervals. The radius
cutoff can depend on the input interval, and is uniform in the center. -/
theorem tent_graphMeasure_power_gain {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ d : ℝ, 1 < d ∧ ∀ (θ : ℕ → ℝ) (I : Set ℝ), (interior I).Nonempty →
      Bornology.IsBounded I → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z : ℂ,
        ((graphMeasure b lam θ I) (ball z r)).toReal ≤ r^d := by
  obtain ⟨p,q,hp,hp1,hq,hq1,geo⟩ := geometric_square_gain hb hs h1
  have pq : p*q < p^(1:ℝ) := by rw [Real.rpow_one]; exact mul_lt_of_lt_one_right hp hq1
  have dnear := ((Real.continuous_const_rpow hp.ne').tendsto (1:ℝ)).mono_left
    (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
  have larger : ∀ᶠ d : ℝ in 𝓝[>] 1, 1 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hgain⟩ := (larger.and (dnear.eventually (lt_mem_nhds pq))).exists
  have hd0 := zero_lt_one.trans hd
  have hpd := Real.rpow_pos_of_pos hp d
  have ratio := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (mul_nonneg hp.le hq.le) hpd.le) ((div_lt_one hpd).mpr hgain)
  refine ⟨d,hd,?_⟩
  intro θ I hi hI
  have hfin := (hI.measure_lt_top (μ:=volume)).ne
  have hvol := (Measure.measure_pos_of_nonempty_interior volume hi).ne'
  let m := ((volume I)⁻¹).toReal
  have hm : 0 < m := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hfin) (ENNReal.inv_ne_top.mpr hvol)
  let μ := graphMeasure b lam θ I
  have hl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  letI : IsProbabilityMeasure μ := graphMeasure_probability hl.le h1 θ hi hI
  have hg (n : ℕ) (hn : ∀ (θ : ℕ → ℝ) (z : ℂ), volume (graphMap b lam θ ⁻¹' ball z (p^n)) ≤
      ENNReal.ofReal (2*(p*q)^n)) (z : ℂ) : (μ (ball z (p^n))).toReal ≤ m*(2*(p*q)^n) := by
    let B := graphMap b lam θ ⁻¹' ball z (p^n)
    have hB : MeasurableSet B := (graphMap_continuous hl.le h1 b θ).measurable isOpen_ball.measurableSet
    have H : volume (B ∩ I) ≤ ENNReal.ofReal (2*(p*q)^n) :=
      (measure_mono inter_subset_left).trans (hn θ z)
    change ((graphMeasure b lam θ I) _).toReal ≤ _
    rw [graphMeasure,Measure.map_apply (graphMap_continuous hl.le h1 b θ).measurable isOpen_ball.measurableSet,
      Measure.smul_apply,Measure.restrict_apply hB,smul_eq_mul,ENNReal.toReal_mul]
    apply mul_le_mul_of_nonneg_left _ hm.le
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ 2*(p*q)^n by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  have sample : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, (μ (ball z (p^n))).toReal ≤ (p^(n+1))^d := by
    filter_upwards [geo,ratio.eventually (gt_mem_nhds (div_pos hpd (show 0 < m*2 by positivity)))] with n hn ht
    intro z
    apply (hg n hn z).trans
    rw [div_pow] at ht
    have h := (div_lt_div_iff₀ (pow_pos hpd n) (show 0 < m*2 by positivity)).mp ht
    rw [← Real.rpow_pow_comm hp.le,pow_succ]
    linarith only [show m*(2*(p*q)^n) = (p*q)^n*(m*2) by ring,h]
  obtain ⟨N,hN⟩ := eventually_atTop.mp sample
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hp N)] with r hr
  have hr1 := hr.2.le.trans (pow_le_one₀ hp.le hp1.le)
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hr.1 hr1 hp hp1
  have hn : N ≤ n := by
    by_cases h : N ≤ n
    · exact h
    · have hh := pow_le_pow_of_le_one hp.le hp1.le (show n+1 ≤ N by omega)
      exact ((not_lt_of_ge hh) (hlo.trans hr.2)).elim
  intro z
  exact ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (ball_subset_ball hhi))).trans
    (hN n hn z)).trans (Real.rpow_le_rpow (pow_nonneg hp.le _) hlo.le hd0.le)

/-- Every supercritical tent graph has Hausdorff dimension uniformly
separated from one for a fixed base and amplitude, on every set with
nonempty interior. This proof uses only the oscillation and strip counting. -/
theorem tent_graph_dim_strict_lower {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ d : ℝ, 1 < d ∧ ∀ (θ : ℕ → ℝ) (I : Set ℝ), (interior I).Nonempty →
      ENNReal.ofReal d ≤ dimH (graph b lam θ I) := by
  obtain ⟨d,hd,law⟩ := tent_graphMeasure_power_gain hb hs h1
  refine ⟨d,hd,?_⟩
  intro θ I hi
  obtain ⟨x,hx⟩ := hi
  obtain ⟨u,v,_,hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  let J := Icc u v
  have hj : (interior J).Nonempty := ⟨x,mem_interior_iff_mem_nhds.mpr hn⟩
  have hbd := (isCompact_Icc (a:=u) (b:=v)).isBounded
  have hl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  letI := graphMeasure_probability (b:=b) hl.le h1 θ hj hbd
  have hm : graphMeasure b lam θ J (graph b lam θ J) ≠ 0 :=
    (graphMeasure_self (b:=b) hl.le h1 θ hj hbd) ▸ one_ne_zero
  apply le_trans _ (dimH_mono (image_mono hsub) : dimH (graph b lam θ J) ≤ dimH (graph b lam θ I))
  apply le_dimH_of_lower_ball_law (μ:=graphMeasure b lam θ J) _ hm
  intro s _ hsd
  apply Eventually.of_forall
  intro z
  filter_upwards [law θ J hj hbd,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with r hr hr01
  exact (hr z).trans (Real.rpow_le_rpow_of_exponent_ge hr01.1 hr01.2.le hsd.le)

end Takagi
