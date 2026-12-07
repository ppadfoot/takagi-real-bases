import Takagi.ConjugateSampling

/-! Differentiability of the full difference of the two physical heights.
A displacement may leave its original crossing piece. The quotient for a
level outside its knot-free neighbourhood is controlled by the amplitude
of the conjugate translation divided by that neighbourhood's radius. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

private theorem series_difference_derivative {b lam k d a : ℝ} (lp : 0 ≤ lam)
    (h1 : lam < 1) (kp : 0 < k) (hd : 0 < d) (ap : 0 ≤ a) (fast : a*k<1)
    (U W : ℕ → ℝ) (N : ℕ)
    (amp : ∀ h j, |term b lam W j h-term b lam U j h| ≤ a^j)
    (clear : ∀ j h, k^j*|h| < d →
      ⌊2*(W j+b^j*h)⌋=⌊2*W j⌋ ∧ ⌊2*(U j+b^j*h)⌋=⌊2*U j⌋)
    (tail : ∀ j ≥ N, tentSlope (W j)=tentSlope (U j)) :
    HasDerivAt (fun h => series b lam W h-series b lam U h)
      (∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (W j)-tentSlope (U j))) 0 := by
  let f h j := term b lam W j h-term b lam U j h
  let slope j := (b*lam)^j*(tentSlope (W j)-tentSlope (U j))
  let diff h j := (f h j-f 0 j)/h
  have sm h : Summable (f h) := (summable_term lp h1 b W h).sub (summable_term lp h1 b U h)
  have ss : Summable (fun j => |slope j|) := summable_of_ne_finset_zero (s := Finset.range N)
    (fun j hj => by simp [slope,tail j (by simpa using hj)])
  have near (j : ℕ) {h : ℝ} (nz : h ≠ 0) (hh : k^j*|h| < d) : diff h j = slope j := by
    obtain ⟨cw,cu⟩ := clear j h hh
    have piece (V : ℕ → ℝ) (yes : ⌊2*(V j+b^j*h)⌋=⌊2*V j⌋) :
        term b lam V j h-term b lam V j 0=lam^j*(tentSlope (V j)*(b^j*h)) := by
      rw [term,term,mul_zero,zero_add,←mul_sub,add_comm (b^j*h),tent_increment_on_piece _ _ yes,
        add_sub_cancel_left]
    dsimp [diff,f,slope]
    rw [div_eq_iff nz,mul_pow]
    linear_combination piece W cw - piece U cu
  have each (j : ℕ) : Tendsto (fun h => diff h j) (𝓝[≠] 0) (𝓝 (slope j)) := by
    have small : ∀ᶠ h : ℝ in 𝓝 0, k^j*|h| < d :=
      (isOpen_lt (continuous_const.mul continuous_abs) continuous_const).mem_nhds (by simpa using hd)
    apply tendsto_const_nhds.congr'
    filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h hh nz
    exact (near j nz hh).symm
  have bound : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ j, ‖diff h j‖ ≤ |slope j|+(2/d)*(a*k)^j := by
    filter_upwards [self_mem_nhdsWithin] with h hn
    have nz : h ≠ 0 := hn
    intro j
    by_cases small : k^j*|h|<d
    · rw [near j nz small,Real.norm_eq_abs]; exact le_add_of_nonneg_right (by positivity)
    have hh := le_of_not_gt small
    have bd : |f h j-f 0 j| ≤ ((2/d)*a^j)*(k^j*|h|) := calc
      _ ≤ |f h j|+|f 0 j| := abs_sub _ _
      _ ≤ a^j+a^j := add_le_add (amp h j) (amp 0 j)
      _ = ((2/d)*a^j)*d := by field_simp; ring
      _ ≤ _ := by gcongr
    have sharp : ‖diff h j‖ ≤ (2/d)*(a*k)^j := by
      change |(f h j-f 0 j)/h| ≤ _
      rw [abs_div,div_le_iff₀ (abs_pos.mpr nz),mul_pow]
      linarith only [show ((2/d)*a^j)*(k^j*|h|) = 2/d*(a^j*k^j)*|h| by ring,bd]
    exact sharp.trans (le_add_of_nonneg_left (abs_nonneg _))
  have limit := tendsto_tsum_of_dominated_convergence
    (ss.add ((summable_geometric_of_lt_one (mul_nonneg ap kp.le) fast).mul_left (2/d))) each bound
  have tsumS : ∑' j, slope j = ∑ j ∈ Finset.range N, slope j :=
    tsum_eq_sum (fun j hj => by simp [slope,tail j (by simpa using hj)])
  have val h : ∑' j, f h j = series b lam W h-series b lam U h :=
    (summable_term lp h1 b W h).tsum_sub (summable_term lp h1 b U h)
  apply hasDerivAt_iff_tendsto_slope_zero.2
  rw [tsumS] at limit
  apply limit.congr'
  exact Eventually.of_forall fun h => by
    change (∑' j, (f h j-f 0 j)/h) = _
    rw [tsum_div_const,(sm h).tsum_sub (sm 0),val,val,div_eq_inv_mul]
    simp only [zero_add,smul_eq_mul]

/-- For a fast physical real conjugate, the complete height difference
has a derivative in unrestricted horizontal displacements. Any valid
future cutoff gives exactly the same physical slope. -/
theorem conjugate_height_difference_derivative {b lam c : ℝ} (hb : 1<b)
    (hs : b⁻¹<lam) (h1 : lam<1) (fast : b*(lam*|c|)<1)
    (w : ℝ) (hw : |w|≤1)
    (physical : (fun j : ℤ => ((c^j*w:ℝ):PhaseCircle)) ∈ orbitGroup b)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ N : ℕ,
      (∀ j ≥ N, conjugateCrossingCode b c w (fun n => phaseLift (V n)) 0 j=Sum.inl ()) →
      HasDerivAt (fun h => torusHeight b lam (V+T) h-torusHeight b lam V h)
        (realConjugateSlope b lam c V N w) 0 := by
  intro T
  have b0 := zero_lt_one.trans hb
  have lp := (inv_pos.mpr b0).trans hs
  let a := lam*|c|
  have ap : 0 ≤ a := mul_nonneg lp.le (abs_nonneg c)
  obtain ⟨q,hq,q1⟩ := exists_between fast
  have qp := (mul_nonneg b0.le ap).trans_lt hq
  let k := b/q
  have kp : 0<k := div_pos b0 qp
  have ak : a*k<1 := by
    change a*(b/q)<1
    rw [←mul_div_assoc,div_lt_one qp,mul_comm]; exact hq
  have future := stationary_scaled_avoids_knots b0.ne' qp.le q1 μ inv (fun n => (n:ℤ))
    (fun n => q^n) (fun n => (abs_of_pos (pow_pos qp n)).le)
  have past := stationary_past_avoids_knots hb μ inv
  have shift := (inv ⟨T,physical⟩).quasiMeasurePreserving
  filter_upwards [future,shift.ae future,past,shift.ae past] with V fu fw pu pw
  intro N cut
  let U (j : ℤ) := phaseLift (V j)
  let W (j : ℤ) := phaseLift ((V+T) j)
  have circle (j : ℕ) : (W j:PhaseCircle)=((U j+c^j*w:ℝ):PhaseCircle) := by
    rw [AddCircle.coe_add,(phaseLift_spec _).2,(phaseLift_spec _).2]; rfl
  have slopes (j : ℕ) := slope_of_circle_eq (circle j)
  obtain ⟨du,du0,hu⟩ := fu
  obtain ⟨dw,dw0,hw'⟩ := fw
  have clear (j : ℕ) (h : ℝ) (small : k^j*|h| < min du dw) :
      ⌊2*(W j+b^j*h)⌋=⌊2*W j⌋ ∧ ⌊2*(U j+b^j*h)⌋=⌊2*U j⌋ := by
    have e : q^j*(k^j*h)=b^j*h := by dsimp [k]; rw [←mul_assoc,←mul_pow,mul_div_cancel₀ _ qp.ne']
    have near : |k^j*h| < min du dw := by rwa [abs_mul,abs_of_pos (pow_pos kp _)]
    simpa only [e] using And.intro (hw' _ (lt_min_iff.mp near).2 j) (hu _ (lt_min_iff.mp near).1 j)
  have amp (h : ℝ) (j : ℕ) :
      |term b lam (fun n => W n) j h-term b lam (fun n => U n) j h| ≤ a^j := by
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 (circle j))
    have hi' : (i:ℝ)=W j-(U j+c^j*w) := by simpa [zsmul_eq_mul] using hi
    let x := b^j*h+U j
    have eq : b^j*h+W j=(x+c^j*w)+(i:ℝ) := by dsimp [x]; linarith
    have lip := tent_lipschitz.dist_le_mul (x+c^j*w) x
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,add_sub_cancel_left] at lip
    simp only [term,eq,tent_add_int,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg lp.le j)]
    change lam^j*|tent (x+c^j*w)-tent x| ≤ (lam*|c|)^j
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg lp.le j)
    exact lip.trans (by rw [abs_mul,abs_pow]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg c) _) hw)
  have tail (j : ℕ) (hj : N ≤ j) : tentSlope (W j)=tentSlope (U j) := by
    have C := cut j hj
    simp only [conjugateCrossingCode,mul_zero,add_zero] at C
    split_ifs at C with same
    rw [slopes]; dsimp only [U]; simp only [tentSlope,same]
  let S := ∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (W j)-tentSlope (U j))
  have der : HasDerivAt (fun h => series b lam (fun n => W n) h-series b lam (fun n => U n) h) S 0 :=
    series_difference_derivative lp.le h1 kp (lt_min du0 dw0) ap ak _ _ N amp clear tail
  let B := pastSlopeValue (b*lam)⁻¹ W-pastSlopeValue (b*lam)⁻¹ U
  have slope : realConjugateSlope b lam c V N w=S+B := by
    rw [realConjugateSlope_eq_height_coefficient]
    dsimp only [S,B]
    simp only [slopes]; dsimp only [W,U]; ring
  obtain ⟨u,up,uu⟩ := pu
  obtain ⟨v,vp,vv⟩ := pw
  have localEq : ∀ᶠ h : ℝ in 𝓝 0,
      torusHeight b lam (V+T) h-torusHeight b lam V h =
      ((series b lam (fun n => W n) h-series b lam (fun n => U n) h)-
      (series b lam (fun n => W n) 0-series b lam (fun n => U n) 0))+B*h := by
    have small : ∀ᶠ h : ℝ in 𝓝 0, |h|<min u v :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using lt_min up vp)
    filter_upwards [small] with h hh
    have liftW : (fun j => (W j : PhaseCircle))=V+T := funext fun _ => (phaseLift_spec _).2
    have liftU : (fun j => (U j : PhaseCircle))=V := funext fun _ => (phaseLift_spec _).2
    rw [←liftW,torusHeight_of_real,←liftU,torusHeight_of_real,
      height_on_clear_past hb hs h1 W h (vv h (lt_min_iff.mp hh).2),
      height_on_clear_past hb hs h1 U h (uu h (lt_min_iff.mp hh).1)]
    dsimp only [B]; ring
  rw [slope]
  have line : HasDerivAt (fun h : ℝ => B*h) B 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul B
  exact ((der.sub_const _).add line).congr_of_eventuallyEq localEq

/-- At the golden ratio, one measurable derivative of the full two-sided
height difference gives a nonatomic probability supported on its
essential direction set. -/
theorem golden_stationary_external_derivative {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws goldenRatio) :
    let b := goldenRatio
    let c := goldenConj
    let μ := (η : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ᵐ V ∂μ,
        HasDerivAt (fun h => torusHeight b lam (V+(fun j : ℤ => ((c^j*w:ℝ):PhaseCircle))) h-
          torusHeight b lam V h) (A (V,w)) 0) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) := by
  intro b c μ
  have hc : |c| < 1 := abs_lt.2 ⟨neg_one_lt_goldConj,goldConj_neg.trans zero_lt_one⟩
  have lp := (inv_pos.mpr gold_pos).trans hs
  have bp := mul_pos gold_pos lp
  obtain ⟨cut,mc,good⟩ := crossing_cutoff b c
  let A (p : PhaseSpace × ℝ) := realConjugateSlope b lam c p.1 (cut p.1) p.2
  refine ⟨A,measurable_realConjugateSlope (inv_pos.mpr bp).le
    ((inv_lt_one₀ bp).2 ((inv_lt_iff_one_lt_mul₀' gold_pos).1 hs)) mc,?_,?_⟩
  · intro w hw
    have fast : goldenRatio*(lam*|goldenConj|)<1 := by
      rw [abs_of_neg goldConj_neg]
      calc
        _ = -(goldenRatio*goldenConj)*lam := by ring
        _ < 1 := by simpa [gold_mul_goldConj] using h1
    have phys : (fun j : ℤ => ((c^j*w:ℝ):PhaseCircle)) ∈ orbitGroup b := by
      have bridge (j : ℤ) : (((w:ℂ)*(goldenConj:ℂ)^j).re) = goldenConj^j*w := by
        rw [←Complex.ofReal_zpow,←Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
      simpa only [bridge,c,b] using golden_conjugate_phases (w:ℂ)
    filter_upwards [conjugate_height_difference_derivative one_lt_gold hs h1 fast w hw phys
      η stat.2,
      conjugate_future_crossings_finite gold_pos.ne' hc _ stat.2] with V der ok
    exact der (cut V) (fun j hj => good V ok j hj w hw)
  · filter_upwards [conjugate_slope_support one_lt_gold hs hc goldenConj_powers_irrational
      η stat.2] with V H
    exact H (cut V)

theorem golden_external_height_derivative {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let c := goldenConj
    let μ := (physicalHaar b : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ᵐ V ∂μ,
        HasDerivAt (fun h => torusHeight b lam (V+(fun j : ℤ => ((c^j*w:ℝ):PhaseCircle))) h-
          torusHeight b lam V h) (A (V,w)) 0) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) :=
  golden_stationary_external_derivative hs h1 (physicalHaar goldenRatio) (physicalHaar_stationary one_lt_gold)

end Takagi
