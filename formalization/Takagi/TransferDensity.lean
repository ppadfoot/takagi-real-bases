import Takagi.BallTransfer
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Lebesgue differentiation for the graph measure turns uniform estimates
on the restricted input sets into full-measure lower local dimension bounds. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

private lemma dyadic_interpolate {μ : Measure ℂ} {T : Set ℂ} {c q : ℝ} (hc : 0<c) (hq : 0≤q)
    (sample : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
      2*μ (T ∩ closedBall z (c*((2:ℝ)^(n+1))⁻¹)) ≤
        ENNReal.ofReal ((c/2*((2:ℝ)^(n+1))⁻¹)^q)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z : ℂ,
      2*μ (T ∩ closedBall z r) ≤ ENNReal.ofReal (r^q) := by
  let t : ℝ := 1/2
  have ht : 0<t := by norm_num [t]
  have ht1 : t<1 := by norm_num [t]
  have id (n : ℕ) : ((2:ℝ)^(n+1))⁻¹=t^(n+1) := by simp [t,inv_pow]
  obtain ⟨N,hN⟩ := eventually_atTop.mp sample
  filter_upwards [Ioo_mem_nhdsGT (mul_pos (mul_pos hc ht) (pow_pos ht N))] with r hr
  let x := r/(c*t)
  have xp : 0<x := div_pos hr.1 (mul_pos hc ht)
  have xmax : x<t^N := (div_lt_iff₀ (mul_pos hc ht)).2 (by linarith [hr.2])
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near_of_lt_one xp (xmax.le.trans (pow_le_one₀ ht.le ht1.le)) ht ht1
  have index : N≤n := by
    by_contra! less
    have H := pow_le_pow_of_le_one ht.le ht1.le (show n+1≤N by omega)
    exact (not_lt_of_ge H) (lo.trans xmax)
  have high := (div_le_iff₀ (mul_pos hc ht)).1 hi
  have low := (lt_div_iff₀ (mul_pos hc ht)).1 lo
  intro z
  have raw := hN n index z
  rw [id] at raw
  apply (mul_le_mul_left' (measure_mono (inter_subset_inter_right _ (closedBall_subset_closedBall ?_))) 2).trans
    (raw.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hq)))
  · rw [pow_succ]; linarith
  · dsimp [t] at *; linarith

/-- Differentiation for an arbitrary finite graph measure. The factor two
and one extra dyadic step absorb the density and interpolation constants. -/
theorem ae_ball_bound_of_dyadic_restriction (μ : Measure ℂ) [IsFiniteMeasure μ] (T : Set ℂ)
    {c q : ℝ} (hc : 0<c) (hq : 0≤q)
    (sample : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
      2*μ (T ∩ closedBall z (c*((2:ℝ)^(n+1))⁻¹)) ≤
        ENNReal.ofReal ((c/2*((2:ℝ)^(n+1))⁻¹)^q)) :
    ∀ᵐ z ∂μ.restrict T, ∀ᶠ r : ℝ in 𝓝[>] 0, μ (ball z r) ≤ ENNReal.ofReal (r^q) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div μ T] with z density
  have fraction := density.eventually (lt_mem_nhds (by norm_num : (2:ℝ≥0∞)⁻¹<1))
  filter_upwards [fraction,dyadic_interpolate hc hq sample] with r ratio bound
  have part := (ENNReal.lt_div_iff_mul_lt (Or.inr (by simp)) (Or.inl (measure_ne_top μ _))).mp ratio
  have whole := mul_le_mul_left' part.le (2:ℝ≥0∞)
  rw [←mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul] at whole
  exact (measure_mono ball_subset_closedBall).trans (whole.trans (bound z))

/-- The factor 2 times the mass restricted by horizontal position is
controlled by the square estimate after the Lipschitz shear. -/
private lemma restricted_graph_sample {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (V : ℤ → ℝ) (I E : Set ℝ) (hi : 0<volume I) (me : MeasurableSet E)
    {A D β p q c : ℝ} (hD : 0<D) (hDA : D<A) (hβ : 0<β) (hc : 0<c)
    (hq : q<1-p*Real.log β/Real.log 2*(1/D-1/A))
    {C : ℝ≥0∞} (hC : C≠⊤)
    (box : ∀ z : ℂ, ∀ s>0, ∃ a v : ℝ,
      graphMap b lam (fun n => V n) ⁻¹' closedBall z (c*s) ⊆
        {x | x ∈ Ico a (a+s) ∧ height tent b lam V x ∈ Ico v (v+s)})
    (est : ∀ᶠ K : ℕ in atTop, ∀ a v : ℝ, let s := ((2:ℝ)^(K+1))⁻¹
      volume {x ∈ E | x ∈ Ico a (a+s) ∧ height tent b lam V x ∈ Ico v (v+s)} ≤
        C * ENNReal.ofReal (s*β^(p*((windowStop D K-windowStart A K:ℕ):ℝ)))) :
    ∀ᶠ K : ℕ in atTop, ∀ z : ℂ,
      2*(graphMeasure b lam (fun n => V n) I)
        ((Complex.re ⁻¹' E) ∩ closedBall z (c*((2:ℝ)^(K+1))⁻¹)) ≤
          ENNReal.ofReal ((c/2*((2:ℝ)^(K+1))⁻¹)^q) := by
  let m := (volume I)⁻¹
  have hf : 2*m*C≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hi.ne')) hC
  have power := window_power_bound hD hDA hβ hq (c := c/2) (by positivity)
    (C := (2*m*C).toReal) ENNReal.toReal_nonneg
  let θ (n : ℕ) := V n
  let G := graphMap b lam θ
  have mg : Measurable G := (graphMap_continuous ((inv_pos.mpr (zero_lt_one.trans hb)).trans hs).le h1 b θ).measurable
  filter_upwards [power,est] with K hpow sq
  intro z
  let s := ((2:ℝ)^(K+1))⁻¹
  obtain ⟨a,v,sub⟩ := box z s (by dsimp [s]; positivity)
  let T := (Complex.re ⁻¹' E) ∩ closedBall z (c*s)
  have mt : MeasurableSet T := (me.preimage Complex.continuous_re.measurable).inter measurableSet_closedBall
  have incl : (G ⁻¹' T) ∩ I ⊆ {x ∈ E | x ∈ Ico a (a+s) ∧ height tent b lam V x ∈ Ico v (v+s)} :=
    fun x hx => ⟨hx.1.1,sub hx.1.2⟩
  change 2*(Measure.map G (m • volume.restrict I)) T ≤ _
  rw [Measure.map_apply mg mt,Measure.smul_apply,Measure.restrict_apply (mg mt),smul_eq_mul]
  have H := (measure_mono (μ := volume) incl).trans (sq a v)
  apply (mul_le_mul_left' (mul_le_mul_left' H m) 2).trans
  rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_toReal hf,←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hpow

/-- The transfer bound for the full, one-sided graph measure and any prescribed
phase in the closed family. Only the stationary height estimate is assumed.
The conclusion holds at all sufficiently small radii about almost every point
on any bounded interval of positive length. -/
theorem tent_stationary_graph_ball_transfer {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ B>0, ∀ (β p : ℝ), 0<β → β≤1 → 0≤p → p<1 →
    ∀ (Y : Set PhaseSpace), IsClosed Y → MapsTo phaseShift Y Y →
    (∀ w : orbitGroup b, MapsTo (fun z : PhaseSpace => z+w.val) Y Y) →
    ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ Icc 0 1) →
    (∀ μ ∈ stationaryLawsOn b Y, ∀ᵐ z ∂ρ.prod (μ : Measure PhaseSpace), ∀ᶠ n in atTop,
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam z.2 y-torusHeight b lam z.2 z.1| ≤ (B+1)*lam^n}
        < ENNReal.ofReal (β^n/2)) →
    ∀ (V : ℤ → ℝ), (fun i => (V i:PhaseCircle)) ∈ Y → ∀ (I : Set ℝ),
      (interior I).Nonempty → Bornology.IsBounded I →
    ∀ q : ℝ, 0≤q → q < 1-p*Real.log β/Real.log 2*(1/Real.logb 2 lam⁻¹-1/Real.logb 2 b) →
      let μ := graphMeasure b lam (fun n => V n) I
      ∀ᵐ z ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, μ (ball z r) ≤ ENNReal.ofReal (r^q) := by
  obtain ⟨B,hB,exhaust⟩ := tent_stationary_square_exhaustion hb hs h1
  refine ⟨B,hB,?_⟩
  intro β p hβ hβ1 hp hp1 Y hc sh tr ρ _ unit localMass V hV I hi hI q hq hq' μ
  have bl := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bl).trans hs
  have hD := Real.logb_pos (by norm_num : (1:ℝ)<2) ((one_lt_inv₀ lp).2 h1)
  have hDA := (Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<2) (inv_pos.mpr lp) bl).2
    ((inv_lt_comm₀ lp bl).2 hs)
  letI : IsProbabilityMeasure μ := graphMeasure_probability lp.le h1 _ hi hI
  obtain ⟨c,cp,boxes⟩ := graph_ball_in_height_square hb hs h1
  obtain ⟨C,hC,full⟩ := exhaust β p hβ hβ1 hp hp1 Y hc sh tr ρ unit localMass
  choose E mono meas covers est using fun i : ℤ => full V hV i
  have part (i : ℤ) (N : ℕ) : ∀ᵐ z ∂μ, z.re ∈ E i N →
      ∀ᶠ r : ℝ in 𝓝[>] 0, μ (ball z r) ≤ ENNReal.ofReal (r^q) := by
    exact (ae_restrict_iff' ((meas i N).preimage Complex.continuous_re.measurable)).1
      (ae_ball_bound_of_dyadic_restriction μ _ cp hq (restricted_graph_sample hb hs h1 V I _
        (Measure.measure_pos_of_nonempty_interior volume hi) (meas i N) hD hDA hβ cp hq' hC (boxes V) (est i N)))
  have horiz : ∀ᵐ x ∂(volume : Measure ℝ), ∃ i : ℤ, ∃ N : ℕ, x ∈ E i N := by
    have H (i : ℤ) := (ae_restrict_iff' measurableSet_Ioc).1 (covers i)
    filter_upwards [ae_all_iff.2 H] with x test
    let i := ⌈x⌉-1
    have left := Int.ceil_lt_add_one x
    have right := Int.le_ceil x
    exact ⟨i,test i ⟨by dsimp [i]; push_cast; linarith,by dsimp [i]; push_cast; linarith⟩⟩
  have covered : ∀ᵐ z ∂μ, ∃ i : ℤ, ∃ N : ℕ, z.re ∈ E i N := by
    have event : MeasurableSet {z : ℂ | ∃ i : ℤ, ∃ N : ℕ, z.re ∈ E i N} := by
      simp only [setOf_exists]
      exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun N =>
        (meas i N).preimage Complex.continuous_re.measurable))
    change ∀ᵐ z ∂(Measure.map _ _), _
    rw [ae_map_iff (graphMap_continuous lp.le h1 b _).measurable.aemeasurable event]
    exact (Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).ae_le horiz
  filter_upwards [covered,ae_all_iff.2 (fun i => ae_all_iff.2 (part i))] with z hE test
  obtain ⟨i,N,hz⟩ := hE
  exact test i N hz

end Takagi
