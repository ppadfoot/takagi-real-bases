import Takagi.Prof.PL
import Takagi.RemoteFuture

/-! # Height one at transcendental bases for a piecewise affine profile

At a transcendental base every phase translation is physical. Resample the
past coordinates at the sparse levels `-(k+1)L` by multiples of `1/M`. Since
the slope takes two different values on intervals longer than `1/M`, at each
resampled level some digit realizes either value. The realized slopes form a
separated binary code, whose law has Fourier moments and is carried by the
essential support of the slope law. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

variable [PLProfile]

/-- Fourier moments of an affine image of the signed binary code. -/
theorem fourierMoments_affine_signedCode {p : ℝ} (p0 : 0 < p) (lt : p < 1/2) (C κ : ℝ) (hκ : κ ≠ 0) :
    FourierMoments (flipLaw.map (fun e => C + κ * signedDigitCode p (fun _ => 1) e)) := by
  have p1 : p < 1 := by linarith
  let s (_ : ℕ) : ℝ := 1
  have unit (n : ℕ) : |s n| = 1 := by simp [s]
  let g (v : FlipAddress) := C + κ * signedDigitCode p s v
  have mg : Measurable g := (continuous_const.add (continuous_const.mul
    (continuous_signedDigitCode p0.le p1 unit))).measurable
  change FourierMoments ((digitLaw 2).map g)
  have q1 : 0 < 1 - p := by linarith
  have k0 : 0 < |κ| := abs_pos.2 hκ
  have e (v w : FlipAddress) : g v - g w = κ * (signedDigitCode p s v - signedDigitCode p s w) := by
    simp only [g]; ring
  apply fourierMoments_of_digits le_rfl g mg (D := |κ| * (2 / (1 - p))) (g := |κ| * (2 * (1 - 2 * p) / (1 - p)))
    (by positivity) (by have : 0 < 1 - 2 * p := by linarith
                        positivity) p0 p1
  · intro k v w hvw
    have := (signedDigitCode_bounds p0 lt unit k v w hvw).1
    rw [e, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left this k0.le
  · intro k v w hvw hk
    have := (signedDigitCode_bounds p0 lt unit k v w hvw).2 hk
    rw [e, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left this k0.le

/-! ### Two slope values on long intervals -/

/-- Two different slope values, each taken on a right interval of length `ℓ`. -/
theorem two_slopes : ∃ x₀ x₁ ℓ : ℝ, 0 < ℓ ∧ slope x₀ ≠ slope x₁ ∧
    (∀ y, x₀ ≤ y → y < x₀ + ℓ → slope y = slope x₀) ∧ (∀ y, x₁ ≤ y → y < x₁ + ℓ → slope y = slope x₁) := by
  obtain ⟨x₀, x₁, ne⟩ := PLProfile.slope_ne
  obtain ⟨ε₀, p₀, h₀⟩ := slope_right_const x₀
  obtain ⟨ε₁, p₁, h₁⟩ := slope_right_const x₁
  exact ⟨x₀, x₁, min ε₀ ε₁, lt_min p₀ p₁, ne, fun y a b => h₀ y a (b.trans_le (by gcongr; exact min_le_left _ _)),
    fun y a b => h₁ y a (b.trans_le (by gcongr; exact min_le_right _ _))⟩

/-- On a grid of mesh below `ℓ`, every translate meets an interval of length `ℓ`. -/
theorem exists_grid_hit {x ℓ : ℝ} {M : ℕ} (hM : 0 < M) (hℓ : (M:ℝ)⁻¹ < ℓ)
    (hconst : ∀ y, x ≤ y → y < x + ℓ → slope y = slope x) (y : ℝ) :
    ∃ j : Fin M, slope (y + (j:ℕ)/M) = slope x := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  let t := x - y
  let m := ⌈(M:ℝ) * Int.fract t⌉₊
  have fr := Int.fract_nonneg t
  have fr1 := Int.fract_lt_one t
  have mle : m ≤ M := by
    apply Nat.ceil_le.2
    have := mul_lt_mul_of_pos_left fr1 M0
    linarith
  have hm1 : (M:ℝ) * Int.fract t ≤ m := Nat.le_ceil _
  have hm2 : (m:ℝ) < (M:ℝ) * Int.fract t + 1 := Nat.ceil_lt_add_one (by positivity)
  -- the point y + m/M lies in [x - ⌊t⌋, x - ⌊t⌋ + 1/M)
  have key : slope (y + m/M) = slope x := by
    have e : y + m/M = (x - ⌊t⌋ + (m/M - Int.fract t)) := by
      have := Int.floor_add_fract t; simp only [t] at this ⊢; linarith
    have d0 : 0 ≤ (m:ℝ)/M - Int.fract t := by
      rw [sub_nonneg, le_div_iff₀ M0]; linarith
    have d1 : (m:ℝ)/M - Int.fract t < ℓ := by
      have : (m:ℝ)/M < Int.fract t + (M:ℝ)⁻¹ := by
        rw [div_lt_iff₀ M0, add_mul, inv_mul_cancel₀ M0.ne']; linarith
      linarith
    rw [e, show x - ⌊t⌋ + ((m:ℝ)/M - Int.fract t) = (x + ((m:ℝ)/M - Int.fract t)) + ((-⌊t⌋ : ℤ) : ℝ) by
      push_cast; ring, slope_add_int]
    exact hconst _ (by linarith) (by linarith)
  rcases lt_or_eq_of_le mle with lt | eq
  · exact ⟨⟨m, lt⟩, key⟩
  · refine ⟨⟨0, hM⟩, ?_⟩
    rw [← key, eq, div_self M0.ne']
    simpa using (slope_add_one y).symm

/-! ### Sparse resampling of the past -/

/-- The phase translation placing the digits at the levels `-(k+1)L`. -/
def sparsePhase (L M : ℕ) (u : ℕ → Fin M) : PhaseSpace := fun j =>
  match j with
  | Int.negSucc n => if (n+1) % L = 0 then ((((u ((n+1)/L - 1) : ℕ) : ℝ) / M : ℝ) : PhaseCircle) else 0
  | Int.ofNat _ => 0

theorem sparsePhase_future (L M : ℕ) (u : ℕ → Fin M) (n : ℕ) : sparsePhase L M u n = 0 := rfl

theorem measurable_sparsePhase (L M : ℕ) : Measurable (sparsePhase L M) := by
  apply measurable_pi_lambda; intro j
  rcases j with n | n
  · exact measurable_const
  · simp only [sparsePhase]
    split_ifs
    · exact (measurable_of_countable (fun i : Fin M => ((((i : ℕ) : ℝ) / M : ℝ) : PhaseCircle))).comp
        (measurable_pi_apply _)
    · exact measurable_const

/-- The slope change of a sparse resampling, level by level. -/
theorem sparse_slope_change {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) {L M : ℕ} (hL : 0 < L)
    (V : PhaseSpace) (u : ℕ → Fin M) :
    pastSlopeAt q (V + sparsePhase L M u) - pastSlopeAt q V =
      ∑' k : ℕ, (q^L)^(k+1) * (slope (phaseLift (V (Int.negSucc ((k+1)*L-1))) + ((u k : ℕ):ℝ)/M) -
        slope (phaseLift (V (Int.negSucc ((k+1)*L-1))))) := by
  let y (n : ℕ) := phaseLift (V (Int.negSucc n))
  let f (n : ℕ) := q^(n+1) * (slope (phaseLift ((V + sparsePhase L M u) (Int.negSucc n))) - slope (y n))
  have sa := summable_pastSlope q0 q1 (fun j => phaseLift ((V + sparsePhase L M u) j))
  have sb := summable_pastSlope q0 q1 (fun j => phaseLift (V j))
  have e1 : pastSlopeAt q (V + sparsePhase L M u) - pastSlopeAt q V = ∑' n, f n := by
    simp only [pastSlopeAt, pastSlope]
    rw [← sa.tsum_sub sb]; congr 1; funext n; simp only [f, y]; ring
  rw [e1]
  let g (k : ℕ) := (k+1)*L - 1
  have gi : Function.Injective g := by
    intro a c h
    simp only [g] at h
    have ha : 1 ≤ (a+1)*L := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hc : 1 ≤ (c+1)*L := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : (a+1)*L = (c+1)*L := by omega
    have := Nat.eq_of_mul_eq_mul_right hL this
    omega
  have supp : Function.support f ⊆ Set.range g := by
    intro n hn
    by_contra no
    apply hn
    have nd : (n+1) % L ≠ 0 := by
      intro h0
      apply no
      refine ⟨(n+1)/L - 1, ?_⟩
      have d := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)
      have pos : 1 ≤ (n+1)/L := by
        rcases Nat.eq_zero_or_pos ((n+1)/L) with z | z
        · rw [z, zero_mul] at d; omega
        · exact z
      simp only [g]
      rw [Nat.sub_add_cancel pos, d]; omega
    simp only [f, Pi.add_apply, sparsePhase, nd, if_false, add_zero, sub_self, mul_zero, y]
  rw [← gi.tsum_eq supp]
  apply tsum_congr; intro k
  have gk : (g k + 1) % L = 0 := by
    simp only [g]
    have : 1 ≤ (k+1)*L := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [Nat.sub_add_cancel this]; exact Nat.mul_mod_left _ _
  have gk2 : (g k + 1)/L - 1 = k := by
    simp only [g]
    have : 1 ≤ (k+1)*L := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [Nat.sub_add_cancel this, Nat.mul_div_cancel _ hL]; omega
  simp only [f, y, Pi.add_apply, sparsePhase, gk, if_true, gk2]
  have pw : q^(g k + 1) = (q^L)^(k+1) := by
    simp only [g]
    have : 1 ≤ (k+1)*L := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [Nat.sub_add_cancel this, ← pow_mul, mul_comm]
  rw [pw]
  congr 2
  apply slope_circle
  rw [AddCircle.coe_add, (phaseLift_spec _).2, (phaseLift_spec _).2]

/-- The direction law of a sparse resampling at a single phase. -/
theorem sparse_direction_law {q : ℝ} (q0 : 0 < q) (q1 : q < 1) {L M : ℕ} (hL : 0 < L) (hLq : q^L < 1/2)
    (hM : 0 < M) {x₀ x₁ ℓ : ℝ} (hℓ : (M:ℝ)⁻¹ < ℓ) (ne : slope x₀ ≠ slope x₁)
    (c₀ : ∀ y, x₀ ≤ y → y < x₀ + ℓ → slope y = slope x₀) (c₁ : ∀ y, x₁ ≤ y → y < x₁ + ℓ → slope y = slope x₁)
    [NeZero M] (V : PhaseSpace) :
    ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧
      ∀ᵐ a ∂ω, ∀ s ∈ 𝓝 a, ((digitLaw M).map
        (fun u => pastSlopeAt q (V + sparsePhase L M u) - pastSlopeAt q V)) s ≠ 0 := by
  set r := q^L
  have r0 : 0 < r := pow_pos q0 L
  have r1 : r < 1 := by linarith
  let y (k : ℕ) := phaseLift (V (Int.negSucc ((k+1)*L-1)))
  have hit (k : ℕ) (i : Fin 2) : ∃ j : Fin M, slope (y k + (j:ℕ)/M) = if i = 0 then slope x₀ else slope x₁ := by
    fin_cases i
    · simpa using exists_grid_hit hM hℓ c₀ (y k)
    · simpa using exists_grid_hit hM hℓ c₁ (y k)
  choose χ hχ using hit
  let A (u : ℕ → Fin M) := pastSlopeAt q (V + sparsePhase L M u) - pastSlopeAt q V
  have mA : Measurable A := ((measurable_pastSlopeAt q0.le q1).comp
    (measurable_const.add (measurable_sparsePhase L M))).sub measurable_const
  have hA (u : ℕ → Fin M) : A u = ∑' k : ℕ, r^(k+1) * (slope (y k + ((u k : ℕ):ℝ)/M) - slope (y k)) :=
    sparse_slope_change q0.le q1 hL V u
  let s₀ := slope x₀
  let s₁ := slope x₁
  let m := (s₀ + s₁)/2
  let δ := (s₀ - s₁)/2
  have δ0 : δ ≠ 0 := by intro h; apply ne; simp only [δ, s₀, s₁] at h; linarith
  let B := ∑' k : ℕ, r^(k+1) * slope (y k)
  have sB : Summable (fun k : ℕ => r^(k+1) * slope (y k)) :=
    ((summable_geometric_of_lt_one r0.le r1).mul_left r).of_norm_bounded _ fun k => by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg r0.le _), pow_succ, Real.norm_eq_abs]
      calc r^k*r*|slope (y k)| ≤ r^k*r*1 := mul_le_mul_of_nonneg_left (abs_slope_le _) (by positivity)
        _ = r * r^k := by ring
  let g (e : FlipAddress) := (m * (r / (1 - r)) - B) + (r * δ) * signedDigitCode r (fun _ => 1) e
  have hg (e : FlipAddress) : g e = A (fun k => χ k (e k)) := by
    rw [hA]
    have sv (e : FlipAddress) := summable_signedDigit r0.le r1 (s := fun _ => 1) (by simp) e
    have val (k : ℕ) : slope (y k + ((χ k (e k) : ℕ):ℝ)/M) = m + δ * digitSign (e k) := by
      rw [hχ]; generalize e k = i; fin_cases i <;> simp [digitSign, m, δ, s₀, s₁] <;> ring
    have split : ∑' k : ℕ, r^(k+1) * (slope (y k + ((χ k (e k) : ℕ):ℝ)/M) - slope (y k)) =
        (∑' k : ℕ, r^(k+1) * m) + r * δ * signedDigitCode r (fun _ => 1) e - B := by
      have s1 : Summable (fun k : ℕ => r^(k+1) * m) :=
        ((summable_geometric_of_lt_one r0.le r1).mul_left r).mul_right m |>.congr fun k => by ring
      have s2 := (sv e).mul_left (r * δ)
      rw [show (fun k : ℕ => r^(k+1) * (slope (y k + ((χ k (e k) : ℕ):ℝ)/M) - slope (y k))) =
          fun k => (r^(k+1) * m + r * δ * (r^k * 1 * digitSign (e k))) - r^(k+1) * slope (y k) by
        funext k; rw [val]; ring]
      rw [(s1.add s2).tsum_sub sB, s1.tsum_add s2, tsum_mul_left]
      rfl
    rw [split]
    have geo : ∑' k : ℕ, r^(k+1) * m = m * (r / (1 - r)) := by
      rw [show (fun k : ℕ => r^(k+1) * m) = fun k => (r * m) * r^k by funext k; ring, tsum_mul_left,
        tsum_geometric_of_lt_one r0.le r1]; ring
    rw [geo]; simp only [g]; ring
  refine ⟨flipLaw.map g, isProbabilityMeasure_map ?_, fourierMoments_affine_signedCode r0 hLq _ _
    (mul_ne_zero r0.ne' δ0), ?_⟩
  · exact (continuous_const.add (continuous_const.mul
      (continuous_signedDigitCode r0.le r1 (s := fun _ => 1) (by simp)))).measurable.aemeasurable
  have mg : Measurable g := (continuous_const.add (continuous_const.mul
      (continuous_signedDigitCode r0.le r1 (s := fun _ => 1) (by simp)))).measurable
  rw [ae_map_iff mg.aemeasurable (isClosed_essSupport _).measurableSet]
  apply Eventually.of_forall; intro e
  intro s hs
  obtain ⟨ρ, ρp, hρ⟩ := Metric.mem_nhds_iff.1 hs
  have lim : Tendsto (fun K : ℕ => 2 * r ^ (K+1) / (1 - r)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).comp (tendsto_add_atTop_nat 1)).const_mul (2 / (1 - r))
    simp only [mul_zero] at this
    exact this.congr (fun K => by simp only [Function.comp]; ring)
  obtain ⟨K, hK⟩ := (lim.eventually (gt_mem_nhds ρp)).exists
  let u₀ : ℕ → Fin M := fun k => χ k (e k)
  let pre : Fin K → Fin M := fun i => u₀ i
  have sub : digitCyl K pre ⊆ A ⁻¹' ball (g e) ρ := by
    intro u hu
    rw [mem_preimage, mem_ball, Real.dist_eq, hg, hA, hA]
    have su (v : ℕ → Fin M) : Summable (fun k : ℕ => r^(k+1) * (slope (y k + ((v k : ℕ):ℝ)/M) - slope (y k))) :=
      ((summable_geometric_of_lt_one r0.le r1).mul_left (2*r)).of_norm_bounded _ fun k => by
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg r0.le _), pow_succ, Real.norm_eq_abs]
        have := abs_sub (slope (y k + ((v k : ℕ):ℝ)/M)) (slope (y k))
        have := abs_slope_le (y k + ((v k : ℕ):ℝ)/M)
        have := abs_slope_le (y k)
        calc r^k*r*|slope (y k + ((v k : ℕ):ℝ)/M) - slope (y k)| ≤ r^k*r*2 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * r * r^k := by ring
    rw [← (su u).tsum_sub (su u₀)]
    let d (k : ℕ) := r^(k+1) * (slope (y k + ((u k : ℕ):ℝ)/M) - slope (y k)) -
      r^(k+1) * (slope (y k + ((u₀ k : ℕ):ℝ)/M) - slope (y k))
    have dz (k : ℕ) (hk : k < K) : d k = 0 := by
      simp only [d]; rw [hu ⟨k, hk⟩]; simp [pre]
    have dle (k : ℕ) : |d k| ≤ 2 * r^(k+1) := by
      simp only [d]
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg r0.le _), sub_sub_sub_cancel_right]
      have := abs_slope_le (y k + ((u k : ℕ):ℝ)/M)
      have := abs_slope_le (y k + ((u₀ k : ℕ):ℝ)/M)
      have := abs_sub (slope (y k + ((u k : ℕ):ℝ)/M)) (slope (y k + ((u₀ k : ℕ):ℝ)/M))
      nlinarith [pow_nonneg r0.le (k+1)]
    have sd : Summable d := (su u).sub (su u₀)
    have tail : ∑' k, d k = ∑' k, d (k + K) := by
      rw [← sd.sum_add_tsum_nat_add K, Finset.sum_eq_zero (fun k hk => dz k (Finset.mem_range.1 hk)), zero_add]
    rw [show (fun k => r^(k+1) * (slope (y k + ((u k : ℕ):ℝ)/M) - slope (y k)) -
        r^(k+1) * (slope (y k + ((u₀ k : ℕ):ℝ)/M) - slope (y k))) = d from rfl, tail]
    have G : Summable (fun k : ℕ => 2 * r^(k + K + 1)) :=
      ((summable_geometric_of_lt_one r0.le r1).mul_left (2 * r^(K+1))).congr fun k => by ring
    calc |∑' k, d (k+K)| ≤ ∑' k, 2 * r^(k + K + 1) := by
          rw [← Real.norm_eq_abs]
          refine (norm_tsum_le_tsum_norm ((sd.comp_injective (add_left_injective K)).norm)).trans
            ((sd.comp_injective (add_left_injective K)).norm.tsum_le_tsum (fun k => ?_) G)
          rw [Real.norm_eq_abs]; simpa [add_assoc] using dle (k + K)
      _ = 2 * r^(K+1) / (1 - r) := by
          rw [show (fun k : ℕ => 2 * r^(k + K + 1)) = fun k => (2 * r^(K+1)) * r^k by
            funext k; rw [show k + K + 1 = k + (K+1) by ring, pow_add]; ring,
            tsum_mul_left, tsum_geometric_of_lt_one r0.le r1, div_eq_mul_inv]
      _ < ρ := hK
  intro zero
  have ball0 := measure_mono_null hρ zero
  rw [Measure.map_apply mA measurableSet_ball] at ball0
  have cyl0 := measure_mono_null sub ball0
  rw [digitLaw_cyl] at cyl0
  simp at cyl0

/-- Height one for every ergodic stationary law at a transcendental base. -/
theorem transcendental_ergodic_height_one {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    [NoCancel b lam] (top : orbitGroup b = ⊤)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw b lam η := by
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  set q := (b*lam)⁻¹
  have q0 : 0<q := inv_pos.mpr (mul_pos b0 l0)
  have q1 : q<1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  obtain ⟨L, hL⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and (eventually_gt_atTop 0) |>.exists
  obtain ⟨x₀, x₁, ℓ, ℓp, ne, c₀, c₁⟩ := two_slopes
  obtain ⟨M, hM⟩ := exists_nat_gt (ℓ⁻¹ + 1)
  have M0 : (0:ℝ) < M := by linarith [inv_pos.2 ℓp]
  have Mpos : 0 < M := by exact_mod_cast M0
  haveI : NeZero M := ⟨Mpos.ne'⟩
  have hℓ : (M:ℝ)⁻¹ < ℓ := by
    rw [inv_lt_comm₀ M0 ℓp]; linarith
  let T := sparsePhase L M
  let A (p : PhaseSpace × (ℕ → Fin M)) := pastSlopeAt q (p.1 + T p.2) - pastSlopeAt q p.1
  have mZ := measurable_pastSlopeAt q0.le q1
  have mA : Measurable A :=
    (mZ.comp (measurable_fst.add ((measurable_sparsePhase L M).comp measurable_snd))).sub (mZ.comp measurable_fst)
  refine (height_one_of_supported_perturbations hb hs h1 η stat erg (digitLaw M) T
    (fun v => by rw [top]; trivial) mA ?_ ?_).1
  · apply Eventually.of_forall; intro u
    exact pastPert_derivative hb hs h1 η stat (by rw [top]; trivial) (sparsePhase_future L M u)
  · apply Eventually.of_forall; intro V
    exact sparse_direction_law q0 q1 hL.2 hL.1 Mpos hℓ ne c₀ c₁ V

end Takagi.Prof
