import Takagi.BohrMeans

/-! # The Fourier test for cancellation

Fix a polygonal profile `ψ = m + ∑ cᵢ B(· - aᵢ)`. Its Fourier coefficients are
`Aₖ = -(∑ cᵢ e(-k aᵢ))/(4π²k²)`. For a two-sided phase `θ` and an increment
`u`, the function `t ↦ F_θ(t+u) - F_θ(t)` is an absolutely convergent
trigonometric series with frequencies `k bʲ` and coefficients
`λʲ Aₖ e(kθⱼ)(e(k bʲ u) - 1)`. If `θ` cancels, its Bohr means vanish, so for
every real `D ≠ 0` the coefficients at frequency `D` sum to zero:
`∑_{k bʲ = D} λʲ Aₖ e(kθⱼ) = 0`. Without rational powers of `b` only `j = 0`
contributes at integer frequencies, so a cancelling phase forces a constant
profile. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real

/-- Fourier coefficients of the slope jumps. -/
def jumpHat {n : ℕ} (a c : Fin n → ℝ) (k : ℤ) : ℂ := ∑ i, (c i : ℂ) * cexp2 (-(k * a i))

/-- Fourier coefficients of the profile. -/
def coefA {n : ℕ} (a c : Fin n → ℝ) (k : ℤ) : ℂ := -(jumpHat a c k) / (4 * π^2 * (k:ℂ)^2)

theorem coefA_zero {n : ℕ} (a c : Fin n → ℝ) : coefA a c 0 = 0 := by simp [coefA]

theorem norm_jumpHat_le {n : ℕ} (a c : Fin n → ℝ) (k : ℤ) : ‖jumpHat a c k‖ ≤ ∑ i, |c i| := by
  unfold jumpHat
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_cexp2, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_coefA_le {n : ℕ} (a c : Fin n → ℝ) (k : ℤ) :
    ‖coefA a c k‖ ≤ (∑ i, |c i|) * |(k:ℝ)| ^ (-2:ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp [coefA_zero]
  have kp : 0 < |(k:ℝ)| := abs_pos.2 (by exact_mod_cast hk)
  unfold coefA
  rw [norm_div, norm_neg]
  have den : ‖(4 * π^2 * (k:ℂ)^2 : ℂ)‖ = 4 * π^2 * |(k:ℝ)|^2 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  rw [den, Real.rpow_neg kp.le, Real.rpow_two]
  have h4 : 1 ≤ 4 * π^2 := by nlinarith [Real.two_le_pi]
  calc ‖jumpHat a c k‖ / (4 * π ^ 2 * |(k:ℝ)| ^ 2) ≤ (∑ i, |c i|) / (|(k:ℝ)| ^ 2) := by
        apply div_le_div₀ (by positivity) (norm_jumpHat_le a c k) (by positivity)
        nlinarith [pow_pos kp 2]
    _ = _ := by rw [div_eq_mul_inv]

/-- **Fourier expansion of a polygonal profile.** -/
theorem profile_hasSum {ψ : ℝ → ℝ} {n : ℕ} {a c : Fin n → ℝ} {m : ℝ}
    (repr : ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i)) (x : ℝ) :
    HasSum (fun k : ℤ => coefA a c k * cexp2 (k * x)) ((ψ x - m : ℝ) : ℂ) := by
  have each (i : Fin n) : HasSum (fun k : ℤ => (c i : ℂ) * ((-(1 / (4 * π^2 * (k:ℂ)^2))) *
      fourier k ((x - a i : ℝ) : UnitAddCircle))) ((c i * bernB (x - a i) : ℝ) : ℂ) := by
    push_cast; exact (hasSum_bernB (x - a i)).mul_left _
  have H := hasSum_sum (s := Finset.univ) fun i _ => each i
  rw [repr x, add_sub_cancel_left]
  push_cast at H ⊢
  convert H using 1
  funext k
  rw [coefA, jumpHat, neg_div, Finset.sum_div, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [fourier_eq_cexp2, show (k:ℝ) * (x - a i) = -(k * a i) + k * x by ring, cexp2_add]
  ring

theorem coefA_summable {n : ℕ} (a c : Fin n → ℝ) : Summable (fun k : ℤ => ‖coefA a c k‖) :=
  ((Real.summable_abs_int_rpow (b := 2) (by norm_num)).mul_left (∑ i, |c i|)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => norm_coefA_le a c k)

/-- `min(2, 2π|y|) ≤ 2(π|y|)^s` for `0 ≤ s ≤ 1`. -/
theorem norm_cexp2_sub_one_le_rpow (y : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖cexp2 y - 1‖ ≤ 2 * (π * |y|) ^ s := by
  set z := π * |y|
  have z0 : 0 ≤ z := by positivity
  rcases eq_or_lt_of_le z0 with z00 | zpos
  · have y0 : y = 0 := by
      have : |y| = 0 := by
        have := z00.symm; simp only [z, mul_eq_zero, Real.pi_ne_zero, false_or] at this; exact this
      exact abs_eq_zero.1 this
    subst y0; simp only [cexp2_zero, sub_self, norm_zero]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg z0 s)
  rcases le_total z 1 with h | h
  · calc ‖cexp2 y - 1‖ ≤ 2 * π * |y| := norm_cexp2_sub_one_le y
      _ = 2 * z := by ring
      _ ≤ 2 * z ^ s := by
          have := Real.rpow_le_rpow_of_exponent_ge zpos h hs1
          rw [Real.rpow_one] at this; linarith
  · calc ‖cexp2 y - 1‖ ≤ 2 := norm_cexp2_sub_one_le_two y
      _ ≤ 2 * z ^ s := by
          have := Real.one_le_rpow h hs0; linarith

/-- Coefficients of the increment series in `t`. -/
def incCoef {n : ℕ} (a c : Fin n → ℝ) (b lam : ℝ) (θ : ℤ → ℝ) (u : ℝ) (p : ℤ × ℤ) : ℂ :=
  ((lam ^ p.1 : ℝ) : ℂ) * coefA a c p.2 * cexp2 (p.2 * θ p.1) * (cexp2 (p.2 * b ^ p.1 * u) - 1)

/-- Frequencies of the increment series. -/
def incFreq (b : ℝ) (p : ℤ × ℤ) : ℝ := p.2 * b ^ p.1

/-- The exponent `s` with `λ b^s > 1` and `s < 1`. -/
theorem exists_spread_exponent {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 1 < lam * b ^ s := by
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.2 b0).trans hs
  have lb := Real.log_pos hb
  set α := Real.log lam⁻¹ / Real.log b
  have α0 : 0 < α := div_pos (Real.log_pos ((one_lt_inv₀ l0).2 h1)) lb
  have α1 : α < 1 := by
    rw [div_lt_one lb]
    exact Real.log_lt_log (inv_pos.2 l0) (by
      have := (inv_lt_inv₀ l0 (inv_pos.2 b0)).2 hs; rwa [inv_inv] at this)
  refine ⟨(1 + α)/2, by linarith, by linarith, ?_⟩
  have : 0 < Real.log (lam * b ^ ((1 + α)/2)) := by
    rw [Real.log_mul l0.ne' (Real.rpow_pos_of_pos b0 _).ne', Real.log_rpow b0]
    have e : Real.log lam = -(α * Real.log b) := by
      simp only [α, Real.log_inv]; field_simp
    rw [e]; nlinarith
  exact (Real.log_pos_iff (by positivity)).1 this

theorem incCoef_summable {n : ℕ} (a c : Fin n → ℝ) {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (θ : ℤ → ℝ) (u : ℝ) : Summable (fun p => ‖incCoef a c b lam θ u p‖) := by
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.2 b0).trans hs
  obtain ⟨s, s0, s1, r1⟩ := exists_spread_exponent hb hs h1
  set C := ∑ i, |c i|
  set r := lam * b ^ s
  let Mj (j : ℤ) : ℝ := if 0 ≤ j then lam ^ j else r ^ j
  let Mk (k : ℤ) : ℝ := |(k:ℝ)| ^ (s - 2)
  set K0 := 2 * C * (1 + π ^ s * |u| ^ s)
  have C0 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have sumj : Summable Mj := by
    apply Summable.of_nat_of_neg
    · refine (summable_geometric_of_lt_one l0.le h1).congr fun m => ?_
      simp [Mj]
    · refine (summable_geometric_of_lt_one (inv_nonneg.2 (by positivity)) (inv_lt_one_of_one_lt₀ r1)).congr
        fun m => ?_
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp [Mj]
      · have : ¬ (0 ≤ -(m:ℤ)) := by omega
        simp only [Mj, if_neg this, zpow_neg, zpow_natCast, inv_pow]
  have sumk : Summable Mk := Real.summable_abs_int_rpow (b := 2 - s) (by linarith) |>.congr fun k => by
    simp only [Mk]; congr 1; ring
  have prod : Summable (fun p : ℤ × ℤ => K0 * (Mj p.1 * Mk p.2)) :=
    (sumj.mul_of_nonneg sumk (fun j => by simp only [Mj]; split_ifs <;> positivity)
      (fun k => by simp only [Mk]; positivity)).mul_left K0
  refine prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  obtain ⟨j, k⟩ := p
  by_cases hk : k = 0
  · subst hk; simp only [incCoef, coefA_zero, mul_zero, zero_mul, norm_zero]
    simp only [Mj, Mk]; split_ifs <;> positivity
  have kabs : 1 ≤ |(k:ℝ)| := by
    have : (1:ℝ) ≤ |(k:ℤ)| := by exact_mod_cast Int.one_le_abs hk
    simpa using this
  have Ak := norm_coefA_le a c k
  have kk : |(k:ℝ)| ^ (-2:ℝ) ≤ |(k:ℝ)| ^ (s - 2) := Real.rpow_le_rpow_of_exponent_le kabs (by linarith)
  have base : ‖incCoef a c b lam θ u (j, k)‖ = lam ^ j * ‖coefA a c k‖ * ‖cexp2 (k * b ^ j * u) - 1‖ := by
    simp only [incCoef, norm_mul, norm_cexp2, mul_one, Complex.norm_real, Real.norm_of_nonneg (zpow_pos l0 j).le]
  rw [base]
  by_cases hj : 0 ≤ j
  · have M : Mj j = lam ^ j := if_pos hj
    simp only [M]
    have e2 := norm_cexp2_sub_one_le_two (k * b ^ j * u)
    calc lam ^ j * ‖coefA a c k‖ * ‖cexp2 (k * b ^ j * u) - 1‖ ≤ lam ^ j * (C * |(k:ℝ)| ^ (s - 2)) * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (Ak.trans (mul_le_mul_of_nonneg_left kk C0))
            (zpow_pos l0 j).le) e2 (norm_nonneg _) (by positivity)
      _ ≤ K0 * (lam ^ j * Mk k) := by
          simp only [K0, Mk]
          have h3 : 0 ≤ C * (π ^ s * |u| ^ s) * (lam ^ j * |(k:ℝ)| ^ (s - 2)) := by positivity
          have e : 2 * C * (1 + π ^ s * |u| ^ s) * (lam ^ j * |(k:ℝ)| ^ (s - 2)) =
              lam ^ j * (C * |(k:ℝ)| ^ (s - 2)) * 2 + 2 * (C * (π ^ s * |u| ^ s) * (lam ^ j * |(k:ℝ)| ^ (s - 2))) := by
            ring
          linarith
  · have M : Mj j = r ^ j := if_neg hj
    simp only [M]
    have e2 := norm_cexp2_sub_one_le_rpow (k * b ^ j * u) s0.le s1.le
    have split : (π * |(k:ℝ) * b ^ j * u|) ^ s = π ^ s * |u| ^ s * (|(k:ℝ)| ^ s * (b ^ j) ^ s) := by
      rw [abs_mul, abs_mul, abs_of_pos (zpow_pos b0 j), Real.mul_rpow Real.pi_pos.le (by positivity),
        Real.mul_rpow (by positivity) (abs_nonneg _), Real.mul_rpow (abs_nonneg _) (zpow_pos b0 j).le]
      ring
    have zr : lam ^ j * (b ^ j) ^ s = r ^ j := by
      simp only [r]
      rw [mul_zpow, ← Real.rpow_intCast (b ^ s), ← Real.rpow_mul b0.le, ← Real.rpow_intCast b,
        ← Real.rpow_mul b0.le, mul_comm s]
    have kk2 : |(k:ℝ)| ^ (-2:ℝ) * |(k:ℝ)| ^ s = |(k:ℝ)| ^ (s - 2) := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    calc lam ^ j * ‖coefA a c k‖ * ‖cexp2 (k * b ^ j * u) - 1‖
        ≤ lam ^ j * (C * |(k:ℝ)| ^ (-2:ℝ)) * (2 * (π * |(k:ℝ) * b ^ j * u|) ^ s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left Ak (zpow_pos l0 j).le) e2 (norm_nonneg _) (by positivity)
      _ = 2 * C * (π ^ s * |u| ^ s) * ((lam ^ j * (b ^ j) ^ s) * (|(k:ℝ)| ^ (-2:ℝ) * |(k:ℝ)| ^ s)) := by
          rw [split]; ring
      _ = 2 * C * (π ^ s * |u| ^ s) * (r ^ j * Mk k) := by rw [zr, kk2]
      _ ≤ K0 * (r ^ j * Mk k) := by
          simp only [K0]
          have h3 : 0 ≤ 2 * C * (r ^ j * Mk k) := by simp only [Mk]; positivity
          have e : 2 * C * (1 + π ^ s * |u| ^ s) * (r ^ j * Mk k) =
              2 * C * (π ^ s * |u| ^ s) * (r ^ j * Mk k) + 2 * C * (r ^ j * Mk k) := by ring
          linarith

/-- **The increment as a trigonometric series in `t`.** -/
theorem increment_series {ψ : ℝ → ℝ} (hψ : Polygonal ψ) {n : ℕ} {a c : Fin n → ℝ} {m : ℝ}
    (repr : ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i))
    {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (θ : ℤ → ℝ) (u t : ℝ) :
    ((height ψ b lam θ (t + u) - height ψ b lam θ t : ℝ) : ℂ) =
      ∑' p, incCoef a c b lam θ u p * cexp2 (incFreq b p * t) := by
  obtain ⟨K, lip⟩ := hψ.lipschitz
  obtain ⟨M, bdd⟩ := hψ.bounded
  have s1 := summable_increment lip bdd hb hs h1 θ (t+u)
  have s0 := summable_increment lip bdd hb hs h1 θ t
  have diff : height ψ b lam θ (t + u) - height ψ b lam θ t =
      ∑' j : ℤ, lam^j * (ψ (θ j + b^j*(t+u)) - ψ (θ j + b^j*t)) := by
    unfold height; rw [← s1.tsum_sub s0]; apply tsum_congr; intro j; simp only [incrementTerm]; ring
  have term (j : ℤ) : HasSum (fun k : ℤ => incCoef a c b lam θ u (j, k) * cexp2 (incFreq b (j, k) * t))
      (((lam^j * (ψ (θ j + b^j*(t+u)) - ψ (θ j + b^j*t))) : ℝ) : ℂ) := by
    have h1' := profile_hasSum repr (θ j + b^j*(t+u))
    have h0' := profile_hasSum repr (θ j + b^j*t)
    have hd := (h1'.sub h0').mul_left ((lam^j : ℝ) : ℂ)
    convert hd using 1
    · funext k
      simp only [incCoef, incFreq]
      rw [show (k:ℝ) * (θ j + b ^ j * (t + u)) = k * θ j + (k * b ^ j * t + k * b ^ j * u) by ring,
        show (k:ℝ) * (θ j + b ^ j * t) = k * θ j + k * b ^ j * t by ring,
        cexp2_add, cexp2_add, cexp2_add, show (k:ℝ) * b ^ j * t = (k * b ^ j) * t by ring]
      ring
    · push_cast; ring
  have summ : Summable (fun p => incCoef a c b lam θ u p * cexp2 (incFreq b p * t)) :=
    Summable.of_norm ((incCoef_summable a c hb hs h1 θ u).congr fun p => by
      rw [norm_mul, norm_cexp2, mul_one])
  rw [diff, Complex.ofReal_tsum, summ.tsum_prod' (fun j => (term j).summable)]
  exact tsum_congr fun j => (term j).tsum_eq.symm

/-- **Fourier test.** A cancelling phase has vanishing coefficient sums at
every nonzero frequency. -/
theorem cancelling_frequency {ψ : ℝ → ℝ} (hψ : Polygonal ψ) {n : ℕ} {a c : Fin n → ℝ} {m : ℝ}
    (repr : ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i))
    {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) {θ : ℤ → ℝ}
    (cancel : Cancelling ψ b lam θ) {D : ℝ} (hD : D ≠ 0) :
    ∑' p : ℤ × ℤ, (if incFreq b p = D then ((lam ^ p.1 : ℝ) : ℂ) * coefA a c p.2 * cexp2 (p.2 * θ p.1)
      else 0) = 0 := by
  set u : ℝ := 1 / (2 * D)
  have hw := incCoef_summable a c hb hs h1 θ u
  have lim := bohr_mean_series (incCoef a c b lam θ u) (incFreq b) hw D
  have zero : ∀ t, ∑' p, incCoef a c b lam θ u p * cexp2 (incFreq b p * t) = 0 := by
    intro t
    rw [← increment_series hψ repr hb hs h1 θ u t, cancel, cancel, sub_zero, Complex.ofReal_zero]
  simp_rw [zero, zero_mul, intervalIntegral.integral_zero, mul_zero] at lim
  have val := tendsto_nhds_unique lim tendsto_const_nhds
  have rel : (∑' p, if incFreq b p = D then incCoef a c b lam θ u p else 0) =
      (∑' p : ℤ × ℤ, (if incFreq b p = D then ((lam ^ p.1 : ℝ) : ℂ) * coefA a c p.2 * cexp2 (p.2 * θ p.1)
        else 0)) * (-2) := by
    rw [← tsum_mul_right]
    apply tsum_congr; intro p
    split_ifs with h
    · simp only [incCoef]
      have : (p.2 : ℝ) * b ^ p.1 * u = 1/2 := by
        simp only [incFreq] at h; rw [h, show u = 1/(2*D) from rfl]; field_simp; ring
      rw [this, cexp2_half]; ring
    · simp
  rw [rel] at val
  have := mul_eq_zero.1 val
  rcases this with h | h
  · exact h
  · norm_num at h

/-- **Cancellation needs a rational power of the base.** -/
theorem cancelling_rational_power {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y)
    {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) {θ : ℤ → ℝ} (cancel : Cancelling ψ b lam θ) :
    ∃ h : ℕ, 0 < h ∧ ∃ q : ℚ, b ^ h = q := by
  obtain ⟨n, a, c, m, csum, repr⟩ := hψ.bern_repr
  by_contra none
  push_neg at none
  have b0 := zero_lt_one.trans hb
  -- every coefficient vanishes
  have A0 : ∀ k : ℤ, coefA a c k = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact coefA_zero a c
    have H := cancelling_frequency hψ repr hb hs h1 cancel (D := k) (by exact_mod_cast hk)
    have single : ∀ p : ℤ × ℤ, p ≠ (0, k) →
        (if incFreq b p = k then ((lam ^ p.1 : ℝ) : ℂ) * coefA a c p.2 * cexp2 (p.2 * θ p.1) else 0) = 0 := by
      intro p hp
      split_ifs with h
      · exfalso
        obtain ⟨j, k'⟩ := p
        simp only [incFreq] at h
        have k'0 : k' ≠ 0 := by
          rintro rfl; simp at h; exact hk (by exact_mod_cast h.symm)
        by_cases hj : j = 0
        · subst hj; simp at h; exact hp (by rw [show k' = k by exact_mod_cast h])
        rcases lt_or_gt_of_ne hj with jn | jp
        · -- b^(-j) = k'/k
          obtain ⟨t, ht⟩ : ∃ t : ℕ, j = -(t:ℤ) := ⟨j.natAbs, by omega⟩
          have t0 : 0 < t := by omega
          refine none t t0 ((k':ℚ) / k) ?_
          rw [ht, zpow_neg, zpow_natCast] at h
          push_cast
          field_simp
          have : (k':ℝ) = k * b ^ t := by
            field_simp at h; linarith [h]
          rw [this]; ring
        · obtain ⟨t, ht⟩ : ∃ t : ℕ, j = t := ⟨j.natAbs, by omega⟩
          have t0 : 0 < t := by omega
          refine none t t0 ((k:ℚ) / k') ?_
          rw [ht, zpow_natCast] at h
          push_cast
          have k'R : (k':ℝ) ≠ 0 := by exact_mod_cast k'0
          field_simp
          linarith [h]
      · rfl
    rw [tsum_eq_single (0, k) single] at H
    simp only [incFreq, zpow_zero, mul_one, if_pos rfl, Complex.ofReal_one, one_mul] at H
    rcases mul_eq_zero.1 H with h | h
    · exact h
    · exfalso; have := norm_cexp2 (k * θ 0); rw [h, norm_zero] at this; norm_num at this
  apply nonconst.elim
  intro x hx
  obtain ⟨y, hxy⟩ := hx
  apply hxy
  have const (z : ℝ) : ψ z = m := by
    have H := profile_hasSum repr z
    simp only [A0, zero_mul] at H
    have := H.unique hasSum_zero
    exact_mod_cast (sub_eq_zero.1 (by exact_mod_cast this))
  rw [const x, const y]

end Takagi
