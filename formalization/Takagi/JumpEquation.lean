import Takagi.JumpMeasures

/-! # The jump equation

For coprime `u > v ≥ 1` and `τ > 1`, a family `νⱼ` of atomic measures with
uniformly bounded total variation, and the Fourier condition
`∑_{ℓ ≥ 0, vˡ ∣ k} τ^{-ℓ} ν̂_{j-ℓ}(uˡ k / vˡ) = 0` for `u ∤ k`, the past series
`ηⱼ = -∑_{n ≥ 0} τ^{-(n+1)} Pⁿ Q_u ν_{j-n-1}` with `P = L_v Q_u` solves
`νⱼ = L_v ηⱼ - τ L_u η_{j+1}`. Every bounded solution equals the past series. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real

/-! ### Linearity -/

theorem IsAtomic.add {η ζ : PhaseCircle → ℝ} (h : IsAtomic η) (g : IsAtomic ζ) : IsAtomic (η + ζ) :=
  (Summable.add h g).of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => abs_add _ _)

theorem IsAtomic.neg {η : PhaseCircle → ℝ} (h : IsAtomic η) : IsAtomic (-η) := by
  unfold IsAtomic; simpa using h

theorem IsAtomic.sub {η ζ : PhaseCircle → ℝ} (h : IsAtomic η) (g : IsAtomic ζ) : IsAtomic (η - ζ) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem IsAtomic.smul {η : PhaseCircle → ℝ} (h : IsAtomic η) (a : ℝ) : IsAtomic (a • η) := by
  unfold IsAtomic; simpa [abs_mul] using h.mul_left |a|

theorem isAtomic_zero : IsAtomic (0 : PhaseCircle → ℝ) := by
  unfold IsAtomic; simpa using (summable_zero : Summable (fun _ : PhaseCircle => (0:ℝ)))

theorem fhat_add {η ζ : PhaseCircle → ℝ} (h : IsAtomic η) (g : IsAtomic ζ) (k : ℤ) :
    fhat (η + ζ) k = fhat η k + fhat ζ k := by
  unfold fhat; rw [← (fhat_summable h k).tsum_add (fhat_summable g k)]
  exact tsum_congr fun y => by simp only [Pi.add_apply]; push_cast; ring

theorem fhat_neg (η : PhaseCircle → ℝ) (k : ℤ) : fhat (-η) k = -fhat η k := by
  unfold fhat; rw [← tsum_neg]; exact tsum_congr fun y => by simp

theorem fhat_sub {η ζ : PhaseCircle → ℝ} (h : IsAtomic η) (g : IsAtomic ζ) (k : ℤ) :
    fhat (η - ζ) k = fhat η k - fhat ζ k := by
  rw [sub_eq_add_neg, fhat_add h g.neg, fhat_neg, sub_eq_add_neg]

theorem fhat_smul (η : PhaseCircle → ℝ) (a : ℝ) (k : ℤ) : fhat (a • η) k = a * fhat η k := by
  unfold fhat; rw [← tsum_mul_left]; exact tsum_congr fun y => by simp; ring

/-! ### Total variation of the operations -/

theorem summable_sum_abs_preim {N : ℕ} (hN : 0 < N) {η : PhaseCircle → ℝ} (h : IsAtomic η) :
    Summable (fun y => ∑ l : Fin N, |η (preim N y l)|) := by
  have hc : Summable (fun p : PhaseCircle × Fin N => |η (preim N p.1 p.2)|) := (summable_covering hN).1 h
  exact ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).1 hc).2.congr fun y => tsum_fintype _

theorem tv_pushN_le {N : ℕ} (hN : 0 < N) {η : PhaseCircle → ℝ} (h : IsAtomic η) : tv (pushN N η) ≤ tv η := by
  have hc : ∑' x, |η x| = ∑' y, ∑ l : Fin N, |η (preim N y l)| := tsum_covering hN h
  have hs := summable_sum_abs_preim hN h
  have hp : Summable (fun y => |pushN N η y|) := isAtomic_pushN hN h
  show ∑' y, |pushN N η y| ≤ ∑' x, |η x|
  rw [hc]
  exact Summable.tsum_le_tsum (fun y => Finset.abs_sum_le_sum_abs _ _) hp hs

theorem tv_liftN {N : ℕ} (hN : 0 < N) {η : PhaseCircle → ℝ} (h : IsAtomic η) : tv (liftN N η) = tv η := by
  have hl : Summable (fun x => |liftN N η x|) := isAtomic_liftN hN h
  have hc : ∑' x, |liftN N η x| = ∑' y, ∑ l : Fin N, |liftN N η (preim N y l)| := tsum_covering hN hl
  show ∑' x, |liftN N η x| = ∑' x, |η x|
  rw [hc]
  apply tsum_congr; intro y
  have e : ∀ l : Fin N, |liftN N η (preim N y l)| = |η y| / N := fun l => by
    simp only [liftN, nsmul_preim hN, abs_div, Nat.abs_cast]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem tv_smul (η : PhaseCircle → ℝ) (a : ℝ) : tv (a • η) = |a| * tv η := by
  unfold tv; rw [← tsum_mul_left]; exact tsum_congr fun y => by simp [abs_mul]

theorem tv_add_le {η ζ : PhaseCircle → ℝ} (h : IsAtomic η) (g : IsAtomic ζ) : tv (η + ζ) ≤ tv η + tv ζ := by
  have h1 : Summable (fun y => |η y|) := h
  have h2 : Summable (fun y => |ζ y|) := g
  have h3 : Summable (fun y => |(η + ζ) y|) := h.add g
  show ∑' y, |(η + ζ) y| ≤ ∑' y, |η y| + ∑' y, |ζ y|
  rw [← h1.tsum_add h2]
  exact Summable.tsum_le_tsum (fun y => abs_add _ _) h3 (h1.add h2)

/-! ### Operator identities -/

/-- `Q_u L_u = id`. -/
theorem pushN_liftN_self {N : ℕ} (hN : 0 < N) (η : PhaseCircle → ℝ) : pushN N (liftN N η) = η := by
  funext y
  simp only [pushN, liftN, nsmul_preim hN, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- `Q_u L_v = L_v Q_u` for coprime `u, v`. -/
theorem pushN_liftN_comm {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : Nat.Coprime u v) {η : PhaseCircle → ℝ}
    (h : IsAtomic η) : pushN u (liftN v η) = liftN v (pushN u η) := by
  have A1 := isAtomic_pushN hu (isAtomic_liftN hv h)
  have A2 := isAtomic_liftN hv (isAtomic_pushN hu h)
  have := eq_zero_of_fhat (A1.sub A2) fun k => by
    rw [fhat_sub A1 A2, fhat_pushN hu (isAtomic_liftN hv h), fhat_liftN hv h, fhat_liftN hv (isAtomic_pushN hu h),
      fhat_pushN hu h]
    have iff : (v:ℤ) ∣ k * u ↔ (v:ℤ) ∣ k := by
      constructor
      · intro d
        have c : IsCoprime (v:ℤ) (u:ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by
          rw [Int.gcd_natCast_natCast]; exact cop.symm)
        exact c.dvd_of_dvd_mul_right d
      · intro d; exact d.mul_right _
    by_cases d : (v:ℤ) ∣ k
    · rw [if_pos (iff.2 d), if_pos d]
      obtain ⟨q, rfl⟩ := d
      rw [show (v:ℤ) * q * u / v = q * u by
        rw [mul_assoc, Int.mul_ediv_cancel_left _ (by exact_mod_cast hv.ne')],
        Int.mul_ediv_cancel_left _ (by exact_mod_cast hv.ne'), sub_self]
    · rw [if_neg (fun e => d (iff.1 e)), if_neg d, sub_self]
  exact sub_eq_zero.1 this

/-- `P = L_v Q_u`. -/
def stepP (u v : ℕ) (η : PhaseCircle → ℝ) : PhaseCircle → ℝ := liftN v (pushN u η)

theorem isAtomic_stepP {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {η : PhaseCircle → ℝ} (h : IsAtomic η) :
    IsAtomic (stepP u v η) := isAtomic_liftN hv (isAtomic_pushN hu h)

theorem isAtomic_iterP {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (n : ℕ) {η : PhaseCircle → ℝ} (h : IsAtomic η) :
    IsAtomic ((stepP u v)^[n] η) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact isAtomic_stepP hu hv ih

theorem tv_iterP_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (n : ℕ) {η : PhaseCircle → ℝ} (h : IsAtomic η) :
    tv ((stepP u v)^[n] η) ≤ tv η := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', stepP, tv_liftN hv (isAtomic_pushN hu (isAtomic_iterP hu hv n h))]
    exact (tv_pushN_le hu (isAtomic_iterP hu hv n h)).trans ih

/-- Fourier coefficients of `Pⁿ Q_u η`. -/
theorem fhat_iterP {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : Nat.Coprime u v) (n : ℕ)
    {η : PhaseCircle → ℝ} (h : IsAtomic η) (k : ℤ) :
    fhat ((stepP u v)^[n] (pushN u η)) k =
      if (v:ℤ)^n ∣ k then fhat η ((u:ℤ)^(n+1) * (k / (v:ℤ)^n)) else 0 := by
  induction n generalizing k with
  | zero => simp [fhat_pushN hu h, mul_comm]
  | succ n ih =>
    have cn : IsCoprime ((v:ℤ)^n) (u:ℤ) := by
      apply IsCoprime.pow_left
      exact Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact cop.symm)
    rw [Function.iterate_succ_apply', stepP,
      fhat_liftN hv (isAtomic_pushN hu (isAtomic_iterP hu hv n (isAtomic_pushN hu h))),
      fhat_pushN hu (isAtomic_iterP hu hv n (isAtomic_pushN hu h))]
    have hv0 : (v:ℤ) ≠ 0 := by exact_mod_cast hv.ne'
    by_cases d : (v:ℤ) ∣ k
    · obtain ⟨q, rfl⟩ := d
      rw [if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hv0, ih (q * u)]
      have iff2 : (v:ℤ)^(n+1) ∣ (v:ℤ) * q ↔ (v:ℤ)^n ∣ q := by
        rw [pow_succ', mul_dvd_mul_iff_left hv0]
      by_cases e : (v:ℤ)^n ∣ q
      · obtain ⟨r, rfl⟩ := e
        rw [if_pos (by exact ⟨r * u, by ring⟩), if_pos (iff2.2 (dvd_mul_right _ _)),
          show (v:ℤ)^n * r * u = (v:ℤ)^n * (r * u) by ring,
          Int.mul_ediv_cancel_left _ (pow_ne_zero _ hv0),
          show (v:ℤ) * ((v:ℤ)^n * r) = (v:ℤ)^(n+1) * r by ring,
          Int.mul_ediv_cancel_left _ (pow_ne_zero _ hv0)]
        congr 1; ring
      · rw [if_neg (fun x => e (cn.dvd_of_dvd_mul_right x)), if_neg (fun x => e (iff2.1 x))]
    · rw [if_neg d, if_neg (fun x => d ((dvd_pow_self (v:ℤ) (Nat.succ_ne_zero n)).trans x))]

/-! ### Linearity of the operations -/

theorem pushN_add (N : ℕ) (f g : PhaseCircle → ℝ) : pushN N (f + g) = pushN N f + pushN N g := by
  funext y; simp [pushN, Finset.sum_add_distrib]

theorem pushN_smul (N : ℕ) (a : ℝ) (f : PhaseCircle → ℝ) : pushN N (a • f) = a • pushN N f := by
  funext y; simp [pushN, Finset.mul_sum]

theorem pushN_neg (N : ℕ) (f : PhaseCircle → ℝ) : pushN N (-f) = -pushN N f := by
  funext y; simp [pushN]

theorem pushN_sub (N : ℕ) (f g : PhaseCircle → ℝ) : pushN N (f - g) = pushN N f - pushN N g := by
  rw [sub_eq_add_neg, pushN_add, pushN_neg, ← sub_eq_add_neg]

theorem liftN_add (N : ℕ) (f g : PhaseCircle → ℝ) : liftN N (f + g) = liftN N f + liftN N g := by
  funext y; simp [liftN, add_div]

theorem liftN_smul (N : ℕ) (a : ℝ) (f : PhaseCircle → ℝ) : liftN N (a • f) = a • liftN N f := by
  funext y; simp [liftN, mul_div_assoc]

theorem liftN_neg (N : ℕ) (f : PhaseCircle → ℝ) : liftN N (-f) = -liftN N f := by
  funext y; simp [liftN, neg_div]

theorem liftN_sub (N : ℕ) (f g : PhaseCircle → ℝ) : liftN N (f - g) = liftN N f - liftN N g := by
  rw [sub_eq_add_neg, liftN_add, liftN_neg, ← sub_eq_add_neg]

theorem stepP_sub (u v : ℕ) (f g : PhaseCircle → ℝ) : stepP u v (f - g) = stepP u v f - stepP u v g := by
  simp only [stepP, pushN_sub, liftN_sub]

theorem stepP_smul (u v : ℕ) (a : ℝ) (f : PhaseCircle → ℝ) : stepP u v (a • f) = a • stepP u v f := by
  simp only [stepP, pushN_smul, liftN_smul]

theorem stepP_neg (u v : ℕ) (f : PhaseCircle → ℝ) : stepP u v (-f) = -stepP u v f := by
  simp only [stepP, pushN_neg, liftN_neg]

theorem iterP_sub (u v n : ℕ) (f g : PhaseCircle → ℝ) :
    (stepP u v)^[n] (f - g) = (stepP u v)^[n] f - (stepP u v)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, stepP_sub]

theorem iterP_smul (u v n : ℕ) (a : ℝ) (f : PhaseCircle → ℝ) :
    (stepP u v)^[n] (a • f) = a • (stepP u v)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, stepP_smul]

/-! ### Series of atomic measures -/

/-- Pointwise sum of a series of atomic measures. -/
def aseries (a : ℕ → PhaseCircle → ℝ) (y : PhaseCircle) : ℝ := ∑' n, a n y

section series
variable {a : ℕ → PhaseCircle → ℝ}

theorem summable_uncurry_abs (ha : ∀ n, IsAtomic (a n)) (hs : Summable (fun n => tv (a n))) :
    Summable (fun p : ℕ × PhaseCircle => |a p.1 p.2|) :=
  (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2 ⟨fun n => ha n, hs⟩

theorem summable_pointwise (ha : ∀ n, IsAtomic (a n)) (hs : Summable (fun n => tv (a n)))
    (y : PhaseCircle) : Summable (fun n => a n y) :=
  hs.of_norm_bounded _ (fun n => by rw [Real.norm_eq_abs]; exact abs_le_tv (ha n) y)

theorem summable_tsum_abs (ha : ∀ n, IsAtomic (a n)) (hs : Summable (fun n => tv (a n))) :
    Summable (fun y => ∑' n, |a n y|) :=
  ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).1 (summable_uncurry_abs ha hs).prod_symm).2

theorem isAtomic_aseries (ha : ∀ n, IsAtomic (a n)) (hs : Summable (fun n => tv (a n))) :
    IsAtomic (aseries a) := by
  have hp : ∀ y, Summable (fun n => |a n y|) := fun y =>
    (summable_pointwise ha hs y).abs
  exact (summable_tsum_abs ha hs).of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
    have := norm_tsum_le_tsum_norm (f := fun n => a n y) (by simpa [Real.norm_eq_abs] using hp y)
    simpa [Real.norm_eq_abs, aseries] using this)

theorem tv_aseries_le (ha : ∀ n, IsAtomic (a n)) (hs : Summable (fun n => tv (a n))) :
    tv (aseries a) ≤ ∑' n, tv (a n) := by
  have hp : ∀ y, Summable (fun n => |a n y|) := fun y => (summable_pointwise ha hs y).abs
  have h1 : tv (aseries a) ≤ ∑' y, ∑' n, |a n y| := by
    apply Summable.tsum_le_tsum _ (isAtomic_aseries ha hs) (summable_tsum_abs ha hs)
    intro y
    have := norm_tsum_le_tsum_norm (f := fun n => a n y) (by simpa [Real.norm_eq_abs] using hp y)
    simpa [Real.norm_eq_abs, aseries] using this
  refine h1.trans_eq ?_
  have := (summable_uncurry_abs ha hs).tsum_comm (f := fun n y => |a n y|)
  exact this

theorem fhat_aseries (ha : ∀ n, IsAtomic (a n)) (hs : Summable (fun n => tv (a n))) (k : ℤ) :
    fhat (aseries a) k = ∑' n, fhat (a n) k := by
  unfold fhat aseries
  have hsum : Summable (Function.uncurry fun (n : ℕ) (y : PhaseCircle) => ((a n y : ℝ) : ℂ) * echar (-k) y) := by
    refine (summable_uncurry_abs ha hs).of_norm_bounded _ (fun p => ?_)
    show ‖((a p.1 p.2 : ℝ) : ℂ) * echar (-k) p.2‖ ≤ |a p.1 p.2|
    rw [norm_mul, norm_echar, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [← hsum.tsum_comm]
  apply tsum_congr; intro y
  rw [Complex.ofReal_tsum, ← tsum_mul_right]

theorem pushN_aseries (N : ℕ) (hsum : ∀ y, Summable (fun n => a n y)) :
    pushN N (aseries a) = aseries (fun n => pushN N (a n)) := by
  funext y; simp only [pushN, aseries]
  exact (Summable.tsum_finsetSum (fun l _ => hsum _)).symm

theorem liftN_aseries (N : ℕ) : liftN N (aseries a) = aseries (fun n => liftN N (a n)) := by
  funext x; simp only [liftN, aseries]; exact tsum_div_const.symm

theorem stepP_aseries (u v : ℕ) (hsum : ∀ y, Summable (fun n => a n y)) :
    stepP u v (aseries a) = aseries (fun n => stepP u v (a n)) := by
  simp only [stepP, pushN_aseries u hsum, liftN_aseries]

end series

/-! ### The past series -/

section past
variable (u v : ℕ) (τ : ℝ) (ν : ℤ → PhaseCircle → ℝ)

/-- The `n`-th term `τ^{-(n+1)} Pⁿ Q_u ν_{j-n-1}`. -/
def pastTerm (j : ℤ) (n : ℕ) : PhaseCircle → ℝ :=
  (τ⁻¹)^(n+1) • (stepP u v)^[n] (pushN u (ν (j - n - 1)))

/-- The past series `ηⱼ = -∑ τ^{-(n+1)} Pⁿ Q_u ν_{j-n-1}`. -/
def pastSeries (j : ℤ) : PhaseCircle → ℝ := -aseries (pastTerm u v τ ν j)

variable {u v τ ν} (hu : 0 < u) (hv : 0 < v) (hτ : 1 < τ) (hν : ∀ j, IsAtomic (ν j)) {B : ℝ}
  (hB : ∀ j, tv (ν j) ≤ B)
include hu hv hτ hν hB

omit hτ hB in
theorem isAtomic_pastTerm (j : ℤ) (n : ℕ) : IsAtomic (pastTerm u v τ ν j n) :=
  (isAtomic_iterP hu hv n (isAtomic_pushN hu (hν _))).smul _

theorem tv_pastTerm_le (j : ℤ) (n : ℕ) : tv (pastTerm u v τ ν j n) ≤ (τ⁻¹)^(n+1) * B := by
  have t0 : 0 < τ⁻¹ := inv_pos.2 (zero_lt_one.trans hτ)
  rw [pastTerm, tv_smul, abs_of_pos (pow_pos t0 _)]
  exact mul_le_mul_of_nonneg_left ((tv_iterP_le hu hv n (isAtomic_pushN hu (hν _))).trans
    ((tv_pushN_le hu (hν _)).trans (hB _))) (pow_pos t0 _).le

theorem summable_tv_pastTerm (j : ℤ) : Summable (fun n => tv (pastTerm u v τ ν j n)) := by
  have t0 : 0 < τ⁻¹ := inv_pos.2 (zero_lt_one.trans hτ)
  have t1 : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ
  have g : Summable (fun n : ℕ => (τ⁻¹)^(n+1) * B) := by
    simp_rw [pow_succ]
    exact ((summable_geometric_of_lt_one t0.le t1).mul_right τ⁻¹).mul_right B
  exact g.of_nonneg_of_le (fun _ => tv_nonneg _) (tv_pastTerm_le hu hv hτ hν hB j)

theorem isAtomic_pastSeries (j : ℤ) : IsAtomic (pastSeries u v τ ν j) :=
  (isAtomic_aseries (isAtomic_pastTerm hu hv hν j) (summable_tv_pastTerm hu hv hτ hν hB j)).neg

theorem tv_pastSeries_le (j : ℤ) : tv (pastSeries u v τ ν j) ≤ B / (τ - 1) := by
  have t0 : 0 < τ⁻¹ := inv_pos.2 (zero_lt_one.trans hτ)
  have t1 : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ
  have e : tv (pastSeries u v τ ν j) = tv (aseries (pastTerm u v τ ν j)) := by
    unfold pastSeries tv; simp
  rw [e]
  refine (tv_aseries_le (isAtomic_pastTerm hu hv hν j) (summable_tv_pastTerm hu hv hτ hν hB j)).trans ?_
  have g : Summable (fun n : ℕ => (τ⁻¹)^(n+1) * B) := by
    simp_rw [pow_succ]
    exact ((summable_geometric_of_lt_one t0.le t1).mul_right τ⁻¹).mul_right B
  refine (Summable.tsum_le_tsum (tv_pastTerm_le hu hv hτ hν hB j) (summable_tv_pastTerm hu hv hτ hν hB j) g).trans_eq ?_
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one t0.le t1]
  have h1 : τ - 1 ≠ 0 := by linarith
  have h2 : τ ≠ 0 := by linarith
  have h3 : 1 - τ⁻¹ = (τ - 1) / τ := by field_simp
  rw [h3]; field_simp; ring

theorem summable_pastTerm_pointwise (j : ℤ) (y : PhaseCircle) :
    Summable (fun n => pastTerm u v τ ν j n y) :=
  summable_pointwise (isAtomic_pastTerm hu hv hν j) (summable_tv_pastTerm hu hv hτ hν hB j) y

/-- The recursion `η_{j+1} = τ⁻¹ (P ηⱼ - Q_u νⱼ)`. -/
theorem pastSeries_succ (j : ℤ) :
    pastSeries u v τ ν (j+1) = τ⁻¹ • (stepP u v (pastSeries u v τ ν j) - pushN u (ν j)) := by
  have hsum := summable_pastTerm_pointwise hu hv hτ hν hB
  unfold pastSeries
  rw [stepP_neg, stepP_aseries u v (hsum j)]
  funext y
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, aseries]
  rw [(hsum (j+1) y).tsum_eq_zero_add]
  have e0 : pastTerm u v τ ν (j+1) 0 y = τ⁻¹ * pushN u (ν j) y := by
    simp [pastTerm]
  have e1 : ∀ n, pastTerm u v τ ν (j+1) (n+1) y = τ⁻¹ * stepP u v (pastTerm u v τ ν j n) y := by
    intro n
    simp only [pastTerm, stepP_smul, Function.iterate_succ_apply', Pi.smul_apply, smul_eq_mul]
    rw [show j + 1 - ((n+1 : ℕ) : ℤ) - 1 = j - n - 1 by push_cast; ring]
    ring
  rw [e0]; simp_rw [e1]; rw [tsum_mul_left]; ring

theorem fhat_pastSeries (cop : Nat.Coprime u v) (j k : ℤ) :
    fhat (pastSeries u v τ ν j) k = -∑' n : ℕ, (((τ⁻¹)^(n+1) : ℝ) : ℂ) *
      (if (v:ℤ)^n ∣ k then fhat (ν (j - n - 1)) ((u:ℤ)^(n+1) * (k / (v:ℤ)^n)) else 0) := by
  unfold pastSeries
  rw [fhat_neg, fhat_aseries (isAtomic_pastTerm hu hv hν j) (summable_tv_pastTerm hu hv hτ hν hB j)]
  congr 1; apply tsum_congr; intro n
  rw [pastTerm, fhat_smul, fhat_iterP hu hv cop n (hν _)]

theorem summable_fourier_terms (j k : ℤ) :
    Summable (fun ℓ : ℕ => if (v:ℤ)^ℓ ∣ k then (((τ⁻¹)^ℓ : ℝ) : ℂ) * fhat (ν (j - ℓ)) ((u:ℤ)^ℓ * (k / (v:ℤ)^ℓ))
      else 0) := by
  have t0 : 0 < τ⁻¹ := inv_pos.2 (zero_lt_one.trans hτ)
  have t1 : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ
  refine ((summable_geometric_of_lt_one t0.le t1).mul_right B).of_norm_bounded _ (fun ℓ => ?_)
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos t0 _).le]
    exact mul_le_mul_of_nonneg_left ((norm_fhat_le (hν _) _).trans (hB _)) (pow_pos t0 _).le
  · rw [norm_zero]
    exact mul_nonneg (pow_pos t0 _).le ((tv_nonneg _).trans (hB 0))

/-- **The jump equation.** Under the Fourier conditions the past series solves
`νⱼ = L_v ηⱼ - τ L_u η_{j+1}`. -/
theorem jump_of_fourier (cop : Nat.Coprime u v)
    (FC : ∀ j k, ¬ (u:ℤ) ∣ k → ∑' ℓ : ℕ, (if (v:ℤ)^ℓ ∣ k then (((τ⁻¹)^ℓ : ℝ) : ℂ) *
      fhat (ν (j - ℓ)) ((u:ℤ)^ℓ * (k / (v:ℤ)^ℓ)) else 0) = 0) (j : ℤ) :
    ν j = liftN v (pastSeries u v τ ν j) - τ • liftN u (pastSeries u v τ ν (j+1)) := by
  set η := pastSeries u v τ ν with hη
  have Aj := isAtomic_pastSeries hu hv hτ hν hB j
  have Aj1 := isAtomic_pastSeries hu hv hτ hν hB (j+1)
  have AL1 := isAtomic_liftN hv Aj
  have AL2 := isAtomic_liftN hu Aj1
  have AD : IsAtomic (ν j - liftN v (η j) + τ • liftN u (η (j+1))) :=
    ((hν j).sub AL1).add (AL2.smul τ)
  suffices hD : ν j - liftN v (η j) + τ • liftN u (η (j+1)) = 0 by
    funext y; have := congrFun hD y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linarith
  apply eq_zero_of_fhat AD
  intro k
  have τ0 : τ ≠ 0 := by linarith
  by_cases hk : (u:ℤ) ∣ k
  · obtain ⟨k', rfl⟩ := hk
    rw [show (u:ℤ) * k' = k' * u by ring, ← fhat_pushN hu AD]
    have hQ : pushN u (ν j - liftN v (η j) + τ • liftN u (η (j+1))) = 0 := by
      rw [pushN_add, pushN_sub, pushN_smul, pushN_liftN_comm hu hv cop Aj, pushN_liftN_self hu,
        hη, pastSeries_succ hu hv hτ hν hB j, ← hη]
      funext y
      simp only [stepP, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp
    rw [hQ]; simp [fhat]
  · rw [fhat_add ((hν j).sub AL1) (AL2.smul τ), fhat_sub (hν j) AL1, fhat_smul, fhat_liftN hu Aj1,
      if_neg hk, mul_zero, add_zero, fhat_liftN hv Aj]
    have F := FC j k hk
    rw [(summable_fourier_terms hu hv hτ hν hB j k).tsum_eq_zero_add] at F
    simp only [pow_zero, one_dvd, if_true, Complex.ofReal_one, one_mul, Nat.cast_zero, sub_zero,
      Int.ediv_one] at F
    suffices hS : (if (v:ℤ) ∣ k then fhat (η j) (k / v) else 0) = -∑' n : ℕ, (if (v:ℤ)^(n+1) ∣ k then
        (((τ⁻¹)^(n+1) : ℝ) : ℂ) * fhat (ν (j - ((n+1 : ℕ) : ℤ))) ((u:ℤ)^(n+1) * (k / (v:ℤ)^(n+1))) else 0) by
      rw [hS]; linear_combination F
    by_cases hv' : (v:ℤ) ∣ k
    · obtain ⟨q, rfl⟩ := hv'
      rw [if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (by exact_mod_cast hv.ne'),
        fhat_pastSeries hu hv hτ hν hB cop]
      congr 1; apply tsum_congr; intro n
      have iff2 : (v:ℤ)^(n+1) ∣ (v:ℤ) * q ↔ (v:ℤ)^n ∣ q := by
        rw [pow_succ', mul_dvd_mul_iff_left (by exact_mod_cast hv.ne')]
      rw [show (v:ℤ) * q / (v:ℤ)^(n+1) = q / (v:ℤ)^n by
          rw [pow_succ', Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hv)],
        show j - ((n+1 : ℕ) : ℤ) = j - n - 1 by push_cast; ring]
      by_cases h : (v:ℤ)^n ∣ q
      · rw [if_pos (iff2.2 h), if_pos h]
      · rw [if_neg (fun x => h (iff2.1 x)), if_neg h, mul_zero]
    · rw [if_neg hv']
      have e : ∀ n : ℕ, (if (v:ℤ)^(n+1) ∣ k then (((τ⁻¹)^(n+1) : ℝ) : ℂ) *
            fhat (ν (j - ((n+1 : ℕ) : ℤ))) ((u:ℤ)^(n+1) * (k / (v:ℤ)^(n+1))) else 0) = 0 := by
        intro n
        rw [if_neg (fun x => hv' ((dvd_pow_self (v:ℤ) (Nat.succ_ne_zero n)).trans x))]
      simp_rw [e]; simp

/-- Every uniformly bounded solution of the jump equation is the past series. -/
theorem eq_pastSeries (cop : Nat.Coprime u v) {η : ℤ → PhaseCircle → ℝ} (hη : ∀ j, IsAtomic (η j)) {C : ℝ}
    (hC : ∀ j, tv (η j) ≤ C) (jump : ∀ j, ν j = liftN v (η j) - τ • liftN u (η (j+1))) (j : ℤ) :
    η j = pastSeries u v τ ν j := by
  have τ0 : τ ≠ 0 := by linarith
  have t0 : 0 < τ⁻¹ := inv_pos.2 (zero_lt_one.trans hτ)
  have t1 : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ
  have rec : ∀ i, η (i+1) = τ⁻¹ • (stepP u v (η i) - pushN u (ν i)) := by
    intro i
    have := congrArg (pushN u) (jump i)
    rw [pushN_sub, pushN_smul, pushN_liftN_self hu, pushN_liftN_comm hu hv cop (hη i)] at this
    funext y; have := congrFun this y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stepP] at this ⊢
    field_simp; linarith
  have claim : ∀ n : ℕ, η j = (τ⁻¹)^n • (stepP u v)^[n] (η (j - n)) -
      ∑ i ∈ Finset.range n, pastTerm u v τ ν j i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ]
      have e := rec (j - n - 1)
      rw [show j - n - 1 + 1 = j - n by ring] at e
      rw [e, iterP_smul, iterP_sub, pastTerm, ← Function.iterate_succ_apply,
        show j - ((n+1 : ℕ) : ℤ) = j - n - 1 by push_cast; ring]
      funext y
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply]
      ring
  funext y
  have hs := summable_pastTerm_pointwise hu hv hτ hν hB j y
  have T1 : Tendsto (fun n => ∑ i ∈ Finset.range n, pastTerm u v τ ν j i y) atTop
      (𝓝 (∑' i, pastTerm u v τ ν j i y)) := hs.hasSum.tendsto_sum_nat
  have T2 : Tendsto (fun n => η j y + ∑ i ∈ Finset.range n, pastTerm u v τ ν j i y) atTop (𝓝 0) := by
    have bound : ∀ n, |η j y + ∑ i ∈ Finset.range n, pastTerm u v τ ν j i y| ≤ (τ⁻¹)^n * C := by
      intro n
      have := congrFun (claim n) y
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
      rw [this, sub_add_cancel, abs_mul, abs_of_pos (pow_pos t0 _)]
      exact mul_le_mul_of_nonneg_left ((abs_le_tv (isAtomic_iterP hu hv n (hη _)) y).trans
        ((tv_iterP_le hu hv n (hη _)).trans (hC _))) (pow_pos t0 _).le
    have g : Tendsto (fun n : ℕ => (τ⁻¹)^n * C) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1).mul_const C
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact bound n) g
  have T3 := T2.sub T1
  simp only [add_sub_cancel_right] at T3
  have := tendsto_nhds_unique tendsto_const_nhds T3
  rw [this, pastSeries]; simp [aseries]
theorem fhat_pastSeries_zero (cop : Nat.Coprime u v) (h0 : ∀ i, fhat (ν i) 0 = 0) (j : ℤ) :
    fhat (pastSeries u v τ ν j) 0 = 0 := by
  rw [fhat_pastSeries hu hv hτ hν hB cop]; simp [h0]

end past


end Takagi
