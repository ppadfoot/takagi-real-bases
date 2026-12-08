import Takagi.CancellationFourier
import Takagi.IntervalTrajectory

/-! # Atomic measures on the circle

An absolutely summable function `η : 𝕋 → ℝ` is a purely atomic signed measure.
Multiplication by `N` on the circle is `N`-to-one; its fibres give an
equivalence `𝕋 ≃ 𝕋 × Fin N`. With it we define the pushforward `Q_N` and the
equidistributed lift `L_N`, compute their Fourier coefficients and prove
Fourier uniqueness for atomic measures. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real

/-- The character `y ↦ e(ky)` of the circle. -/
def echar (k : ℤ) (y : PhaseCircle) : ℂ := fourier k y

theorem echar_coe (k : ℤ) (x : ℝ) : echar k (x : PhaseCircle) = cexp2 (k * x) := fourier_eq_cexp2 k x

theorem norm_echar (k : ℤ) (y : PhaseCircle) : ‖echar k y‖ = 1 := by
  induction y using QuotientAddGroup.induction_on with
  | H x => rw [show (QuotientAddGroup.mk x : PhaseCircle) = (x : PhaseCircle) from rfl, echar_coe, norm_cexp2]

theorem echar_add (k : ℤ) (y z : PhaseCircle) : echar k (y + z) = echar k y * echar k z := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    induction z using QuotientAddGroup.induction_on with
    | H w =>
      rw [show (QuotientAddGroup.mk x : PhaseCircle) = (x : PhaseCircle) from rfl,
        show (QuotientAddGroup.mk w : PhaseCircle) = (w : PhaseCircle) from rfl, ← AddCircle.coe_add,
        echar_coe, echar_coe, echar_coe, ← cexp2_add]; ring_nf

theorem echar_nsmul (k : ℤ) (N : ℕ) (y : PhaseCircle) : echar k (N • y) = echar (k * N) y := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    rw [show (QuotientAddGroup.mk x : PhaseCircle) = (x : PhaseCircle) from rfl, ← AddCircle.coe_nsmul,
      echar_coe, echar_coe, nsmul_eq_mul]; push_cast; ring_nf

theorem echar_neg_arg (k : ℤ) (y : PhaseCircle) : echar (-k) y = (starRingEnd ℂ) (echar k y) := by
  unfold echar; rw [fourier_neg]

theorem echar_neg_pt (k : ℤ) (y : PhaseCircle) : echar k (-y) = echar (-k) y := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    rw [show (QuotientAddGroup.mk x : PhaseCircle) = (x : PhaseCircle) from rfl, ← AddCircle.coe_neg,
      echar_coe, echar_coe]; push_cast; ring_nf

/-! ### The `N`-fold covering -/

/-- The `N` preimages of `y` under multiplication by `N`. -/
def preim (N : ℕ) (y : PhaseCircle) (l : Fin N) : PhaseCircle := (((unitRep y + l) / N : ℝ) : PhaseCircle)

theorem nsmul_preim {N : ℕ} (hN : 0 < N) (y : PhaseCircle) (l : Fin N) : N • preim N y l = y := by
  unfold preim
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hN.ne'), AddCircle.coe_add,
    (unitRep_spec y).2]
  have : (((l:ℕ):ℝ) : PhaseCircle) = 0 := by
    rw [show ((l:ℕ):ℝ) = (l:ℕ) • (1:ℝ) by simp, AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero]
  rw [this, add_zero]

theorem unitRep_preim {N : ℕ} (hN : 0 < N) (y : PhaseCircle) (l : Fin N) :
    unitRep (preim N y l) = (unitRep y + l) / N := by
  unfold preim
  rw [unitRep_coe, Int.fract_eq_self]
  have u := (unitRep_spec y).1
  have l1 : (l : ℝ) + 1 ≤ N := by exact_mod_cast l.isLt
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  constructor
  · exact div_nonneg (by linarith [u.1, (Nat.cast_nonneg l : (0:ℝ) ≤ l)]) N0.le
  · rw [div_lt_one N0]; linarith [u.2]

/-- The fibre index of a point. -/
def preimIndex {N : ℕ} (hN : 0 < N) (x : PhaseCircle) : Fin N :=
  ⟨⌊(N:ℝ) * unitRep x⌋.toNat, by
    have u := (unitRep_spec x).1
    have N0 : (0:ℝ) < N := by exact_mod_cast hN
    have : ⌊(N:ℝ) * unitRep x⌋ < N := by
      rw [Int.floor_lt]; push_cast; nlinarith [u.2]
    omega⟩

theorem unitRep_nsmul {N : ℕ} (x : PhaseCircle) : unitRep (N • x) = Int.fract (N * unitRep x) := by
  conv_lhs => rw [← (unitRep_spec x).2]
  rw [← AddCircle.coe_nsmul, unitRep_coe, nsmul_eq_mul]

/-- The `N`-fold covering as an equivalence `𝕋 ≃ 𝕋 × Fin N`. -/
def mulEquiv {N : ℕ} (hN : 0 < N) : PhaseCircle ≃ PhaseCircle × Fin N where
  toFun x := (N • x, preimIndex hN x)
  invFun p := preim N p.1 p.2
  left_inv x := by
    have u := (unitRep_spec x).1
    have N0 : (0:ℝ) < N := by exact_mod_cast hN
    have f0 : 0 ≤ ⌊(N:ℝ) * unitRep x⌋ := Int.floor_nonneg.2 (mul_nonneg N0.le u.1)
    simp only [preim, preimIndex, unitRep_nsmul]
    conv_rhs => rw [← (unitRep_spec x).2]
    congr 1
    rw [Int.fract]
    have : ((⌊(N:ℝ) * unitRep x⌋.toNat : ℕ) : ℝ) = (⌊(N:ℝ) * unitRep x⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg f0
    rw [this]; field_simp
  right_inv p := by
    obtain ⟨y, l⟩ := p
    have N0 : (0:ℝ) < N := by exact_mod_cast hN
    ext
    · exact nsmul_preim hN y l
    · simp only [preimIndex, unitRep_preim hN]
      rw [mul_div_cancel₀ _ N0.ne']
      have u := (unitRep_spec y).1
      have : ⌊unitRep y + (l:ℝ)⌋ = (l:ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [u.1, u.2]
      simp [this]

theorem mulEquiv_symm_apply {N : ℕ} (hN : 0 < N) (p : PhaseCircle × Fin N) :
    (mulEquiv hN).symm p = preim N p.1 p.2 := rfl

theorem mulEquiv_apply_fst {N : ℕ} (hN : 0 < N) (x : PhaseCircle) : (mulEquiv hN x).1 = N • x := rfl

/-- Sums over the circle through the covering. -/
theorem tsum_covering {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {N : ℕ} (hN : 0 < N)
    {f : PhaseCircle → E} (hf : Summable f) :
    ∑' x, f x = ∑' y, ∑ l : Fin N, f (preim N y l) := by
  have hg : Summable (fun p : PhaseCircle × Fin N => f (preim N p.1 p.2)) :=
    (mulEquiv hN).symm.summable_iff.2 hf
  rw [← (mulEquiv hN).symm.tsum_eq]
  simp only [mulEquiv_symm_apply]
  rw [hg.tsum_prod' (fun y => (hasSum_fintype _).summable)]
  exact tsum_congr fun y => (tsum_fintype _)

theorem summable_covering {N : ℕ} (hN : 0 < N) {f : PhaseCircle → ℝ} :
    Summable f ↔ Summable (fun p : PhaseCircle × Fin N => f (preim N p.1 p.2)) :=
  ((mulEquiv hN).symm.summable_iff).symm

/-! ### Atomic measures and their operations -/

/-- Absolutely summable weights. -/
def IsAtomic (η : PhaseCircle → ℝ) : Prop := Summable (fun y => |η y|)

/-- Total variation. -/
def tv (η : PhaseCircle → ℝ) : ℝ := ∑' y, |η y|

/-- Pushforward under multiplication by `N`. -/
def pushN (N : ℕ) (η : PhaseCircle → ℝ) (y : PhaseCircle) : ℝ := ∑ l : Fin N, η (preim N y l)

/-- The lift distributing each atom equally over its `N` preimages. -/
def liftN (N : ℕ) (η : PhaseCircle → ℝ) (x : PhaseCircle) : ℝ := η (N • x) / N

/-- Translation of the atoms by `-t`. -/
def transl (t : PhaseCircle) (η : PhaseCircle → ℝ) (y : PhaseCircle) : ℝ := η (y + t)

/-- Fourier coefficients. -/
def fhat (η : PhaseCircle → ℝ) (k : ℤ) : ℂ := ∑' y, (η y : ℂ) * echar (-k) y

theorem IsAtomic.summable {η : PhaseCircle → ℝ} (h : IsAtomic η) : Summable η :=
  Summable.of_abs h

theorem tv_nonneg (η : PhaseCircle → ℝ) : 0 ≤ tv η := tsum_nonneg fun _ => abs_nonneg _

theorem abs_le_tv {η : PhaseCircle → ℝ} (h : IsAtomic η) (y : PhaseCircle) : |η y| ≤ tv η :=
  le_tsum h y (fun _ _ => abs_nonneg _)

theorem fhat_summable {η : PhaseCircle → ℝ} (h : IsAtomic η) (k : ℤ) :
    Summable (fun y => (η y : ℂ) * echar (-k) y) :=
  Summable.of_norm (h.congr fun y => by rw [norm_mul, norm_echar, mul_one, Complex.norm_real, Real.norm_eq_abs])

theorem norm_fhat_le {η : PhaseCircle → ℝ} (h : IsAtomic η) (k : ℤ) : ‖fhat η k‖ ≤ tv η := by
  unfold fhat tv
  refine (norm_tsum_le_tsum_norm (fhat_summable h k).norm).trans (le_of_eq ?_)
  exact tsum_congr fun y => by rw [norm_mul, norm_echar, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem isAtomic_transl {η : PhaseCircle → ℝ} (h : IsAtomic η) (t : PhaseCircle) : IsAtomic (transl t η) := by
  unfold IsAtomic transl
  have H := (Equiv.addRight t).summable_iff.2 h
  exact H

theorem tv_transl (η : PhaseCircle → ℝ) (t : PhaseCircle) : tv (transl t η) = tv η := by
  unfold tv transl
  have H := (Equiv.addRight t).tsum_eq (fun y => |η y|)
  exact H

theorem isAtomic_pushN {N : ℕ} (hN : 0 < N) {η : PhaseCircle → ℝ} (h : IsAtomic η) : IsAtomic (pushN N η) := by
  have hc := (summable_covering hN).1 h
  have each : Summable (fun y => ∑ l : Fin N, |η (preim N y l)|) :=
    ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).1 hc).2.congr fun y => tsum_fintype _
  exact each.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
    unfold pushN; exact Finset.abs_sum_le_sum_abs _ _)

theorem isAtomic_liftN {N : ℕ} (hN : 0 < N) {η : PhaseCircle → ℝ} (h : IsAtomic η) : IsAtomic (liftN N η) := by
  rw [IsAtomic, summable_covering hN]
  have : Summable (fun p : PhaseCircle × Fin N => |η p.1| / N) := by
    refine (summable_prod_of_nonneg (fun _ => by positivity)).2 ⟨fun y => (hasSum_fintype _).summable, ?_⟩
    refine h.congr fun y => ?_
    rw [tsum_fintype, eq_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  refine this.congr fun p => ?_
  simp only [liftN, nsmul_preim hN, abs_div, Nat.abs_cast]

theorem cexp2_eq_one_iff (t : ℝ) : cexp2 t = 1 ↔ ∃ n : ℤ, t = n := by
  unfold cexp2
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have : (t : ℂ) = n := by
      apply mul_left_cancel₀ hπ; rw [hn]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

theorem echar_one_eq_one_iff (z : PhaseCircle) : echar 1 z = 1 ↔ z = 0 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [show (QuotientAddGroup.mk x : PhaseCircle) = (x : PhaseCircle) from rfl, echar_coe, Int.cast_one,
      one_mul, cexp2_eq_one_iff, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn]; simp⟩

/-- Sums of roots of unity. -/
theorem sum_cexp2_div {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ l : Fin N, cexp2 (k * l / N) = if (N:ℤ) ∣ k then (N:ℂ) else 0 := by
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set ζ := cexp2 (k / N)
  have pw (l : ℕ) : cexp2 (k * l / N) = ζ ^ l := by
    induction l with
    | zero => simp [cexp2_zero]
    | succ l ih => rw [pow_succ, ← ih, ← cexp2_add]; congr 1; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun l => cexp2 (k * l / N))]
  simp_rw [pw]
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    have : ζ = 1 := (cexp2_eq_one_iff _).2 ⟨q, by rw [hq]; push_cast; field_simp⟩
    simp [this]
  · have ne : ζ ≠ 1 := by
      intro e
      obtain ⟨n, hn⟩ := (cexp2_eq_one_iff _).1 e
      apply h; refine ⟨n, ?_⟩
      have : (k:ℝ) = N * n := by field_simp at hn; linarith
      exact_mod_cast this
    have pN : ζ ^ N = 1 := by
      rw [← pw N, show (k:ℝ) * N / N = k by field_simp]
      exact (cexp2_eq_one_iff _).2 ⟨k, rfl⟩
    rw [geom_sum_eq ne, pN, sub_self, zero_div]

theorem fhat_pushN {N : ℕ} (hN : 0 < N) {η : PhaseCircle → ℝ} (h : IsAtomic η) (k : ℤ) :
    fhat (pushN N η) k = fhat η (k * N) := by
  unfold fhat pushN
  rw [tsum_covering hN (fhat_summable h (k * N))]
  apply tsum_congr; intro y
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro l _
  rw [← nsmul_preim hN y l, echar_nsmul, nsmul_preim hN y l]
  congr 2; ring

theorem fhat_liftN {N : ℕ} (hN : 0 < N) {η : PhaseCircle → ℝ} (h : IsAtomic η) (k : ℤ) :
    fhat (liftN N η) k = if (N:ℤ) ∣ k then fhat η (k / N) else 0 := by
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold fhat
  rw [tsum_covering hN (fhat_summable (isAtomic_liftN hN h) k)]
  have inner (y : PhaseCircle) : ∑ l : Fin N, ((η (N • preim N y l) / N : ℝ) : ℂ) * echar (-k) (preim N y l) =
      (η y : ℂ) * ((1 / N : ℂ) * cexp2 (-k * unitRep y / N) * ∑ l : Fin N, cexp2 (((-k:ℤ):ℝ) * l / N)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [nsmul_preim hN, preim, echar_coe, show (((-k:ℤ):ℝ)) * ((unitRep y + l) / N) =
      -k * unitRep y / N + (((-k:ℤ):ℝ)) * l / N by push_cast; ring, cexp2_add]
    push_cast; ring
  rw [tsum_congr (fun y => (show ∑ l : Fin N, ((liftN N η (preim N y l) : ℝ) : ℂ) * echar (-k) (preim N y l) = _
    from inner y))]
  simp_rw [sum_cexp2_div hN, Int.dvd_neg]
  split_ifs with hk
  · obtain ⟨q, rfl⟩ := hk
    have hq : (N:ℤ) * q / N = q := by rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hN.ne')]
    rw [hq]
    apply tsum_congr; intro y
    have e : echar (-q) y = cexp2 (((-q:ℤ):ℝ) * unitRep y) := by
      conv_lhs => rw [← (unitRep_spec y).2]
      exact echar_coe _ _
    rw [e]
    have : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show -(((N:ℤ) * q : ℤ) : ℝ) * unitRep y / N = ((-q : ℤ) : ℝ) * unitRep y by
      push_cast; field_simp; ring]
    field_simp
  · simp

theorem fhat_transl {η : PhaseCircle → ℝ} (h : IsAtomic η) (t : PhaseCircle) (k : ℤ) :
    fhat (transl t η) k = echar k t * fhat η k := by
  unfold fhat transl
  rw [← tsum_mul_left]
  have e := (Equiv.subRight t).tsum_eq (fun z => (η (z + t) : ℂ) * echar (-k) z)
  rw [← e]
  apply tsum_congr; intro z
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [sub_eq_add_neg, echar_add, echar_neg_pt, neg_neg]
  ring

theorem fhat_zero_eq (η : PhaseCircle → ℝ) : fhat η 0 = ((∑' y, η y : ℝ) : ℂ) := by
  unfold fhat
  rw [Complex.ofReal_tsum]
  apply tsum_congr; intro y
  have : echar (-0) y = 1 := by unfold echar; simp
  rw [this, mul_one]

/-- **Fourier uniqueness for atomic measures.** -/
theorem eq_zero_of_fhat {η : PhaseCircle → ℝ} (h : IsAtomic η) (hz : ∀ k, fhat η k = 0) : η = 0 := by
  funext y0
  let D (K : ℕ) (z : PhaseCircle) : ℂ := (1 / K : ℂ) * ∑ k ∈ Finset.range K, echar k z
  have Dlim (z : PhaseCircle) : Tendsto (fun K => D K z) atTop (𝓝 (if z = 0 then 1 else 0)) := by
    split_ifs with hz0
    · subst hz0
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with K hK
      simp only [D]
      have : ∀ k : ℕ, echar k 0 = 1 := fun k => by unfold echar; simp
      simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
      field_simp
    · set ζ := echar 1 z
      have ne : ζ ≠ 1 := fun e => hz0 ((echar_one_eq_one_iff z).1 e)
      have pw (k : ℕ) : echar k z = ζ ^ k := by
        induction k with
        | zero => unfold echar; simp
        | succ k ih =>
          rw [pow_succ, ← ih]
          show fourier ((k+1 : ℕ) : ℤ) z = fourier (k : ℤ) z * fourier 1 z
          push_cast; exact fourier_add
      have bound (K : ℕ) : ‖∑ k ∈ Finset.range K, echar k z‖ ≤ 2 / ‖ζ - 1‖ := by
        simp_rw [pw]; rw [geom_sum_eq ne, norm_div]
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, show ‖ζ‖ = 1 from norm_echar 1 z, one_pow, norm_one]; norm_num
      have lim : Tendsto (fun K : ℕ => (1 / K : ℂ)) atTop (𝓝 0) := by
        have := tendsto_one_div_atTop_nhds_zero_nat
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
        refine (h2.congr fun K => ?_).trans (by simp)
        simp
      apply squeeze_zero_norm (a := fun K : ℕ => ‖(1 / K : ℂ)‖ * (2 / ‖ζ - 1‖)) (fun K => by
        simp only [D]; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bound K) (norm_nonneg _))
      simpa using (lim.norm.mul_const (2 / ‖ζ - 1‖))
  have S : Tendsto (fun K => ∑' y, (η y : ℂ) * D K (y0 - y)) atTop
      (𝓝 (∑' y, (η y : ℂ) * (if y0 - y = 0 then 1 else 0))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun y => |η y|) h
      (fun y => (Dlim (y0 - y)).const_mul _) (Eventually.of_forall fun K y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK; simp [D]
    simp only [D]
    rw [norm_mul]
    calc ‖(1 / K : ℂ)‖ * ‖∑ k ∈ Finset.range K, echar k (y0 - y)‖ ≤ (1 / K) * K := by
          apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
          · simp
          · refine (norm_sum_le _ _).trans ?_
            simp [norm_echar]
      _ = 1 := by field_simp
  have val : ∑' y, (η y : ℂ) * (if y0 - y = 0 then 1 else 0) = η y0 := by
    rw [tsum_eq_single y0]
    · simp
    · intro y hy; simp [sub_eq_zero, Ne.symm hy]
  have zero : ∀ K, ∑' y, (η y : ℂ) * D K (y0 - y) = 0 := by
    intro K
    simp only [D]
    have each (y : PhaseCircle) : (η y : ℂ) * ((1 / K : ℂ) * ∑ k ∈ Finset.range K, echar k (y0 - y)) =
        (1 / K : ℂ) * ∑ k ∈ Finset.range K, echar k y0 * ((η y : ℂ) * echar (-k) y) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [sub_eq_add_neg, echar_add, echar_neg_pt]; ring
    simp_rw [each]
    rw [tsum_mul_left, Summable.tsum_finsetSum (s := Finset.range K)
      (f := fun (k : ℕ) (y : PhaseCircle) => echar k y0 * ((η y : ℂ) * echar (-(k:ℤ)) y))
      (fun k _ => (fhat_summable h (k:ℤ)).mul_left _)]
    simp_rw [tsum_mul_left]
    have : ∀ k ∈ Finset.range K, echar k y0 * ∑' y, (η y : ℂ) * echar (-(k:ℤ)) y = 0 := by
      intro k _; rw [show (∑' y, (η y : ℂ) * echar (-(k:ℤ)) y) = fhat η k from rfl, hz, mul_zero]
    rw [Finset.sum_eq_zero this, mul_zero]
  rw [val] at S
  simp_rw [zero] at S
  have := tendsto_nhds_unique S tendsto_const_nhds
  simp only [Pi.zero_apply]
  exact_mod_cast this

end Takagi
