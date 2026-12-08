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

end Takagi
