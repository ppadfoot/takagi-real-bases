import Takagi.Fourier

/-! Arithmetic and absolute estimates for the frequency-one resonance series. -/
noncomputable section
namespace Takagi
open MeasureTheory AddCircle

/-- The nonnegative powers of a real base which are positive integers. -/
def IntegralPower (b : ℝ) (n : ℕ) : Prop := ∃ k : ℕ, b^n = k

private theorem rat_nat_root {q : ℚ} (hq : 0 ≤ q) {h : ℕ} (hh : 0 < h)
    {k : ℕ} (eqn : q^h = k) : ∃ t : ℕ, q = t := by
  have hd : q.den^h = 1 := by simpa using congrArg Rat.den eqn
  have hd1 : q.den = 1 := by
    by_contra hn
    have := one_lt_pow₀ (show 1 < q.den by have := q.den_pos; omega) hh.ne'
    omega
  have hz := q.den_eq_one_iff.mp hd1
  have nonneg : 0 ≤ q.num := by exact_mod_cast (hq.trans_eq hz.symm : (0:ℚ) ≤ q.num)
  refine ⟨q.num.toNat, ?_⟩
  rw [← hz]
  exact_mod_cast (Int.toNat_of_nonneg nonneg).symm

/-- A least positive integer-valued power generates all integer-valued powers. -/
theorem integralPower_iff_dvd {b : ℝ} (hb : 1 < b) {h m : ℕ} (hh : 0 < h)
    (hm : b^h = m) (least : ∀ i, 0 < i → i < h → ¬ IntegralPower b i) (n : ℕ) :
    IntegralPower b n ↔ h ∣ n := by
  constructor
  · rintro ⟨k,hk⟩
    apply Nat.dvd_of_mod_eq_zero
    by_contra nz
    apply least (n%h) (Nat.pos_of_ne_zero nz) (Nat.mod_lt _ hh)
    have hm0 : 0 < (m:ℝ) := hm ▸ pow_pos (zero_lt_one.trans hb) _
    let q : ℚ := (k:ℚ)/(m:ℚ)^(n/h)
    have decomp : b^(n%h) * (m:ℝ)^(n/h) = (k:ℝ) := by
      rw [← hm, ← pow_mul, ← pow_add, Nat.mod_add_div, hk]
    have hq : (q:ℝ) = b^(n%h) := by
      dsimp [q]; push_cast
      exact (div_eq_iff (pow_ne_zero _ hm0.ne')).mpr decomp.symm
    have hpow : (q:ℝ)^h = ((m^(n%h):ℕ):ℝ) := by
      rw [hq, ← pow_mul, Nat.mul_comm, pow_mul, hm, Nat.cast_pow]
    have qpos : 0 ≤ (q:ℝ) := hq ▸ (pow_pos (zero_lt_one.trans hb) _).le
    obtain ⟨t,ht⟩ := rat_nat_root (by exact_mod_cast qpos) hh (by exact_mod_cast hpow : q^h = (m^(n%h):ℕ))
    exact ⟨t,hq.symm.trans (by exact_mod_cast ht)⟩
  · rintro ⟨j,rfl⟩
    exact ⟨m^j,by rw [pow_mul,hm,Nat.cast_pow]⟩

/-- Period-one Fourier coefficient of the tent at a natural frequency. -/
def tentCoeff (k : ℕ) : ℂ :=
  fourierCoeffOn (a := 0) (b := 1) (by norm_num) (fun x => (tent x : ℂ)) (k:ℤ)

theorem tentCoeff_one : tentCoeff 1 = -((Real.pi:ℂ)^2)⁻¹ := by
  rw [tentCoeff, tent_fourier 1 (by decide)]
  ring

theorem tentCoeff_even {k : ℕ} (hk : k ≠ 0) (he : Even k) : tentCoeff k = 0 := by
  rw [tentCoeff, tent_fourier k hk, he.neg_one_pow]; simp

theorem norm_tentCoeff_le {k : ℕ} (hk : k ≠ 0) :
    ‖tentCoeff k‖ ≤ (Real.pi^2)⁻¹ / (k:ℝ)^2 := by
  rw [tentCoeff,tent_fourier k hk,norm_div,norm_mul,norm_mul,norm_pow,norm_pow]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    Complex.norm_natCast, Complex.norm_ofNat]
  have hnum := norm_sub_le ((-1:ℂ)^k) 1
  simp at hnum
  calc
    _ ≤ 2/(2*Real.pi^2*(k:ℝ)^2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- A unit phase factor at each resonance. Here v represents λ^h and m represents b^h. -/
def resonantTerm (v : ℝ) (m : ℕ) (z : ℕ → ℂ) (j : ℕ) : ℂ :=
  ((v:ℂ)⁻¹)^j * z j * tentCoeff (m^j)

theorem resonant_sum_lower {v : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hv : (m:ℝ)⁻¹ < v) (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    (2*Real.pi^2)⁻¹ ≤ ‖∑' j, resonantTerm v m z j‖ := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hv0 := (inv_pos.mpr hm0).trans hv
  let c := (Real.pi^2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have first : ‖resonantTerm v m z 0‖ = c := by
    simp [resonantTerm,tentCoeff_one,norm_mul,hz,c,Complex.norm_real,abs_of_pos Real.pi_pos]
  by_cases e : Even m
  · have hs : ∀ j : ℕ, j ≠ 0 → resonantTerm v m z j = 0 := by
      intro j hj
      rw [resonantTerm,tentCoeff_even (pow_ne_zero _ (by omega)) (e.pow_of_ne_zero hj), mul_zero]
    rw [tsum_eq_single 0 hs,first]
    dsimp [c]; apply inv_anti₀ (by positivity); nlinarith [sq_pos_of_pos Real.pi_pos]
  · have hm3 : 3 ≤ m := by
      by_contra! h
      have eq : m = 2 := by omega
      exact e (eq ▸ (by decide : Even 2))
    have hvm : 1 < v*(m:ℝ) := (inv_lt_iff_one_lt_mul₀ hm0).mp hv
    let q := v⁻¹/(m:ℝ)^2
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hq : q ≤ 1/3 := by
      dsimp [q]; rw [inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm3' : 3 ≤ (m:ℝ) := by exact_mod_cast hm3
      nlinarith [mul_le_mul_of_nonneg_right hvm.le hm0.le]
    have bound (j : ℕ) : ‖resonantTerm v m z j‖ ≤ c*(1/3:ℝ)^j := by
      rw [resonantTerm,norm_mul,norm_mul,hz, mul_one,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv0]
      calc
        _ ≤ v⁻¹^j * (c/((m^j:ℕ):ℝ)^2) := mul_le_mul_of_nonneg_left (norm_tentCoeff_le (pow_ne_zero _ (by omega))) (by positivity)
        _ = c*q^j := by dsimp [q]; rw [div_pow,Nat.cast_pow,← pow_mul, Nat.mul_comm j 2,pow_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq _) hc.le
    have geom := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/3) (by norm_num)).mul_left c
    have sum := geom.of_norm_bounded _ bound
    have tail : ‖∑' j : ℕ, resonantTerm v m z (j+1)‖ ≤ c/2 := by
      have g := (summable_nat_add_iff 1).2 geom
      have bnd := fun j : ℕ => bound (j+1)
      have normsum := g.of_nonneg_of_le (fun j => norm_nonneg _) bnd
      apply (norm_tsum_le_tsum_norm normsum).trans
      apply (normsum.tsum_le_tsum bnd g).trans
      simp only [pow_succ,← mul_assoc,tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/3) (by norm_num)]
      linarith
    rw [sum.tsum_eq_zero_add]
    have tri := norm_sub_norm_le (resonantTerm v m z 0) (-(∑' j : ℕ, resonantTerm v m z (j+1)))
    rw [norm_neg,sub_neg_eq_add,first] at tri
    have : (2*Real.pi^2)⁻¹ = c/2 := by dsimp [c]; ring
    linarith

open scoped Classical in
/-- Contribution at scale -n to the frequency-one series. A scale contributes
only when its required profile frequency b^n is an integer. -/
def firstTerm (b lam : ℝ) (z : ℕ → ℂ) (n : ℕ) : ℂ :=
  if H : IntegralPower b n then
    ((lam:ℂ)⁻¹)^n * z n * tentCoeff (Classical.choose H)
  else 0

private theorem firstTerm_eq {b lam : ℝ} (z : ℕ → ℂ) {n k : ℕ} (h : b^n = k) :
    firstTerm b lam z n = ((lam:ℂ)⁻¹)^n * z n * tentCoeff k := by
  classical
  have H : IntegralPower b n := ⟨k,h⟩
  have hk : Classical.choose H = k := by exact_mod_cast (Classical.choose_spec H).symm.trans h
  simp [firstTerm,H,hk]

/-- Without integer-valued positive powers the entire resonance series is its
zeroth-scale term. -/
theorem first_harmonic_nonresonant {b lam : ℝ} (H : ∀ n : ℕ, 0 < n → ¬ IntegralPower b n)
    (z : ℕ → ℂ) : (∑' n, firstTerm b lam z n) = z 0 * tentCoeff 1 := by
  classical
  have zero (n : ℕ) (hn : n ≠ 0) : firstTerm b lam z n = 0 := by
    simp [firstTerm, H n (Nat.pos_of_ne_zero hn)]
  rw [tsum_eq_single 0 zero,firstTerm_eq z (show b^0=(1:ℕ) by simp)]
  simp

/-- The arithmetic frequency-one coefficient is uniformly separated from zero,
including all resonant bases and all unit phase factors. -/
theorem first_harmonic_lower {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam)
    (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    (2*Real.pi^2)⁻¹ ≤ ‖∑' n, firstTerm b lam z n‖ := by
  classical
  have hb0 := zero_lt_one.trans hb
  by_cases H : ∃ h : ℕ, 0 < h ∧ IntegralPower b h
  · let h := Nat.find H
    obtain ⟨hh, m, hm⟩ := Nat.find_spec H
    change 0 < h at hh
    change b^h = m at hm
    have least (i : ℕ) (hi : 0 < i) (hi' : i < h) (hint : IntegralPower b i) : False :=
      Nat.find_min H hi' ⟨hi,hint⟩
    have integral := integralPower_iff_dvd hb hh hm least
    have inj : Function.Injective (fun j : ℕ => h*j) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hh he
    have support : Function.support (firstTerm b lam z) ⊆ Set.range (fun j : ℕ => h*j) := by
      intro i hi
      by_contra hn
      have nint : ¬ IntegralPower b i := fun e => hn ((integral i).mp e |>.imp fun _ h' => h'.symm)
      exact hi (by simp [firstTerm,nint])
    rw [← inj.tsum_eq support]
    have eq (j : ℕ) : firstTerm b lam z (h*j) = resonantTerm (lam^h) m (fun k => z (h*k)) j := by
      rw [firstTerm_eq z (show b^(h*j)=(m^j:ℕ) by rw [pow_mul,hm,Nat.cast_pow])]
      simp [resonantTerm,pow_mul,Complex.ofReal_pow,inv_pow]
    simp_rw [eq]
    have hm1 : 1 < (m:ℝ) := hm ▸ one_lt_pow₀ hb hh.ne'
    have hm2 : 2 ≤ m := by exact_mod_cast (by exact_mod_cast hm1 : 1<m)
    apply resonant_sum_lower hm2 _ _ (fun j => hz _)
    rw [← hm,← inv_pow]
    exact pow_lt_pow_left₀ hs (inv_nonneg.mpr hb0.le) hh.ne'
  · have zero (n : ℕ) (hn : n ≠ 0) : firstTerm b lam z n = 0 := by
      have nint : ¬ IntegralPower b n := fun e => H ⟨n,Nat.pos_of_ne_zero hn,e⟩
      simp [firstTerm,nint]
    rw [tsum_eq_single 0 zero,firstTerm_eq z (show b^0=(1:ℕ) by simp)]
    simp [tentCoeff_one,norm_mul,hz,Complex.norm_real,abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)

/-- With the actual unit complex phases exp(2πi bⁿθ₋ₙ). -/
theorem phase_first_harmonic_lower {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam)
    (V : ℤ → ℝ) :
    (2*Real.pi^2)⁻¹ ≤ ‖∑' n : ℕ, firstTerm b lam
      (fun j => Complex.exp (((2*Real.pi*b^j*V (-(j:ℤ)) : ℝ):ℂ)*Complex.I)) n‖ := by
  apply first_harmonic_lower hb hs
  intro j
  exact Complex.norm_exp_ofReal_mul_I _
end Takagi
