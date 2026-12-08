import Takagi.JumpEquation
import Takagi.CancellationFourier

/-! # Cancellation and the Fourier conditions of the jump equation

For a polygonal profile `ψ = m + ∑ cᵢ B(x - aᵢ)` the second derivative is the
knot measure `∑ cᵢ δ_{aᵢ}`. A two-sided phase is cancelling exactly when all
frequency sums `∑_{k bʲ = D} λʲ âₖ e(k θⱼ)` vanish (`D ≠ 0`). When `bʰ = u/v` is
the least rational power, the frequency sums are, up to nonzero factors, the
sums of the Fourier conditions of the jump equation. -/

noncomputable section
namespace Takagi
open Set Filter Complex
open scoped Real Topology

/-! ### The knot measure -/

/-- The knot measure `∑ cᵢ δ_{aᵢ}`. -/
def knotMeasure {n : ℕ} (a c : Fin n → ℝ) (y : PhaseCircle) : ℝ :=
  ∑ i, if ((a i : ℝ) : PhaseCircle) = y then c i else 0

/-- The knots on the circle. -/
def knotSet {n : ℕ} (a : Fin n → ℝ) : Finset PhaseCircle :=
  Finset.univ.image (fun i => ((a i : ℝ) : PhaseCircle))

section knots
variable {n : ℕ} (a c : Fin n → ℝ)

theorem knotMeasure_eq_zero {y : PhaseCircle} (hy : y ∉ knotSet a) : knotMeasure a c y = 0 := by
  unfold knotMeasure
  apply Finset.sum_eq_zero; intro i _
  rw [if_neg]; intro e; exact hy (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e⟩)

theorem isAtomic_knotMeasure : IsAtomic (knotMeasure a c) :=
  summable_of_ne_finset_zero (s := knotSet a) (fun y hy => by rw [knotMeasure_eq_zero a c hy, abs_zero])

theorem fhat_knotMeasure (k : ℤ) : fhat (knotMeasure a c) k = jumpHat a c k := by
  unfold fhat knotMeasure jumpHat
  have e : ∀ y : PhaseCircle, ((∑ i, if ((a i : ℝ) : PhaseCircle) = y then c i else 0 : ℝ) : ℂ) *
      echar (-k) y = ∑ i, if y = ((a i : ℝ) : PhaseCircle) then (c i : ℂ) * cexp2 (-(k * a i)) else 0 := by
    intro y
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : ((a i : ℝ) : PhaseCircle) = y
    · rw [if_pos h, if_pos h.symm, ← h, echar_coe]; push_cast; ring_nf
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  simp_rw [e]
  rw [Summable.tsum_finsetSum (fun i _ => (hasSum_ite_eq _ _).summable)]
  exact Finset.sum_congr rfl fun i _ => tsum_ite_eq _ _

/-- The second derivative of `ψ(· + θⱼ)`. -/
def jumpMeas (θ : ℤ → ℝ) (j : ℤ) : PhaseCircle → ℝ := transl ((θ j : ℝ) : PhaseCircle) (knotMeasure a c)

theorem isAtomic_jumpMeas (θ : ℤ → ℝ) (j : ℤ) : IsAtomic (jumpMeas a c θ j) :=
  isAtomic_transl (isAtomic_knotMeasure a c) _

theorem tv_jumpMeas (θ : ℤ → ℝ) (j : ℤ) : tv (jumpMeas a c θ j) = tv (knotMeasure a c) :=
  tv_transl _ _

theorem fhat_jumpMeas (θ : ℤ → ℝ) (j k : ℤ) :
    fhat (jumpMeas a c θ j) k = cexp2 (k * θ j) * jumpHat a c k := by
  rw [jumpMeas, fhat_transl (isAtomic_knotMeasure a c), fhat_knotMeasure, echar_coe]

end knots

/-! ### Frequency sums -/

/-- The weight of a term of the increment series. -/
def freqWeight {n : ℕ} (a c : Fin n → ℝ) (lam : ℝ) (θ : ℤ → ℝ) (p : ℤ × ℤ) : ℂ :=
  ((lam ^ p.1 : ℝ) : ℂ) * coefA a c p.2 * cexp2 (p.2 * θ p.1)

/-- The frequency sum at frequency `D`. -/
def freqSum {n : ℕ} (a c : Fin n → ℝ) (b lam : ℝ) (θ : ℤ → ℝ) (D : ℝ) : ℂ :=
  ∑' p : ℤ × ℤ, if incFreq b p = D then freqWeight a c lam θ p else 0

theorem height_zero_point (ψ : ℝ → ℝ) (b lam : ℝ) (θ : ℤ → ℝ) : height ψ b lam θ 0 = 0 := by
  simp [height, incrementTerm]

/-- Vanishing of all frequency sums implies cancellation. -/
theorem cancelling_of_freqSum {ψ : ℝ → ℝ} (hψ : Polygonal ψ) {n : ℕ} {a c : Fin n → ℝ} {m : ℝ}
    (repr : ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i))
    {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) {θ : ℤ → ℝ}
    (hF : ∀ D ≠ 0, freqSum a c b lam θ D = 0) : Cancelling ψ b lam θ := by
  intro x
  have H := increment_series hψ repr hb hs h1 θ x 0
  simp only [zero_add, height_zero_point, sub_zero, mul_zero, cexp2_zero, mul_one] at H
  have hsum : Summable (incCoef a c b lam θ x) := (incCoef_summable a c hb hs h1 θ x).of_norm
  have fib := hsum.hasSum.tsum_fiberwise (incFreq b)
  have zero : ∀ D : ℝ, ∑' p : incFreq b ⁻¹' {D}, incCoef a c b lam θ x p = 0 := by
    intro D
    have e : ∀ p : incFreq b ⁻¹' {D}, incCoef a c b lam θ x p =
        freqWeight a c lam θ p * (cexp2 (D * x) - 1) := by
      rintro ⟨p, hp⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
      simp only [incCoef, freqWeight]
      rw [← hp, incFreq]
    simp_rw [e]
    rw [tsum_mul_right]
    by_cases hD : D = 0
    · subst hD; simp [cexp2_zero]
    · have := hF D hD
      rw [freqSum] at this
      rw [tsum_subtype (incFreq b ⁻¹' {D}) (freqWeight a c lam θ)]
      have e2 : (incFreq b ⁻¹' {D}).indicator (freqWeight a c lam θ) =
          fun p => if incFreq b p = D then freqWeight a c lam θ p else 0 := by
        funext p
        by_cases hp : incFreq b p = D
        · rw [if_pos hp, Set.indicator_of_mem (by simpa using hp)]
        · rw [if_neg hp, Set.indicator_of_not_mem (by simpa using hp)]
      rw [e2, this, zero_mul]
  simp_rw [zero] at fib
  have := fib.unique hasSum_zero
  rw [this] at H
  exact_mod_cast H

/-! ### Least rational powers -/

/-- `bʰ = u/v` in lowest terms is the least rational power of `b`. -/
structure RatPowData (b : ℝ) (h u v : ℕ) : Prop where
  h_pos : 0 < h
  v_pos : 0 < v
  v_lt : v < u
  cop : Nat.Coprime u v
  pow_eq : b ^ h = (u : ℝ) / v
  dvd_of_rat : ∀ n : ℤ, (∃ q : ℚ, b ^ n = q) → (h : ℤ) ∣ n

theorem exists_ratPowData {b : ℝ} (hb : 1 < b) (h0 : ∃ h : ℕ, 0 < h ∧ ∃ q : ℚ, b ^ h = q) :
    ∃ h u v, RatPowData b h u v := by
  classical
  have b0 : 0 < b := zero_lt_one.trans hb
  obtain ⟨hpos, q, hq⟩ := Nat.find_spec h0
  have q1 : (1:ℝ) < q := by rw [← hq]; exact one_lt_pow₀ hb hpos.ne'
  have q1' : (1:ℚ) < q := by exact_mod_cast q1
  have num_pos : 0 < q.num := Rat.num_pos.2 (zero_lt_one.trans q1')
  have hnum : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    have := Int.toNat_of_nonneg num_pos.le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  have qdef : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have den0 : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  refine ⟨Nat.find h0, q.num.toNat, q.den, ⟨hpos, q.den_pos, ?_, ?_, ?_, ?_⟩⟩
  · have : (q.den : ℝ) < q.num := by
      rw [qdef, one_lt_div den0] at q1; exact q1
    have : (q.den : ℤ) < q.num := by exact_mod_cast this
    omega
  · have hr := q.reduced
    have : q.num.toNat = q.num.natAbs := by omega
    rw [this]; exact hr
  · rw [hq, qdef, hnum]
  · rintro n ⟨q', hq'⟩
    have hh0 : ((Nat.find h0 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
    have r0 : 0 ≤ n % (Nat.find h0 : ℤ) := Int.emod_nonneg _ hh0
    have rlt : n % (Nat.find h0 : ℤ) < Nat.find h0 := Int.emod_lt_of_pos _ (by exact_mod_cast hpos)
    have decomp : (Nat.find h0 : ℤ) * (n / Nat.find h0) + n % Nat.find h0 = n := Int.ediv_add_emod n _
    have brat : b ^ (n % (Nat.find h0 : ℤ)) = ((q' / q ^ (n / (Nat.find h0 : ℤ)) : ℚ) : ℝ) := by
      have e1 : b ^ n = (b ^ (Nat.find h0)) ^ (n / (Nat.find h0 : ℤ)) * b ^ (n % (Nat.find h0 : ℤ)) := by
        conv_lhs => rw [← decomp]
        rw [zpow_add₀ b0.ne', zpow_mul, zpow_natCast]
      have e2 : (b ^ (Nat.find h0)) ^ (n / (Nat.find h0 : ℤ)) ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ b0.ne')
      rw [hq] at e1 e2
      push_cast
      rw [← hq', e1]; field_simp
    by_contra hnd
    have rne : n % (Nat.find h0 : ℤ) ≠ 0 := fun e => hnd (Int.dvd_of_emod_eq_zero e)
    have tpos : 0 < (n % (Nat.find h0 : ℤ)).toNat := by omega
    have tlt : (n % (Nat.find h0 : ℤ)).toNat < Nat.find h0 := by omega
    apply Nat.find_min h0 tlt
    refine ⟨tpos, q' / q ^ (n / (Nat.find h0 : ℤ)), ?_⟩
    rw [← brat, ← zpow_natCast, Int.toNat_of_nonneg r0]

/-- The rational base `u/v` is its own least rational power. -/
theorem ratPowData_rat {u v : ℕ} (hv : 0 < v) (hvu : v < u) (cop : Nat.Coprime u v) :
    RatPowData ((u : ℝ) / v) 1 u v :=
  ⟨one_pos, hv, hvu, cop, pow_one _, fun _ _ => one_dvd _⟩

/-! ### Frequency classes -/

/-- The time-frequency pairs of the frequency class of `k bʲ`. -/
def classPt (h u v : ℕ) (j k : ℤ) (ℓ : ℕ) : ℤ × ℤ := (j - h * ℓ, (u:ℤ)^ℓ * (k / (v:ℤ)^ℓ))

theorem classPt_injective {h : ℕ} (hpos : 0 < h) (u v : ℕ) (j k : ℤ) :
    Function.Injective (classPt h u v j k) := by
  intro ℓ ℓ' e
  have := congrArg Prod.fst e
  simp only [classPt, sub_right_inj] at this
  have h0 : (h:ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  exact_mod_cast mul_left_cancel₀ h0 this

section classes
variable {b : ℝ} {h u v : ℕ} (RP : RatPowData b h u v)
include RP

theorem RatPowData.u_pos : 0 < u := RP.v_pos.trans RP.v_lt

theorem RatPowData.int_coprime (t : ℕ) : IsCoprime (u:ℤ) ((v:ℤ)^t) :=
  (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact RP.cop)).pow_right

theorem RatPowData.int_coprime' (t : ℕ) : IsCoprime ((v:ℤ)^t) ((u:ℤ)^t) :=
  (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact RP.cop.symm)).pow

/-- Every pair of a frequency class lies on the backward orbit of its latest representative. -/
theorem classify (hb : 1 < b) {j k : ℤ} (hk : ¬ (u:ℤ) ∣ k) {p : ℤ × ℤ} (hp2 : p.2 ≠ 0)
    (hf : incFreq b p = k * b^j) : ∃ ℓ : ℕ, (v:ℤ)^ℓ ∣ k ∧ p = classPt h u v j k ℓ := by
  have b0 : 0 < b := zero_lt_one.trans hb
  have v0 : (0:ℝ) < v := by exact_mod_cast RP.v_pos
  have u0 : (0:ℝ) < u := by exact_mod_cast RP.u_pos
  have p2 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp2
  have rat : ∃ q : ℚ, b ^ (p.1 - j) = q := by
    refine ⟨(k : ℚ) / p.2, ?_⟩
    rw [zpow_sub₀ b0.ne']
    simp only [incFreq] at hf
    push_cast
    field_simp
    linear_combination hf
  obtain ⟨m, hm⟩ := RP.dvd_of_rat _ rat
  have key : (p.2 : ℝ) * ((u:ℝ) / v) ^ m = k := by
    have e : b ^ p.1 = b ^ j * ((u:ℝ) / v) ^ m := by
      rw [show p.1 = j + h * m by omega, zpow_add₀ b0.ne', zpow_mul, zpow_natCast, RP.pow_eq]
    simp only [incFreq] at hf
    rw [e] at hf
    have bj : b ^ j ≠ 0 := zpow_ne_zero _ b0.ne'
    apply mul_right_cancel₀ bj
    linear_combination hf
  rcases Int.eq_nat_or_neg m with ⟨t, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos t with rfl | tpos
    · refine ⟨0, by simp, ?_⟩
      simp only [Nat.cast_zero, zpow_zero, mul_one] at key
      have : p.2 = k := by exact_mod_cast key
      ext
      · simp [classPt]; omega
      · simp [classPt, this]
    · exfalso
      have e : ((p.2 * (u:ℤ)^t : ℤ) : ℝ) = ((k * (v:ℤ)^t : ℤ) : ℝ) := by
        push_cast
        rw [zpow_natCast, div_pow] at key
        field_simp at key
        linear_combination key
      have e' : p.2 * (u:ℤ)^t = k * (v:ℤ)^t := by exact_mod_cast e
      apply hk
      have : (u:ℤ) ∣ k * (v:ℤ)^t := by
        rw [← e']; exact (dvd_pow_self _ tpos.ne').mul_left _
      exact (RP.int_coprime t).dvd_of_dvd_mul_right this
  · have e : ((p.2 * (v:ℤ)^t : ℤ) : ℝ) = ((k * (u:ℤ)^t : ℤ) : ℝ) := by
      push_cast
      rw [zpow_neg, zpow_natCast, div_pow, inv_div] at key
      field_simp at key
      linear_combination key
    have e' : p.2 * (v:ℤ)^t = k * (u:ℤ)^t := by exact_mod_cast e
    have dv : (v:ℤ)^t ∣ k := by
      have : (v:ℤ)^t ∣ k * (u:ℤ)^t := ⟨p.2, by rw [← e']; ring⟩
      exact (RP.int_coprime' t).dvd_of_dvd_mul_right this
    obtain ⟨q, rfl⟩ := dv
    have vt : (v:ℤ)^t ≠ 0 := pow_ne_zero _ (by exact_mod_cast RP.v_pos.ne')
    refine ⟨t, ⟨q, rfl⟩, ?_⟩
    have : p.2 = (u:ℤ)^t * q := by
      apply mul_right_cancel₀ vt
      rw [e']; ring
    ext
    · simp only [classPt]; linear_combination hm
    · simp [classPt, this, Int.mul_ediv_cancel_left _ vt]

/-- **Frequency classes.** For `u ∤ k` the frequency sum at `k bʲ` is, up to a nonzero
factor, the Fourier sum of the jump equation. -/
theorem freqSum_class (hb : 1 < b) {lam : ℝ} (hl : 0 < lam) {n : ℕ} (a c : Fin n → ℝ) (θ : ℤ → ℝ)
    {k : ℤ} (hk : ¬ (u:ℤ) ∣ k) (j : ℤ) :
    freqSum a c b lam θ (k * b^j) = (-((lam^j : ℝ) : ℂ)) / (4 * π^2 * (k:ℂ)^2) *
      ∑' ℓ : ℕ, (if (v:ℤ)^ℓ ∣ k then ((((lam^h * ((u:ℝ)/v)^2)⁻¹)^ℓ : ℝ) : ℂ) *
        fhat (jumpMeas a c θ (j - h * ℓ)) ((u:ℤ)^ℓ * (k / (v:ℤ)^ℓ)) else 0) := by
  have b0 : 0 < b := zero_lt_one.trans hb
  have v0 : (0:ℝ) < v := by exact_mod_cast RP.v_pos
  have u0 : (0:ℝ) < u := by exact_mod_cast RP.u_pos
  have k0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
  have kb : (k:ℝ) * b^j ≠ 0 := mul_ne_zero (by exact_mod_cast k0) (zpow_ne_zero _ b0.ne')
  unfold freqSum
  rw [← (classPt_injective RP.h_pos u v j k).tsum_eq]
  · rw [← tsum_mul_left]; apply tsum_congr; intro ℓ
    by_cases hd : (v:ℤ)^ℓ ∣ k
    · obtain ⟨q, hq⟩ := hd
      have vt : (v:ℤ)^ℓ ≠ 0 := pow_ne_zero _ (by exact_mod_cast RP.v_pos.ne')
      have q0 : q ≠ 0 := by rintro rfl; simp at hq; exact k0 hq
      have hkq : k / (v:ℤ)^ℓ = q := by rw [hq, Int.mul_ediv_cancel_left _ vt]
      have freq : incFreq b (classPt h u v j k ℓ) = k * b^j := by
        simp only [incFreq, classPt, hkq]
        rw [zpow_sub₀ b0.ne', zpow_mul]
        simp only [zpow_natCast]
        rw [RP.pow_eq, hq]
        push_cast
        field_simp
        ring
      rw [if_pos freq, if_pos ⟨q, hq⟩, hkq, fhat_jumpMeas]
      simp only [freqWeight, classPt, hkq, coefA]
      have R : lam ^ (j - h * ℓ) = lam ^ j / (k:ℝ)^2 * ((lam^h * ((u:ℝ)/v)^2)⁻¹)^ℓ *
          (((u:ℤ)^ℓ * q : ℤ) : ℝ)^2 := by
        rw [zpow_sub₀ hl.ne', zpow_mul]
        simp only [zpow_natCast]
        rw [hq]
        push_cast
        field_simp
        ring
      rw [R]
      push_cast
      have q0' : (q:ℂ) ≠ 0 := by exact_mod_cast q0
      have u0' : (u:ℂ) ≠ 0 := by exact_mod_cast u0.ne'
      have v0' : (v:ℂ) ≠ 0 := by exact_mod_cast v0.ne'
      have l0' : (lam:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      have pi0 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hq]; push_cast
      field_simp
      have d1 : ((v:ℂ)^ℓ * q)^2 * ((lam:ℂ)^h * (u:ℂ)^2)^ℓ * (4 * (π:ℂ)^2 * ((u:ℂ)^ℓ * q)^2) ≠ 0 := by
        simp [q0', u0', v0', l0', pi0]
      have d2 : 4 * (π:ℂ)^2 * ((v:ℂ)^ℓ * q)^2 * ((lam:ℂ)^h * (u:ℂ)^2)^ℓ ≠ 0 := by
        simp [q0', u0', v0', l0', pi0]
      rw [div_eq_div_iff d1 d2]
      ring
    · have freq : incFreq b (classPt h u v j k ℓ) ≠ k * b^j := by
        intro e
        by_cases z : (classPt h u v j k ℓ).2 = 0
        · simp only [incFreq, z, Int.cast_zero, zero_mul] at e
          exact kb e.symm
        · obtain ⟨ℓ', hd', he⟩ := classify RP hb hk z e
          rw [(classPt_injective RP.h_pos u v j k) he] at hd
          exact hd hd'
      rw [if_neg hd, mul_zero, if_neg freq]
  · intro p hp
    rw [Function.mem_support] at hp
    by_cases hf : incFreq b p = k * b^j
    · rw [if_pos hf] at hp
      have hp2 : p.2 ≠ 0 := by
        rintro hz; apply hp; simp [freqWeight, hz, coefA_zero]
      obtain ⟨ℓ, -, rfl⟩ := classify RP hb hk hp2 hf
      exact ⟨ℓ, rfl⟩
    · rw [if_neg hf] at hp; exact absurd rfl hp

/-- Every nonzero frequency has a representative `k' b^{j'}` with `u ∤ k'`. -/
theorem normalize_freq {k : ℤ} (hk0 : k ≠ 0) (j : ℤ) :
    ∃ j' k' : ℤ, ¬ (u:ℤ) ∣ k' ∧ (k':ℝ) * b^j' = k * b^j := by
  classical
  have u2 : 2 ≤ u := by have := RP.v_pos; have := RP.v_lt; omega
  have ex : ∃ t : ℕ, ¬ (u:ℤ)^(t+1) ∣ k := by
    refine ⟨k.natAbs, fun hd => ?_⟩
    have h1 : ((u:ℤ)^(k.natAbs+1)).natAbs ∣ k.natAbs := Int.natAbs_dvd_natAbs.2 hd
    rw [Int.natAbs_pow, Int.natAbs_ofNat] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hk0) h1
    have h3 : k.natAbs + 1 < 2^(k.natAbs+1) := Nat.lt_two_pow_self
    have h4 : 2^(k.natAbs+1) ≤ u^(k.natAbs+1) := Nat.pow_le_pow_left u2 _
    omega
  set t := Nat.find ex with ht
  have nt : ¬ (u:ℤ)^(t+1) ∣ k := Nat.find_spec ex
  have dt : (u:ℤ)^t ∣ k := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · have := Nat.find_min ex (show t - 1 < t by omega)
      push_neg at this
      rwa [show t - 1 + 1 = t by omega] at this
  obtain ⟨q, hq⟩ := dt
  refine ⟨j + h * t, (v:ℤ)^t * q, ?_, ?_⟩
  · intro hu
    have : (u:ℤ) ∣ q := (RP.int_coprime t).dvd_of_dvd_mul_left hu
    apply nt; rw [hq, pow_succ]; exact mul_dvd_mul_left _ this
  · have b0 : b ≠ 0 := by
      intro e; have := RP.pow_eq; rw [e, zero_pow RP.h_pos.ne'] at this
      have v0 : (0:ℝ) < v := by exact_mod_cast RP.v_pos
      have u0 : (0:ℝ) < u := by exact_mod_cast RP.u_pos
      have := div_pos u0 v0; linarith
    rw [zpow_add₀ b0, zpow_mul]
    simp only [zpow_natCast]
    rw [RP.pow_eq, hq]
    have v0 : (v:ℝ) ≠ 0 := by exact_mod_cast RP.v_pos.ne'
    push_cast
    field_simp
    ring

end classes

/-- Fourier conditions of the jump equation with time step `h`. -/
def FourierCond (u v : ℕ) (h : ℤ) (τ : ℝ) (ν : ℤ → PhaseCircle → ℝ) : Prop :=
  ∀ j k : ℤ, ¬ (u:ℤ) ∣ k → ∑' ℓ : ℕ, (if (v:ℤ)^ℓ ∣ k then (((τ⁻¹)^ℓ : ℝ) : ℂ) *
    fhat (ν (j - h * ℓ)) ((u:ℤ)^ℓ * (k / (v:ℤ)^ℓ)) else 0) = 0

/-- **Cancellation and the Fourier conditions.** -/
theorem cancelling_iff_fourierCond {ψ : ℝ → ℝ} (hψ : Polygonal ψ) {n : ℕ} {a c : Fin n → ℝ} {m : ℝ}
    (repr : ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i))
    {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) {h u v : ℕ} (RP : RatPowData b h u v)
    (θ : ℤ → ℝ) :
    Cancelling ψ b lam θ ↔ FourierCond u v h (lam^h * ((u:ℝ)/v)^2) (jumpMeas a c θ) := by
  have b0 : 0 < b := zero_lt_one.trans hb
  have hl : 0 < lam := (inv_pos.2 b0).trans hs
  have K0 : ∀ (j k : ℤ), k ≠ 0 → (-((lam^j : ℝ) : ℂ)) / (4 * π^2 * (k:ℂ)^2) ≠ 0 := by
    intro j k hk
    have : (lam : ℂ)^j ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hl.ne')
    have k' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    have pi0 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, k', pi0]
  constructor
  · intro cancel j k hk
    have k0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
    have hD : (k:ℝ) * b^j ≠ 0 := mul_ne_zero (by exact_mod_cast k0) (zpow_ne_zero _ b0.ne')
    have H : freqSum a c b lam θ (k * b^j) = 0 := cancelling_frequency hψ repr hb hs h1 cancel hD
    rw [freqSum_class RP hb hl a c θ hk j] at H
    exact (mul_eq_zero.1 H).resolve_left (K0 j k k0)
  · classical
    intro FC
    apply cancelling_of_freqSum hψ repr hb hs h1
    intro D hD
    by_contra hne
    have : ∃ p : ℤ × ℤ, (if incFreq b p = D then freqWeight a c lam θ p else 0) ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hne; unfold freqSum; simp only [hall, tsum_zero]
    obtain ⟨p, hp⟩ := this
    have hf : incFreq b p = D := by by_contra e; rw [if_neg e] at hp; exact hp rfl
    rw [if_pos hf] at hp
    have hp2 : p.2 ≠ 0 := by rintro hz; apply hp; simp [freqWeight, hz, coefA_zero]
    obtain ⟨j', k', hk', he⟩ := normalize_freq RP hp2 p.1
    have : D = k' * b^j' := by rw [he, ← hf, incFreq]
    apply hne
    rw [this, freqSum_class RP hb hl a c θ hk' j', FC j' k' hk', mul_zero]

/-- The Fourier conditions with step `h` hold for every residue class with step one. -/
theorem fourierCond_class {u v : ℕ} {h : ℤ} {τ : ℝ} {ν : ℤ → PhaseCircle → ℝ}
    (FC : FourierCond u v h τ ν) (r : ℤ) : FourierCond u v 1 τ (fun i => ν (r + h * i)) := by
  intro j k hk
  have := FC (r + h * j) k hk
  convert this using 3 with ℓ
  congr 2; ring

theorem fourierCond_of_classes {u v : ℕ} {h : ℤ} {τ : ℝ} {ν : ℤ → PhaseCircle → ℝ}
    (FC : ∀ r, FourierCond u v 1 τ (fun i => ν (r + h * i))) : FourierCond u v h τ ν := by
  intro j k hk
  have := FC j 0 k hk
  convert this using 3 with ℓ
  congr 2; ring

end Takagi
