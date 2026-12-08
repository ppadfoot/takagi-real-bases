import Takagi.JumpCancel
import Takagi.JumpSupport

/-! # Which parameter pairs can be exceptional? (Theorem 7.4, part (B4) of Theorem B)

A pair `(b, λ)` is exceptional for a profile `ψ` if it admits a cancelling two-sided
phase. For a fixed polygonal profile there is a finite list of rational pairs
`(u/v, L)` such that the exceptional pairs are exactly `(b, λ)` with
`bⁿ = u/v` and `λⁿ = L` for a listed pair and some `n ≥ 1`. For each listed
pair `2 ≤ u ≤ min(M₊, M₋)`, and `v/(u L)` is a root of a nonzero polynomial from
an explicit finite family determined by the slope jumps. -/

noncomputable section
namespace Takagi
open Set Filter Finset Complex
open scoped Topology

attribute [local instance] Classical.propDecidable

/-- `(b, λ)` admits a cancelling two-sided phase. -/
def Exceptional (ψ : ℝ → ℝ) (b lam : ℝ) : Prop := ∃ θ : ℤ → ℝ, Cancelling ψ b lam θ

/-! ### Copying a cancelling phase onto residue classes -/

/-- **Residue copy.** A cancelling phase for `(R, L)` copied onto the residue classes modulo
`n` cancels for `(b, λ)` whenever `bⁿ = R`, `λⁿ = L`. -/
theorem cancelling_copy {ψ : ℝ → ℝ} (hψ : Polygonal ψ) {b lam R L : ℝ} {n : ℕ} (hn : 0 < n)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (hR : b ^ n = R) (hL : lam ^ n = L)
    {W : ℤ → ℝ} (cancel : Cancelling ψ R L W) : Cancelling ψ b lam (fun j => W (j / n)) := by
  intro x
  obtain ⟨K, lip⟩ := hψ.lipschitz
  obtain ⟨B, bdd⟩ := hψ.bounded
  have b0 : 0 < b := zero_lt_one.trans hb
  have l0 : 0 < lam := (inv_pos.2 b0).trans hs
  haveI : NeZero n := ⟨hn.ne'⟩
  set θ : ℤ → ℝ := fun j => W (j / n)
  have summ := summable_increment lip bdd hb hs h1 θ x
  let e : ℤ ≃ Fin n × ℤ := (Int.divModEquiv n).trans (Equiv.prodComm _ _)
  have he : ∀ p : Fin n × ℤ, e.symm p = p.2 * n + ((p.1 : ℕ) : ℤ) := by
    intro p; simp [e, Int.divModEquiv_symm_apply]
  have summ' : Summable ((fun j => incrementTerm ψ b lam θ j x) ∘ e.symm) :=
    (e.symm.summable_iff (f := fun j => incrementTerm ψ b lam θ j x)).2 summ
  unfold height
  have h1 : ∑' j, incrementTerm ψ b lam θ j x = ∑' p, ((fun j => incrementTerm ψ b lam θ j x) ∘ e.symm) p :=
    (e.symm.tsum_eq (fun j => incrementTerm ψ b lam θ j x)).symm
  rw [h1, summ'.tsum_prod' (fun r => summ'.prod_factor r), tsum_fintype]
  apply Finset.sum_eq_zero
  intro r _
  have term : ∀ q : ℤ, ((fun j => incrementTerm ψ b lam θ j x) ∘ e.symm) (r, q) =
      lam ^ (r:ℕ) * incrementTerm ψ R L W q (b ^ (r:ℕ) * x) := by
    intro q
    simp only [Function.comp, he]
    simp only [incrementTerm, θ]
    have hq : (q * n + ((r:ℕ):ℤ)) / (n:ℤ) = q := by
      rw [add_comm, Int.add_mul_ediv_right _ _ (by exact_mod_cast hn.ne'),
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast r.isLt), zero_add]
    rw [hq, zpow_add₀ l0.ne', zpow_add₀ b0.ne', zpow_mul, zpow_mul]
    simp only [zpow_natCast]
    have e1 : (lam ^ q) ^ n = L ^ q := by
      rw [← zpow_natCast (lam ^ q) n, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hL]
    have e2 : (b ^ q) ^ n = R ^ q := by
      rw [← zpow_natCast (b ^ q) n, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hR]
    rw [e1, e2]; ring
  rw [tsum_congr term, tsum_mul_left]
  have := cancel (b ^ (r:ℕ) * x)
  unfold height at this
  rw [this, mul_zero]

/-! ### Reduction to rational pairs -/

theorem reduce_to_rational {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y)
    {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (ex : Exceptional ψ b lam) :
    ∃ h u v : ℕ, 0 < h ∧ 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ b ^ h = (u:ℝ) / v ∧
      Exceptional ψ ((u:ℝ) / v) (lam ^ h) := by
  obtain ⟨θ, cancel⟩ := ex
  obtain ⟨n, a, c, m, -, repr⟩ := hψ.bern_repr
  obtain ⟨h, u, v, RP⟩ := exists_ratPowData hb (cancelling_rational_power hψ nonconst hb hs h1 cancel)
  have FC := (cancelling_iff_fourierCond hψ repr hb hs h1 RP θ).1 cancel
  have FC0 := fourierCond_class FC 0
  have b0 : 0 < b := zero_lt_one.trans hb
  have R1 : (1:ℝ) < (u:ℝ) / v := by
    rw [← RP.pow_eq]; exact one_lt_pow₀ hb RP.h_pos.ne'
  have hsR : ((u:ℝ) / v)⁻¹ < lam ^ h := by
    rw [← RP.pow_eq, ← inv_pow]
    exact pow_lt_pow_left₀ hs (inv_pos.2 b0).le RP.h_pos.ne'
  have h1R : lam ^ h < 1 := pow_lt_one₀ ((inv_pos.2 b0).trans hs).le h1 RP.h_pos.ne'
  refine ⟨h, u, v, RP.h_pos, RP.v_pos, RP.v_lt, RP.cop, RP.pow_eq, fun i => θ (h * i), ?_⟩
  apply (cancelling_iff_fourierCond hψ repr R1 hsR h1R (ratPowData_rat RP.v_pos RP.v_lt RP.cop) _).2
  rw [pow_one]
  convert FC0 using 2
  funext i
  simp [jumpMeas]

/-! ### The rational case -/

/-- Possible values of the knot measure. -/
def knotValues {n : ℕ} (c : Fin n → ℝ) : Finset ℝ :=
  (univ : Finset (Finset (Fin n))).image (fun S => ∑ i ∈ S, c i)

/-- Knots with negative jumps. -/
def negKnots {n : ℕ} (a c : Fin n → ℝ) : Finset PhaseCircle :=
  (knotSet a).filter (fun z => knotMeasure a c z < 0)

/-- Knots with positive jumps. -/
def posKnots {n : ℕ} (a c : Fin n → ℝ) : Finset PhaseCircle :=
  (knotSet a).filter (fun z => 0 < knotMeasure a c z)

/-- The length of the polynomial representation of the atom weights. -/
def jumpLength (M v : ℕ) : ℕ := (∑ t ∈ range (M + 1), M * v ^ t) + 1

theorem knotMeasure_mem_values {n : ℕ} (a c : Fin n → ℝ) (y : PhaseCircle) :
    knotMeasure a c y ∈ knotValues c := by
  refine mem_image.2 ⟨univ.filter (fun i => ((a i : ℝ) : PhaseCircle) = y), mem_univ _, ?_⟩
  rw [sum_filter]; rfl

theorem zero_mem_knotValues {n : ℕ} (c : Fin n → ℝ) : (0:ℝ) ∈ knotValues c :=
  mem_image.2 ⟨∅, mem_univ _, by simp⟩

theorem knotMeasure_ne_zero {ψ : ℝ → ℝ} (nonconst : ∃ x y, ψ x ≠ ψ y) {n : ℕ} {a c : Fin n → ℝ} {m : ℝ}
    (repr : ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i)) : ∃ y, knotMeasure a c y ≠ 0 := by
  by_contra H; push_neg at H
  have z : knotMeasure a c = 0 := funext H
  have A0 : ∀ k, coefA a c k = 0 := by
    intro k
    rw [coefA, ← fhat_knotMeasure, z]; simp [fhat]
  have cst : ∀ x, ψ x = m := by
    intro x
    have := (profile_hasSum repr x).unique (by simpa [A0] using (hasSum_zero : HasSum (fun _ : ℤ => (0:ℂ)) 0))
    have : ψ x - m = 0 := by exact_mod_cast this
    linarith
  obtain ⟨x, y, hxy⟩ := nonconst
  exact hxy (by rw [cst x, cst y])

/-- **Effective form of the rational case.** -/
theorem exceptional_rational {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y)
    {n : ℕ} {a c : Fin n → ℝ} {m : ℝ} (csum : ∑ i, c i = 0)
    (repr : ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i))
    {u v : ℕ} (hv : 0 < v) (hvu : v < u) (cop : Nat.Coprime u v) {L : ℝ}
    (hL : ((u:ℝ) / v)⁻¹ < L) (hL1 : L < 1) (ex : Exceptional ψ ((u:ℝ) / v) L) :
    u ≤ (negKnots a c).card ∧ u ≤ (posKnots a c).card ∧
      ∃ Q ∈ jumpPolys (knotValues c) (jumpLength (knotSet a).card v), Q ≠ 0 ∧
        Q.eval ((v:ℝ) / (u * L)) = 0 := by
  obtain ⟨θ, cancel⟩ := ex
  have hu : 0 < u := hv.trans hvu
  have v0 : (0:ℝ) < v := by exact_mod_cast hv
  have u0 : (0:ℝ) < u := by exact_mod_cast hu
  have R1 : (1:ℝ) < (u:ℝ) / v := by rw [one_lt_div v0]; exact_mod_cast hvu
  have L0 : 0 < L := (inv_pos.2 (zero_lt_one.trans R1)).trans hL
  have RP := ratPowData_rat hv hvu cop
  have FC := (cancelling_iff_fourierCond hψ repr R1 hL hL1 RP θ).1 cancel
  set τ : ℝ := L ^ 1 * ((u:ℝ) / v) ^ 2 with hτdef
  set ν := jumpMeas a c θ
  have LR : 1 < L * ((u:ℝ) / v) := by
    have := mul_lt_mul_of_pos_right hL (zero_lt_one.trans R1)
    rwa [inv_mul_cancel₀ (zero_lt_one.trans R1).ne'] at this
  have hτ : 1 < τ := by
    rw [hτdef, pow_one, sq, ← mul_assoc]
    nlinarith
  have hsτ : τ * v / u = L * ((u:ℝ) / v) := by
    rw [hτdef]; field_simp; ring
  have hs : 1 < τ * v / u := by rw [hsτ]; exact LR
  have hν : ∀ j, IsAtomic (ν j) := isAtomic_jumpMeas a c θ
  have hB : ∀ j, tv (ν j) ≤ tv (knotMeasure a c) := fun j => (tv_jumpMeas a c θ j).le
  have FC1 : ∀ j k, ¬ (u:ℤ) ∣ k → ∑' ℓ : ℕ, (if (v:ℤ)^ℓ ∣ k then (((τ⁻¹)^ℓ : ℝ) : ℂ) *
      fhat (ν (j - ℓ)) ((u:ℤ)^ℓ * (k / (v:ℤ)^ℓ)) else 0) = 0 := by
    intro j k hk
    have := FC j k hk
    simpa only [Nat.cast_one, one_mul] using this
  set η := pastSeries u v τ ν
  have jumpM := jump_of_fourier hu hv hτ hν hB cop FC1
  have jump : JumpEq u v τ ν η := jumpEq_of_measures jumpM
  have hη : ∀ j, IsAtomic (η j) := isAtomic_pastSeries hu hv hτ hν hB
  have bound : ∀ i y, |η i y| ≤ tv (knotMeasure a c) / (τ - 1) := fun i y =>
    (abs_le_tv (hη i) y).trans (tv_pastSeries_le hu hv hτ hν hB i)
  -- supports of the data
  set A : ℤ → Finset PhaseCircle := fun i => (knotSet a).image (fun z => z - ((θ i : ℝ) : PhaseCircle))
  have hA : ∀ i x, x ∉ A i → ν i x = 0 := by
    intro i x hx
    apply knotMeasure_eq_zero
    intro hk; apply hx
    exact mem_image.2 ⟨_, hk, by simp⟩
  have hM : ∀ i, (A i).card ≤ (knotSet a).card := fun i => card_image_le
  set M := (knotSet a).card
  have u2 : 2 ≤ u := by omega
  have hd : M < u ^ (M + 1) * (u - 1) := by
    have h1 : M < 2 ^ (M + 1) := by have := Nat.lt_two_pow_self (n := M + 1); omega
    have h2 : 2 ^ (M + 1) ≤ u ^ (M + 1) := Nat.pow_le_pow_left u2 _
    have h3 : 1 ≤ u - 1 := by omega
    calc M < u ^ (M + 1) := h1.trans_le h2
      _ = u ^ (M + 1) * 1 := (mul_one _).symm
      _ ≤ u ^ (M + 1) * (u - 1) := Nat.mul_le_mul_left _ h3
  have hm : ∑ t ∈ range (M + 1), M * v ^ t < u ^ jumpLength M v := by
    unfold jumpLength
    have := Nat.lt_two_pow_self (n := (∑ t ∈ range (M + 1), M * v ^ t) + 1)
    have h2 := Nat.pow_le_pow_left u2 ((∑ t ∈ range (M + 1), M * v ^ t) + 1)
    omega
  have hVals : ∀ i x, ν i x ∈ knotValues c := fun i x => knotMeasure_mem_values a c _
  obtain ⟨y1, hy1⟩ := knotMeasure_ne_zero nonconst repr
  have hνne : ∃ j x, ν j x ≠ 0 := ⟨0, y1 - ((θ 0 : ℝ) : PhaseCircle), by simpa [ν, jumpMeas, transl] using hy1⟩
  -- mass zero
  have h0 : ∀ i, fhat (ν i) 0 = 0 := by
    intro i
    rw [fhat_jumpMeas]; simp [jumpHat, cexp2_zero, ← Complex.ofReal_sum, csum]
  have mass : ∀ i, ∑' y, η i y = 0 := by
    intro i
    have := fhat_pastSeries_zero hu hv hτ hν hB cop h0 i
    rw [fhat_zero_eq] at this
    exact_mod_cast this
  -- the sign argument
  have coset : ∀ (ν' η' : ℤ → PhaseCircle → ℝ), JumpEq u v τ ν' η' → (∀ i y, |η' i y| ≤ tv (knotMeasure a c) / (τ - 1)) →
      (∀ i, IsAtomic (η' i)) → (∀ i, ∑' y, η' i y = 0) → (∃ j x, ν' j x ≠ 0) →
      ∃ i y, ∀ x, u • x = y → ν' (i - 1) x < 0 :=
    fun ν' η' J b' a' m' n' => exists_negative_coset hu hv J hs b' a' m' n'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, y, hneg⟩ := coset ν η jump bound hη mass hνne
    have sub : (preimSet u y).image (fun x => x + ((θ (i - 1) : ℝ) : PhaseCircle)) ⊆ negKnots a c := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have hneg' := hneg x ((mem_preimSet hu).1 hx)
      simp only [ν, jumpMeas, transl] at hneg'
      refine mem_filter.2 ⟨?_, hneg'⟩
      rcases em (x + ((θ (i - 1) : ℝ) : PhaseCircle) ∈ knotSet a) with hk | hk
      · exact hk
      · rw [knotMeasure_eq_zero a c hk] at hneg'; exact absurd hneg' (lt_irrefl _)
    have := card_le_card sub
    rwa [Finset.card_image_of_injective _ (add_left_injective _), card_preimSet hu] at this
  · obtain ⟨i, y, hneg⟩ := coset (fun j => -ν j) (fun j => -η j) (jumpEq_neg jump)
      (fun i y => by simpa using bound i y) (fun i => (hη i).neg)
      (fun i => by simp [tsum_neg, mass i])
      (by obtain ⟨j, x, hx⟩ := hνne; exact ⟨j, x, by simpa using hx⟩)
    have sub : (preimSet u y).image (fun x => x + ((θ (i - 1) : ℝ) : PhaseCircle)) ⊆ posKnots a c := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have hpos := hneg x ((mem_preimSet hu).1 hx)
      simp only [ν, jumpMeas, transl, Pi.neg_apply, neg_lt_zero] at hpos
      refine mem_filter.2 ⟨?_, hpos⟩
      rcases em (x + ((θ (i - 1) : ℝ) : PhaseCircle) ∈ knotSet a) with hk | hk
      · exact hk
      · rw [knotMeasure_eq_zero a c hk] at hpos; exact absurd hpos (lt_irrefl _)
    have := card_le_card sub
    rwa [Finset.card_image_of_injective _ (add_left_injective _), card_preimSet hu] at this
  · obtain ⟨Q, hQ, hQ0, hev⟩ := exists_root hu hv cop jump hs hvu hA hM bound hd hm
      (by unfold jumpLength; omega) (zero_mem_knotValues c) hVals hνne
    refine ⟨Q, hQ, hQ0, ?_⟩
    have : (τ * v / u)⁻¹ = (v:ℝ) / (u * L) := by
      rw [hsτ, mul_inv, inv_div, inv_mul_eq_div, div_div]
    rwa [this] at hev

/-- **Theorem 7.4 (finite list of rational pairs).** For a nonconstant polygonal profile there
is a finite list of triples `(u, v, L)` with `u/v > 1` in lowest terms and `(u/v)⁻¹ < L < 1`,
each exceptional, such that the exceptional pairs are exactly `(b, λ)` with `bⁿ = u/v` and
`λⁿ = L` for a listed triple and some `n ≥ 1`. -/
theorem exceptional_pairs_effective {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y)
    {n : ℕ} {a c : Fin n → ℝ} {m : ℝ} (csum : ∑ i, c i = 0)
    (repr : ∀ x, ψ x = m + ∑ i, c i * bernB (x - a i)) :
    ∃ S : Finset (ℕ × ℕ × ℝ),
      (∀ p ∈ S, 0 < p.2.1 ∧ p.2.1 < p.1 ∧ Nat.Coprime p.1 p.2.1 ∧ ((p.1:ℝ) / p.2.1)⁻¹ < p.2.2 ∧
        p.2.2 < 1 ∧ Exceptional ψ ((p.1:ℝ) / p.2.1) p.2.2 ∧
        p.1 ≤ (negKnots a c).card ∧ p.1 ≤ (posKnots a c).card ∧
        ∃ Q ∈ jumpPolys (knotValues c) (jumpLength (knotSet a).card p.2.1), Q ≠ 0 ∧
          Q.eval ((p.2.1:ℝ) / (p.1 * p.2.2)) = 0) ∧
      ∀ b lam : ℝ, 1 < b → b⁻¹ < lam → lam < 1 →
        (Exceptional ψ b lam ↔ ∃ p ∈ S, ∃ n : ℕ, 0 < n ∧ b ^ n = (p.1:ℝ) / p.2.1 ∧ lam ^ n = p.2.2) := by
  set M := (knotSet a).card
  let candL : ℕ → ℕ → Finset ℝ := fun u v =>
    ((jumpPolys (knotValues c) (jumpLength M v)).filter (· ≠ 0)).biUnion
      (fun Q => Q.roots.toFinset.image (fun r => (v:ℝ) / (u * r)))
  let sup : Finset (ℕ × ℕ × ℝ) := ((range (M+1)) ×ˢ (range (M+1))).biUnion
      (fun uv => (candL uv.1 uv.2).image (fun L => (uv.1, uv.2, L)))
  let good : ℕ × ℕ × ℝ → Prop := fun p => 0 < p.2.1 ∧ p.2.1 < p.1 ∧ Nat.Coprime p.1 p.2.1 ∧
      ((p.1:ℝ) / p.2.1)⁻¹ < p.2.2 ∧ p.2.2 < 1 ∧ Exceptional ψ ((p.1:ℝ) / p.2.1) p.2.2
  refine ⟨sup.filter good, fun p hp => ?_, ?_⟩
  · obtain ⟨hv, hvu, cop, hL, hL1, ex⟩ := (mem_filter.1 hp).2
    exact ⟨hv, hvu, cop, hL, hL1, ex, exceptional_rational hψ nonconst csum repr hv hvu cop hL hL1 ex⟩
  intro b lam hb hs h1
  constructor
  · intro ex
    obtain ⟨h, u, v, hh, hv, hvu, cop, hbh, exr⟩ := reduce_to_rational hψ nonconst hb hs h1 ex
    have b0 : 0 < b := zero_lt_one.trans hb
    have l0 : 0 < lam := (inv_pos.2 b0).trans hs
    have hL : ((u:ℝ) / v)⁻¹ < lam ^ h := by
      rw [← hbh, ← inv_pow]; exact pow_lt_pow_left₀ hs (inv_pos.2 b0).le hh.ne'
    have hL1 : lam ^ h < 1 := pow_lt_one₀ l0.le h1 hh.ne'
    obtain ⟨hneg, -, Q, hQ, hQ0, hev⟩ := exceptional_rational hψ nonconst csum repr hv hvu cop hL hL1 exr
    have hnegM : (negKnots a c).card ≤ M := card_filter_le _ _
    refine ⟨(u, v, lam ^ h), mem_filter.2 ⟨?_, hv, hvu, cop, hL, hL1, exr⟩, h, hh, hbh, rfl⟩
    apply mem_biUnion.2
    refine ⟨(u, v), mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, ?_⟩
    apply mem_image.2
    refine ⟨lam ^ h, ?_, rfl⟩
    apply mem_biUnion.2
    refine ⟨Q, mem_filter.2 ⟨hQ, hQ0⟩, ?_⟩
    apply mem_image.2
    refine ⟨(v:ℝ) / (u * lam ^ h), ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]; exact hev
    · have u0 : (u:ℝ) ≠ 0 := by exact_mod_cast (hv.trans hvu).ne'
      have v0 : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
      have lh : lam ^ h ≠ 0 := (pow_pos l0 h).ne'
      field_simp
      ring
  · rintro ⟨p, hp, k, hk, hbk, hlk⟩
    obtain ⟨-, -, -, -, -, ⟨W, cancel⟩⟩ := (mem_filter.1 hp).2
    exact ⟨_, cancelling_copy hψ hk hb hs h1 hbk hlk cancel⟩

theorem exceptional_pairs {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y) :
    ∃ S : Finset (ℕ × ℕ × ℝ),
      (∀ p ∈ S, 0 < p.2.1 ∧ p.2.1 < p.1 ∧ Nat.Coprime p.1 p.2.1 ∧ ((p.1:ℝ) / p.2.1)⁻¹ < p.2.2 ∧
        p.2.2 < 1 ∧ Exceptional ψ ((p.1:ℝ) / p.2.1) p.2.2) ∧
      ∀ b lam : ℝ, 1 < b → b⁻¹ < lam → lam < 1 →
        (Exceptional ψ b lam ↔ ∃ p ∈ S, ∃ n : ℕ, 0 < n ∧ b ^ n = (p.1:ℝ) / p.2.1 ∧ lam ^ n = p.2.2) := by
  obtain ⟨n, a, c, m, csum, repr⟩ := hψ.bern_repr
  obtain ⟨S, hS, hiff⟩ := exceptional_pairs_effective hψ nonconst csum repr
  refine ⟨S, fun p hp => ?_, hiff⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hS p hp
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end Takagi
