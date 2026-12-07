import Takagi.RemoteFuture

/-! # Past phases built from an integral relation

Let `P` be a primitive integral polynomial, irreducible over the rationals,
with root `b`. A phase vanishing at nonnegative times whose coordinates satisfy
every shifted relation `∑ pᵢ wₘ₊ᵢ = 0` on the circle lies in the physical
orbit closure. Going backwards in time, each relation fixes the newest past
coordinate up to `|p₀|` equally spaced values; any integer choice at each step
gives such a phase. -/

noncomputable section
namespace Takagi
open Polynomial Finset

/-- Every integer Laurent relation of `b` is a multiple of `P`; hence phases
satisfying the shifted relations of `P` are physical. -/
theorem relations_mem_orbitGroup {b : ℝ} (hb : b ≠ 0) {P : ℤ[X]} (prim : P.IsPrimitive)
    (irr : Irreducible (P.map (algebraMap ℤ ℚ))) (root : aeval b P = 0) {w : PhaseSpace}
    (rel : ∀ m : ℤ, ∑ i ∈ range (P.natDegree + 1), P.coeff i • w (m + i) = 0) :
    w ∈ orbitGroup b := by
  classical
  apply (mem_orbitGroup_iff w).mpr
  intro h hz
  -- a uniform lower bound for the support
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ∈ h.support, -(N:ℤ) ≤ j := by
    refine ⟨∑ j ∈ h.support, j.natAbs, fun j hj => ?_⟩
    have h1 : j.natAbs ≤ ∑ j ∈ h.support, j.natAbs :=
      Finset.single_le_sum (f := fun j : ℤ => j.natAbs) (fun _ _ => Nat.zero_le _) hj
    have h2 : ((j.natAbs : ℕ) : ℤ) ≤ ((∑ j ∈ h.support, j.natAbs : ℕ) : ℤ) := by exact_mod_cast h1
    rw [Int.natCast_natAbs] at h2
    linarith [neg_abs_le j]
  let Q : ℤ[X] := ∑ j ∈ h.support, C (h j) * X ^ (j + N).toNat
  have hQ : aeval b Q = 0 := by
    have e (j : ℤ) (hj : j ∈ h.support) : b ^ (j + N).toNat = b ^ N * b ^ j := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [hN j hj]), zpow_add₀ hb, mul_comm]; simp
    calc aeval b Q = ∑ j ∈ h.support, (h j : ℝ) * b ^ (j + N).toNat := by
          simp [Q, map_intCast]
      _ = ∑ j ∈ h.support, b ^ N * ((h j : ℝ) * b ^ j) :=
          Finset.sum_congr rfl (fun j hj => by rw [e j hj]; ring)
      _ = b ^ N * phaseFrequency b h := by rw [← Finset.mul_sum]; rfl
      _ = 0 := by rw [hz, mul_zero]
  -- divisibility by P
  have dvd : P ∣ Q := by
    by_cases Q0 : Q = 0
    · exact Q0 ▸ dvd_zero P
    let i := algebraMap ℤ ℚ
    have pr : aeval b (P.map i) = 0 := (aeval_map_algebraMap ℚ b P).trans root
    have ha : IsAlgebraic ℚ b := ⟨P.map i, irr.ne_zero, pr⟩
    have d : P.map i ∣ minpoly ℚ b :=
      (minpoly.irreducible ha.isIntegral).dvd_symm irr (minpoly.dvd ℚ b pr)
    have cQ := Q.eq_C_content_mul_primPart
    have c0 : Q.content ≠ 0 := by rwa [Ne, content_eq_zero_iff]
    have hpp : aeval b Q.primPart = 0 := by
      have H := hQ
      rw [cQ, map_mul, aeval_C] at H
      exact (mul_eq_zero.1 H).resolve_left (by simpa [i] using c0)
    have hpq : aeval b (Q.primPart.map i) = 0 := (aeval_map_algebraMap ℚ b _).trans hpp
    have D := prim.dvd_of_fraction_map_dvd_fraction_map (isPrimitive_primPart Q)
      (d.trans (minpoly.dvd ℚ b hpq))
    rw [cQ]; exact D.mul_left _
  obtain ⟨g, hg⟩ := dvd
  -- the evaluation of integer polynomials against the shifted phase
  let E : ℤ[X] →ₗ[ℤ] PhaseCircle := Polynomial.lsum (fun n => LinearMap.toSpanSingleton ℤ PhaseCircle (w (n - N)))
  have Eapp (R : ℤ[X]) : E R = ∑ n ∈ R.support, R.coeff n • w (n - N) := by
    simp [E, Polynomial.lsum_apply, Polynomial.sum_def]
  have EX (a : ℤ) (k : ℕ) : E (C a * X ^ k) = a • w (k - N) := by
    rw [Eapp]
    by_cases a0 : a = 0
    · simp [a0]
    rw [show C a * X ^ k = monomial k a by rw [C_mul_X_pow_eq_monomial], support_monomial k a0]
    simp
  have EP (a : ℤ) (k : ℕ) : E (C a * X ^ k * P) = 0 := by
    have r := rel ((k:ℤ) - N)
    rw [Eapp]
    rw [mul_assoc, show X ^ k * P = P * X ^ k from mul_comm _ _]
    simp only [coeff_C_mul, coeff_mul_X_pow']
    -- reindex the sum over the support
    have sub : (C a * (P * X ^ k)).support ⊆ (range (P.natDegree + 1)).map (addRightEmbedding k) := by
      intro n hn
      rw [mem_support_iff, coeff_C_mul, coeff_mul_X_pow'] at hn
      split_ifs at hn with hk
      · simp only [Finset.mem_map, mem_range, addRightEmbedding_apply]
        have cz : P.coeff (n - k) ≠ 0 := right_ne_zero_of_mul hn
        exact ⟨n - k, Nat.lt_succ_of_le (le_natDegree_of_ne_zero cz), by omega⟩
      · simp at hn
    rw [Finset.sum_subset sub (fun n _ hn => by
      have z := not_mem_support_iff.1 hn
      rw [coeff_C_mul, coeff_mul_X_pow'] at z
      rw [z, zero_smul])]
    rw [Finset.sum_map]
    simp only [addRightEmbedding_apply, coeff_C_mul, coeff_mul_X_pow', le_add_iff_nonneg_left,
      zero_le, if_true, Nat.add_sub_cancel]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum]
    have e : ∀ i ∈ range (P.natDegree + 1), P.coeff i • w (((i + k : ℕ) : ℤ) - N) =
        P.coeff i • w ((k:ℤ) - N + i) := fun i _ => by congr 2; push_cast; ring
    rw [Finset.sum_congr rfl e, r, smul_zero]
  have Ezero' : ∀ g' : ℤ[X], E (P * g') = 0 := by
    intro g'
    rw [mul_comm]
    induction g' using Polynomial.induction_on with
    | C a => simpa using EP a 0
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | monomial k a _ => exact EP a (k+1)
  have EQ : E Q = Finsupp.linearCombination ℤ w h := by
    simp only [Q, map_sum, EX, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_congr rfl; intro j hj
    rw [Int.toNat_of_nonneg (by linarith [hN j hj])]; congr 2; ring
  change (AddCircle.toCircle (Finsupp.linearCombination ℤ w h) : ℂ) = 1
  rw [← EQ, hg, Ezero' g, AddCircle.toCircle_zero]; rfl

/-- Lifts of past coordinates obtained by solving the relation of `P` backwards,
with an integer choice `c k y` at step `k` given the known part `y`. -/
def relationLift (P : ℤ[X]) (c : ℕ → ℝ → ℤ) : ℕ → ℝ
  | 0 => 0
  | k+1 =>
    let y := -∑ i ∈ range P.natDegree, if i < k then (P.coeff (i+1) : ℝ) * relationLift P c (k - i) else 0
    (y + c k y) / P.coeff 0
decreasing_by all_goals omega

/-- The known part at step `k`. -/
def relationKnown (P : ℤ[X]) (c : ℕ → ℝ → ℤ) (k : ℕ) : ℝ :=
  -∑ i ∈ range P.natDegree, if i < k then (P.coeff (i+1) : ℝ) * relationLift P c (k - i) else 0

theorem relationLift_succ (P : ℤ[X]) (c : ℕ → ℝ → ℤ) (k : ℕ) :
    relationLift P c (k+1) = (relationKnown P c k + c k (relationKnown P c k)) / P.coeff 0 := by
  rw [relationLift]; rfl

/-- The past phase with the given lifts, vanishing at nonnegative times. -/
def relationPhase (P : ℤ[X]) (c : ℕ → ℝ → ℤ) : PhaseSpace
  | Int.ofNat _ => 0
  | Int.negSucc n => (relationLift P c (n+1) : PhaseCircle)

theorem relationPhase_relation (P : ℤ[X]) (p0 : P.coeff 0 ≠ 0) (c : ℕ → ℝ → ℤ) (m : ℤ) :
    ∑ i ∈ range (P.natDegree + 1), P.coeff i • relationPhase P c (m + i) = 0 := by
  rcases m with m | k
  · apply Finset.sum_eq_zero; intro i _
    rw [show (Int.ofNat m : ℤ) + i = Int.ofNat (m + i) by push_cast; rfl]
    simp [relationPhase]
  · -- the value at index `-(k+1)+i`
    have val (i : ℕ) : relationPhase P c (Int.negSucc k + i) =
        if i ≤ k then ((relationLift P c (k + 1 - i) : ℝ) : PhaseCircle) else 0 := by
      split_ifs with hi
      · rw [show Int.negSucc k + (i:ℤ) = Int.negSucc (k - i) by
          rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast [Nat.cast_sub hi]; ring]
        simp only [relationPhase]; congr 3; omega
      · rw [show Int.negSucc k + (i:ℤ) = Int.ofNat (i - (k+1)) by
          rw [Int.negSucc_eq, Int.ofNat_eq_coe]; omega]
        rfl
    simp_rw [val]
    have cast : ∑ i ∈ range (P.natDegree + 1), P.coeff i •
        (if i ≤ k then ((relationLift P c (k + 1 - i) : ℝ) : PhaseCircle) else 0) =
        (((∑ i ∈ range (P.natDegree + 1), if i ≤ k then (P.coeff i : ℝ) * relationLift P c (k + 1 - i) else 0) : ℝ) :
          PhaseCircle) := by
      let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
      change _ = q _
      rw [map_sum]; apply Finset.sum_congr rfl; intro i _
      split_ifs
      · change _ = q _
        rw [show (P.coeff i : ℝ) * relationLift P c (k + 1 - i) = P.coeff i • relationLift P c (k + 1 - i) by
          rw [zsmul_eq_mul], map_zsmul]; rfl
      · simp
    rw [cast, Finset.sum_range_succ', if_pos (Nat.zero_le k), Nat.sub_zero, relationLift_succ]
    have known : ∑ i ∈ range P.natDegree, (if i + 1 ≤ k then (P.coeff (i+1) : ℝ) * relationLift P c (k + 1 - (i+1)) else 0)
        = -relationKnown P c k := by
      rw [relationKnown, neg_neg]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i < k
      · rw [if_pos (by omega), if_pos hi]; congr 2; omega
      · rw [if_neg (by omega), if_neg hi]
    rw [known]
    have p0' : (P.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast p0
    rw [mul_div_cancel₀ _ p0', show -relationKnown P c k + (relationKnown P c k + c k (relationKnown P c k)) =
      (c k (relationKnown P c k) : ℝ) by ring]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨c k (relationKnown P c k), by simp⟩

end Takagi
