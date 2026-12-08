import Takagi.NonunitHeightOne
import Takagi.BadDepthTree

/-! # Algebra of digit phases

For a primitive integral relation `P` of the base with `p₀ = P(0) ≠ 0`, the past
phases solving the relation backwards with integer choices form a group: the
lifts are additive in the choices, a choice sequence starting after `m` zeros
produces the shift by `m` of the phase of the remaining choices, and every
integer choice sequence gives the same phase as a sequence of digits in
`[0, |p₀|)`. Consequently the uniform digit law is invariant under translation
by any digit phase, and the digit law restricted to a cylinder and shifted is
again the uniform digit law. Only Mathlib is used. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open Set Filter MeasureTheory Polynomial
open scoped ENNReal Topology

/-! ### Lifts of integer choice sequences -/

/-- Lifts of an integer choice sequence that does not depend on the known part. -/
def iLift (P : ℤ[X]) (c : ℕ → ℤ) : ℕ → ℝ := relationLift P (fun k _ => c k)

theorem iLift_zero (P : ℤ[X]) (c : ℕ → ℤ) : iLift P c 0 = 0 := by simp [iLift, relationLift]

theorem iLift_succ (P : ℤ[X]) (c : ℕ → ℤ) (k : ℕ) :
    iLift P c (k+1) = (-(∑ i ∈ Finset.range P.natDegree, if i < k then (P.coeff (i+1) : ℝ) * iLift P c (k - i)
      else 0) + c k) / P.coeff 0 := by
  rw [iLift, relationLift_succ]; rfl

theorem iLift_add (P : ℤ[X]) (c c' : ℕ → ℤ) (m : ℕ) :
    iLift P (c + c') m = iLift P c m + iLift P c' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | k
    · simp [iLift_zero]
    · rw [iLift_succ, iLift_succ, iLift_succ]
      have e : (∑ i ∈ Finset.range P.natDegree, if i < k then (P.coeff (i+1) : ℝ) * iLift P (c + c') (k - i) else 0) =
          (∑ i ∈ Finset.range P.natDegree, if i < k then (P.coeff (i+1) : ℝ) * iLift P c (k - i) else 0) +
          (∑ i ∈ Finset.range P.natDegree, if i < k then (P.coeff (i+1) : ℝ) * iLift P c' (k - i) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        split_ifs with hi
        · rw [ih (k - i) (by omega)]; ring
        · simp
      rw [e, Pi.add_apply]; push_cast; ring

/-- Choices vanishing before `m` give lifts vanishing up to `m`. -/
theorem iLift_eq_zero_of_prefix (P : ℤ[X]) {c : ℕ → ℤ} {m : ℕ} (hc : ∀ k < m, c k = 0) :
    ∀ j ≤ m, iLift P c j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases j with _ | k
    · exact iLift_zero P c
    · rw [iLift_succ, hc k (by omega)]
      have : (∑ i ∈ Finset.range P.natDegree, if i < k then (P.coeff (i+1) : ℝ) * iLift P c (k - i) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          split_ifs with hi
          · rw [ih (k - i) (by omega) (by omega), mul_zero]
          · rfl
      rw [this]; simp

theorem iLift_neg (P : ℤ[X]) (c : ℕ → ℤ) (m : ℕ) : iLift P (-c) m = -iLift P c m := by
  have := iLift_add P c (-c) m
  rw [add_neg_cancel, iLift_eq_zero_of_prefix P (c := 0) (m := m) (fun k _ => rfl) m le_rfl] at this
  linarith

/-- Choices vanishing before `m` give the shifted lifts of the remaining choices. -/
theorem iLift_shift (P : ℤ[X]) {c : ℕ → ℤ} {m : ℕ} (hc : ∀ k < m, c k = 0) :
    ∀ j, iLift P c (m + j) = iLift P (fun k => c (m + k)) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · rw [add_zero, iLift_eq_zero_of_prefix P hc m le_rfl, iLift_zero]
    · rw [show m + (j+1) = (m + j) + 1 by ring, iLift_succ, iLift_succ]
      congr 2
      congr 1
      apply Finset.sum_congr rfl; intro i _
      by_cases hij : i < j
      · rw [if_pos (by omega), if_pos hij, show m + j - i = m + (j - i) by omega, ih (j - i) (by omega)]
      · rw [if_neg hij]
        split_ifs with him
        · rw [iLift_eq_zero_of_prefix P hc (m + j - i) (by omega), mul_zero]
        · rfl

/-! ### Phases of integer choice sequences -/

/-- The past phase of an integer choice sequence. -/
def iPhase (P : ℤ[X]) (c : ℕ → ℤ) : PhaseSpace := relationPhase P (fun k _ => c k)

theorem iPhase_negSucc (P : ℤ[X]) (c : ℕ → ℤ) (n : ℕ) :
    iPhase P c (Int.negSucc n) = (iLift P c (n+1) : PhaseCircle) := rfl

theorem iPhase_ofNat (P : ℤ[X]) (c : ℕ → ℤ) (n : ℕ) : iPhase P c (Int.ofNat n) = 0 := rfl

theorem digitPhase_eq_iPhase (P : ℤ[X]) {K : ℕ} (u : ℕ → Fin K) :
    digitPhase P u = iPhase P (fun k => ((u k : ℕ) : ℤ)) := rfl

theorem iPhase_add (P : ℤ[X]) (c c' : ℕ → ℤ) : iPhase P (c + c') = iPhase P c + iPhase P c' := by
  funext j
  rcases j with n | n
  · exact (add_zero (0:PhaseCircle)).symm
  · simp only [Pi.add_apply, iPhase_negSucc, iLift_add, AddCircle.coe_add]

theorem iPhase_neg (P : ℤ[X]) (c : ℕ → ℤ) : iPhase P (-c) = -iPhase P c := by
  funext j
  rcases j with n | n
  · exact neg_zero.symm
  · simp only [Pi.neg_apply, iPhase_negSucc, iLift_neg, AddCircle.coe_neg]

theorem iPhase_relation (P : ℤ[X]) (p0 : P.coeff 0 ≠ 0) (c : ℕ → ℤ) (m : ℤ) :
    ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • iPhase P c (m + i) = 0 :=
  relationPhase_relation P p0 _ m

theorem circle_eq_iff_int {x y : ℝ} : (x : PhaseCircle) = (y : PhaseCircle) ↔ ∃ n : ℤ, x - y = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn]; simp⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn]; simp⟩

/-! ### Reduction of integer choices to digits -/

/-- Every integer choice sequence gives the phase of a digit sequence. -/
theorem exists_digits (P : ℤ[X]) (p0 : P.coeff 0 ≠ 0) (c : ℕ → ℤ) :
    ∃ u : ℕ → Fin (P.coeff 0).natAbs, digitPhase P u = iPhase P c := by
  set K : ℤ := ((P.coeff 0).natAbs : ℤ)
  have Kpos : 0 < K := by simp only [K]; omega
  set cc : ℕ → ℝ → ℤ := fun k _ => c k
  let γ : ℕ → ℝ → ℤ := fun k y => (c k + round (relationKnown P cc k - y)) % K
  -- the lifts of `γ` differ from those of `c` by integers
  have close : ∀ m, ∃ z : ℤ, relationLift P γ m = iLift P c m + z := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | k
      · exact ⟨0, by simp [relationLift, iLift_zero]⟩
      · let zf : ℕ → ℤ := fun j => if h : j < k + 1 then Classical.choose (ih j h) else 0
        have hz : ∀ j < k + 1, relationLift P γ j = iLift P c j + zf j := fun j hj => by
          simp only [zf, dif_pos hj]; exact Classical.choose_spec (ih j hj)
        set δ : ℤ := ∑ i ∈ Finset.range P.natDegree, if i < k then P.coeff (i+1) * zf (k - i) else 0
        have Yeq : relationKnown P γ k = relationKnown P cc k - δ := by
          have e : (∑ i ∈ Finset.range P.natDegree,
              if i < k then (P.coeff (i+1) : ℝ) * relationLift P γ (k - i) else 0) =
              (∑ i ∈ Finset.range P.natDegree,
                if i < k then (P.coeff (i+1) : ℝ) * relationLift P cc (k - i) else 0) + (δ : ℝ) := by
            simp only [δ]; push_cast
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            split_ifs with hi
            · rw [hz (k - i) (by omega), iLift]; ring
            · ring
          simp only [relationKnown]; rw [e]; ring
        have γk : γ k (relationKnown P γ k) = (c k + δ) % K := by
          simp only [γ]; rw [Yeq, show relationKnown P cc k - (relationKnown P cc k - δ) = (δ:ℝ) by ring,
            round_intCast]
        refine ⟨-(Int.sign (P.coeff 0)) * ((c k + δ) / K), ?_⟩
        rw [relationLift_succ, γk, iLift, relationLift_succ, Int.emod_def, Yeq]
        have p0r : (P.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast p0
        push_cast
        rw [div_add' _ _ _ p0r, div_left_inj' p0r]
        have Ks : (K : ℝ) = (Int.sign (P.coeff 0) : ℝ) * (P.coeff 0 : ℝ) := by
          simp only [K]
          rcases lt_or_gt_of_ne p0 with h | h
          · rw [Int.sign_eq_neg_one_of_neg h]; push_cast
            rw [abs_of_neg (by exact_mod_cast h)]; ring
          · rw [Int.sign_eq_one_of_pos h]; push_cast
            rw [abs_of_pos (by exact_mod_cast h)]; ring
        have ss : (Int.sign (P.coeff 0) : ℝ) * (Int.sign (P.coeff 0) : ℝ) = 1 := by
          rcases lt_or_gt_of_ne p0 with h | h
          · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
          · rw [Int.sign_eq_one_of_pos h]; norm_num
        rw [Ks]
        simp only [cc]
        ring
  -- realized digits
  have bnd : ∀ k, 0 ≤ γ k (relationKnown P γ k) ∧ γ k (relationKnown P γ k) < K := fun k =>
    ⟨Int.emod_nonneg _ Kpos.ne', Int.emod_lt_of_pos _ Kpos⟩
  let u : ℕ → Fin (P.coeff 0).natAbs := fun k =>
    ⟨(γ k (relationKnown P γ k)).toNat, by have := bnd k; simp only [K] at this; omega⟩
  refine ⟨u, ?_⟩
  have lifts : ∀ m, relationLift P γ m = relationLift P (fun k _ => ((u k : ℕ) : ℤ)) m := by
    apply relationLift_realized P γ
    intro k y
    simp only [u, Fin.val_mk]
    exact Int.toNat_of_nonneg (bnd k).1
  funext j
  rcases j with n | n
  · rfl
  · change ((relationLift P (fun k _ => ((u k : ℕ) : ℤ)) (n+1) : ℝ) : PhaseCircle) = (iLift P c (n+1) : PhaseCircle)
    rw [← lifts]
    obtain ⟨z, hz⟩ := close (n+1)
    exact circle_eq_iff_int.2 ⟨z, by rw [hz]; ring⟩

/-- Sums of digit phases are digit phases. -/
theorem exists_digits_add (P : ℤ[X]) (p0 : P.coeff 0 ≠ 0) {K : ℕ} (hK : K = (P.coeff 0).natAbs)
    (a u : ℕ → Fin K) : ∃ w : ℕ → Fin K, digitPhase P w = digitPhase P a + digitPhase P u := by
  subst hK
  obtain ⟨w, hw⟩ := exists_digits P p0 ((fun k => ((a k : ℕ) : ℤ)) + fun k => ((u k : ℕ) : ℤ))
  exact ⟨w, by rw [hw, iPhase_add]; rfl⟩

/-- Differences of digit phases are digit phases. -/
theorem exists_digits_sub (P : ℤ[X]) (p0 : P.coeff 0 ≠ 0) {K : ℕ} (hK : K = (P.coeff 0).natAbs)
    (a u : ℕ → Fin K) : ∃ w : ℕ → Fin K, digitPhase P w = digitPhase P u - digitPhase P a := by
  subst hK
  obtain ⟨w, hw⟩ := exists_digits P p0 ((fun k => ((u k : ℕ) : ℤ)) + -fun k => ((a k : ℕ) : ℤ))
  exact ⟨w, by rw [hw, iPhase_add, iPhase_neg, sub_eq_add_neg]; rfl⟩

/-- The first `N` past coordinates of a digit phase determine the first `N` digits. -/
theorem digits_eq_of_coords (P : ℤ[X]) {K : ℕ} (hK : K = (P.coeff 0).natAbs) {u u' : ℕ → Fin K}
    {N : ℕ} (h : ∀ k < N, digitPhase P u (Int.negSucc k) = digitPhase P u' (Int.negSucc k)) :
    ∀ k < N, u k = u' k := by
  subst hK
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have prev : ∀ j < k, u j = u' j := fun j hj => ih j hj (by omega)
    have same : ∀ m ≤ k, relationLift P (fun k _ => ((u k : ℕ) : ℤ)) m =
        relationLift P (fun k _ => ((u' k : ℕ) : ℤ)) m :=
      relationLift_congr P (n := k) (fun i hi _ => by rw [prev i hi])
    have known : relationKnown P (fun k _ => ((u k : ℕ) : ℤ)) k = relationKnown P (fun k _ => ((u' k : ℕ) : ℤ)) k := by
      unfold relationKnown
      congr 1; apply Finset.sum_congr rfl; intro i _
      split_ifs with hi
      · rw [same (k - i) (by omega)]
      · rfl
    have hc := h k hk
    change ((relationLift P (fun k _ => ((u k : ℕ) : ℤ)) (k+1) : ℝ) : PhaseCircle) =
      ((relationLift P (fun k _ => ((u' k : ℕ) : ℤ)) (k+1) : ℝ) : PhaseCircle) at hc
    rw [relationLift_succ, relationLift_succ, known] at hc
    obtain ⟨n, hn⟩ := circle_eq_iff_int.1 hc
    have p0 : P.coeff 0 ≠ 0 := by
      intro z; have := (u k).2; simp [z] at this
    have p0r : (P.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast p0
    have e : ((u k : ℕ) : ℝ) - (u' k : ℕ) = n * P.coeff 0 := by
      rw [← sub_div, div_eq_iff p0r] at hn; push_cast at hn; linarith
    have ei : ((u k : ℕ) : ℤ) - (u' k : ℕ) = n * P.coeff 0 := by exact_mod_cast e
    have b1 := (u k).2
    have b2 := (u' k).2
    have : n = 0 := by
      by_contra hn0
      have : (P.coeff 0).natAbs ≤ (n * P.coeff 0).natAbs := by
        rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hn0)
      omega
    rw [this, zero_mul, sub_eq_zero] at ei
    exact Fin.ext (by exact_mod_cast ei)

/-! ### The uniform digit law -/

section Law
variable {K : ℕ} [NeZero K]

/-- Cylinder of a prefix tuple, extended by zeros. -/
def extZero {N : ℕ} (p : Fin N → Fin K) : ℕ → Fin K := fun j => if h : j < N then p ⟨j, h⟩ else 0

theorem extZero_mem {N : ℕ} (p : Fin N → Fin K) : extZero p ∈ digitCyl N p := fun i => by
  simp [extZero]

/-- A probability measure on digit sequences with uniform cylinder masses is the digit law. -/
theorem digitLaw_ext (μ : Measure (ℕ → Fin K)) [IsProbabilityMeasure μ]
    (h : ∀ N (p : Fin N → Fin K), μ (digitCyl N p) = ((K:ℝ≥0∞) ^ N)⁻¹) : μ = digitLaw K := by
  classical
  have eqCyl : ∀ N (p : Fin N → Fin K), μ (digitCyl N p) = digitLaw K (digitCyl N p) := fun N p => by
    rw [h, digitLaw_cyl]
  conv_rhs => rw [digitLaw]
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => (PMF.uniformOfFintype (Fin K)).toMeasure) fun s t mt => ?_
  set N := s.sup id + 1
  have hN : ∀ i ∈ s, i < N := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  set S := Finset.univ.filter (fun p : Fin N → Fin K => ∀ i : Fin N, (i:ℕ) ∈ s → p i ∈ t i)
  have eq : Set.pi (s : Set ℕ) t = ⋃ p ∈ S, digitCyl N p := by
    ext v
    simp only [Set.mem_pi, Finset.mem_coe, mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro hv; exact ⟨fun i => v i, fun i hi => hv i hi, fun i => rfl⟩
    · rintro ⟨p, hp, hv⟩ i hi
      have := hp ⟨i, hN i hi⟩ hi
      rwa [← hv ⟨i, hN i hi⟩] at this
  have disj : PairwiseDisjoint (S : Set (Fin N → Fin K)) fun p => digitCyl N p := by
    intro p _ p' _ hne
    refine Set.disjoint_left.2 fun v hv hv' => hne (funext fun i => (hv i).symm.trans (hv' i))
  have meas : ∀ p ∈ S, MeasurableSet (digitCyl N p) := fun p _ => measurableSet_digitCyl N p
  have law : digitLaw K (Set.pi (s : Set ℕ) t) = ∏ i ∈ s, (PMF.uniformOfFintype (Fin K)).toMeasure (t i) := by
    rw [digitLaw, Measure.infinitePi_pi _ mt]
  rw [← law, eq, measure_biUnion_finset disj meas, measure_biUnion_finset disj meas]
  exact Finset.sum_congr rfl fun p _ => eqCyl N p

/-- The digit law restricted to a cylinder of length `m` and shifted by `m`. -/
theorem digitLaw_cyl_shift (m : ℕ) (p : Fin m → Fin K) :
    ((K:ℝ≥0∞) ^ m) • ((digitLaw K).restrict (digitCyl m p)).map (fun u k => u (m + k)) = digitLaw K := by
  have Kne : (K:ℝ≥0∞) ≠ 0 := by simp [NeZero.ne K]
  have Kt : (K:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have ms : Measurable (fun (u : ℕ → Fin K) (k : ℕ) => u (m + k)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (m + k)
  have cyl : ∀ N (q : Fin N → Fin K), (((K:ℝ≥0∞) ^ m) •
      ((digitLaw K).restrict (digitCyl m p)).map (fun u k => u (m + k))) (digitCyl N q) = ((K:ℝ≥0∞) ^ N)⁻¹ := by
    intro N q
    rw [Measure.smul_apply, Measure.map_apply ms (measurableSet_digitCyl N q),
      Measure.restrict_apply ((measurableSet_digitCyl N q).preimage ms), smul_eq_mul]
    have e : (fun (u : ℕ → Fin K) (k : ℕ) => u (m + k)) ⁻¹' digitCyl N q ∩ digitCyl m p =
        digitCyl (m + N) (Fin.append p q) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, digitCyl, mem_setOf_eq]
      constructor
      · rintro ⟨hq, hp⟩ i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact hp i
        · rw [Fin.append_right]; exact hq i
      · intro h
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have := h (Fin.natAdd m i); rwa [Fin.append_right] at this
        · have := h (Fin.castAdd N i); rwa [Fin.append_left] at this
    rw [e, digitLaw_cyl, pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero _ Kne)) (Or.inl (ENNReal.pow_ne_top Kt)),
      ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ Kne) (ENNReal.pow_ne_top Kt), one_mul]
  haveI : IsProbabilityMeasure (((K:ℝ≥0∞) ^ m) •
      ((digitLaw K).restrict (digitCyl m p)).map (fun u k => u (m + k))) := ⟨by
    have := cyl 0 Fin.elim0
    have u : digitCyl 0 (Fin.elim0 : Fin 0 → Fin K) = univ := by ext v; simp [digitCyl]
    rwa [u, pow_zero, inv_one] at this⟩
  exact digitLaw_ext _ cyl

/-- **Translation invariance of the digit law.** Translating the digit phases by
a digit phase does not change their law. -/
theorem digitLaw_map_add (P : ℤ[X]) (p0 : P.coeff 0 ≠ 0) (hK : K = (P.coeff 0).natAbs)
    (a : ℕ → Fin K) :
    (digitLaw K).map (fun u => digitPhase P a + digitPhase P u) = (digitLaw K).map (digitPhase P) := by
  classical
  have R_spec := fun u => Classical.choose_spec (exists_digits_add P p0 hK a u)
  set R := fun u => Classical.choose (exists_digits_add P p0 hK a u)
  -- the prefix map
  let φ : (N : ℕ) → (Fin N → Fin K) → (Fin N → Fin K) := fun N p i => R (extZero p) i
  have agree : ∀ (N : ℕ) (u v : ℕ → Fin K), (∀ i < N, u i = v i) → ∀ i < N, R u i = R v i := by
    intro N u v huv
    apply digits_eq_of_coords P hK
    intro k hk
    rw [R_spec u, R_spec v, Pi.add_apply, Pi.add_apply, digitPhase_agree P huv k hk]
  have prefix_eq : ∀ (N : ℕ) (u : ℕ → Fin K) (i : Fin N), R u i = φ N (fun j => u j) i := by
    intro N u i
    exact agree N u (extZero fun j : Fin N => u j) (fun j hj => by simp [extZero, hj]) i i.2
  have inj : ∀ N, Function.Injective (φ N) := by
    intro N p p' hpp
    have hR : ∀ i < N, R (extZero p) i = R (extZero p') i := fun i hi => congrFun hpp ⟨i, hi⟩
    have hc : ∀ k < N, digitPhase P (extZero p) (Int.negSucc k) = digitPhase P (extZero p') (Int.negSucc k) := by
      intro k hk
      have := digitPhase_agree P hR k hk
      rw [R_spec, R_spec, Pi.add_apply, Pi.add_apply] at this
      exact add_left_cancel this
    have := digits_eq_of_coords P hK hc
    funext i
    have h1 := this i i.2
    simpa [extZero] using h1
  have bij : ∀ N, Function.Bijective (φ N) := fun N => (inj N).bijective_of_finite
  -- measurability of `R`
  have mR : Measurable R := by
    apply measurable_pi_lambda; intro k
    have e : (fun u => R u k) = (fun p : Fin (k+1) → Fin K => φ (k+1) p ⟨k, Nat.lt_succ_self k⟩) ∘
        (fun u (j : Fin (k+1)) => u j) := by
      funext u; exact prefix_eq (k+1) u ⟨k, Nat.lt_succ_self k⟩
    rw [e]
    exact (measurable_of_countable _).comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  -- `R` preserves the digit law
  have pres : (digitLaw K).map R = digitLaw K := by
    haveI : IsProbabilityMeasure ((digitLaw K).map R) := isProbabilityMeasure_map mR.aemeasurable
    apply digitLaw_ext
    intro N p
    obtain ⟨p', hp'⟩ := (bij N).2 p
    rw [Measure.map_apply mR (measurableSet_digitCyl N p)]
    have e : R ⁻¹' digitCyl N p = digitCyl N p' := by
      ext u
      simp only [mem_preimage, digitCyl, mem_setOf_eq]
      constructor
      · intro hu
        have : φ N (fun j => u j) = φ N p' := by
          rw [hp']; funext i; rw [← prefix_eq]; exact hu i
        intro i; exact congrFun (inj N this) i
      · intro hu i
        rw [prefix_eq N u i, show (fun j : Fin N => u j) = p' from funext hu, hp']
    rw [e, digitLaw_cyl]
  have comp : (fun u => digitPhase P a + digitPhase P u) = digitPhase P ∘ R := by
    funext u; exact (R_spec u).symm
  rw [comp, ← Measure.map_map (measurable_digitPhase P) mR, pres]

end Law

/-! ### Shifting digit phases -/

/-- Shift of a phase by `m` steps into the past. -/
def backShift (m : ℕ) (W : PhaseSpace) : PhaseSpace := fun j => W (j - m)

theorem backShift_add (m : ℕ) (V W : PhaseSpace) : backShift m (V + W) = backShift m V + backShift m W := rfl

theorem backShift_negSucc (m : ℕ) (W : PhaseSpace) (n : ℕ) :
    backShift m W (Int.negSucc n) = W (Int.negSucc (n + m)) := by
  simp only [backShift]; congr 1; rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring

/-- Truncation of a digit sequence after `m` digits. -/
def truncDigits {K : ℕ} [NeZero K] (m : ℕ) (u : ℕ → Fin K) : ℕ → Fin K := fun k => if k < m then u k else 0

/-- Shift decomposition of digit phases. -/
theorem backShift_digitPhase (P : ℤ[X]) {K : ℕ} [NeZero K] (m : ℕ) (u : ℕ → Fin K) :
    backShift m (digitPhase P u) =
      backShift m (digitPhase P (truncDigits m u)) + digitPhase P (fun k => u (m + k)) := by
  set ct : ℕ → ℤ := fun k => if k < m then 0 else ((u k : ℕ) : ℤ)
  have split : (fun k => ((u k : ℕ) : ℤ)) = (fun k => ((truncDigits m u k : ℕ) : ℤ)) + ct := by
    funext k; simp only [truncDigits, ct, Pi.add_apply]; split_ifs <;> simp
  rw [digitPhase_eq_iPhase, split, iPhase_add, backShift_add, ← digitPhase_eq_iPhase]
  congr 1
  have hc : ∀ k < m, ct k = 0 := fun k hk => by simp [ct, hk]
  funext j
  rcases j with n | n
  · -- nonnegative times
    change iPhase P ct ((n:ℤ) - m) = iPhase P (fun k => ((u (m + k) : ℕ) : ℤ)) (Int.ofNat n)
    rw [iPhase_ofNat]
    by_cases hnm : m ≤ n
    · rw [show (n:ℤ) - m = Int.ofNat (n - m) by rw [Int.ofNat_eq_coe]; omega, iPhase_ofNat]
    · rw [show (n:ℤ) - m = Int.negSucc (m - n - 1) by rw [Int.negSucc_eq]; omega, iPhase_negSucc,
        iLift_eq_zero_of_prefix P hc (m - n - 1 + 1) (by omega)]
      simp
  · change iPhase P ct (Int.negSucc n - m) = iPhase P (fun k => ((u (m + k) : ℕ) : ℤ)) (Int.negSucc n)
    rw [show Int.negSucc n - m = Int.negSucc (n + m) by rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring,
      iPhase_negSucc, iPhase_negSucc, show n + m + 1 = m + (n + 1) by ring, iLift_shift P hc]
    congr 3
    funext k
    simp [ct]

end Takagi
