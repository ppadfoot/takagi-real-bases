import Takagi.SlopeMoments
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform

/-! Spread trees from digit expansions. The law of a function of independent
uniform digits is the root of a spread tree when agreement in the first `k`
digits forces values within `D r^k` and distinct next digits force values at
least `g r^k` apart (Corollary 4.2 of the preprint, tree part). -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology

/-- Independent uniform digits in `Fin K`. -/
def digitLaw (K : ℕ) [NeZero K] : Measure (ℕ → Fin K) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Fin K)).toMeasure)

instance (K : ℕ) [NeZero K] : IsProbabilityMeasure (digitLaw K) := by
  unfold digitLaw; infer_instance

/-- Addresses whose first `k` digits are `u`. -/
def digitCyl {K : ℕ} (k : ℕ) (u : Fin k → Fin K) : Set (ℕ → Fin K) :=
  {v | ∀ i : Fin k, v i = u i}

theorem measurableSet_digitCyl {K : ℕ} (k : ℕ) (u : Fin k → Fin K) :
    MeasurableSet (digitCyl k u) := by
  simp only [digitCyl, setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (show MeasurableSet ((fun v : ℕ → Fin K => v (i:ℕ)) ⁻¹' {u i}) from
      (measurableSet_singleton (u i)).preimage (measurable_pi_apply (i:ℕ)))

theorem digitLaw_cyl (K : ℕ) [NeZero K] (k : ℕ) (u : Fin k → Fin K) :
    digitLaw K (digitCyl k u) = ((K:ℝ≥0∞) ^ k)⁻¹ := by
  have e : digitCyl k u = Set.pi (Finset.range k : Set ℕ)
      (fun i => if h : i < k then {u ⟨i, h⟩} else univ) := by
    ext v
    simp only [digitCyl, mem_setOf_eq, Set.mem_pi, Finset.coe_range, mem_Iio]
    constructor
    · intro hv i hi; rw [dif_pos hi]; exact hv ⟨i, hi⟩
    · intro hv i; have := hv i i.2; rw [dif_pos i.2] at this; exact this
  rw [e, digitLaw, Measure.infinitePi_pi]
  · have one : ∀ i ∈ Finset.range k, (PMF.uniformOfFintype (Fin K)).toMeasure
        (if h : i < k then {u ⟨i, h⟩} else univ) = (K:ℝ≥0∞)⁻¹ := by
      intro i hi
      rw [dif_pos (Finset.mem_range.1 hi), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Finset.prod_congr rfl one, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
  · intro i _; split_ifs <;> simp

theorem digitCyl_snoc_subset {K : ℕ} (k : ℕ) (u : Fin k → Fin K) (j : Fin K) :
    digitCyl (k+1) (Fin.snoc u j) ⊆ digitCyl k u := by
  intro v hv i
  have := hv (Fin.castSucc i)
  rwa [Fin.snoc_castSucc] at this

theorem digitCyl_eq_union {K : ℕ} (k : ℕ) (u : Fin k → Fin K) :
    digitCyl k u = ⋃ j ∈ (Finset.univ : Finset (Fin K)), digitCyl (k+1) (Fin.snoc u j) := by
  ext v
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
  constructor
  · intro hv
    refine ⟨v k, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · rw [Fin.snoc_castSucc]; exact hv i
  · rintro ⟨j, hj⟩; exact digitCyl_snoc_subset k u j hj

theorem digitCyl_disjoint {K : ℕ} (k : ℕ) (u : Fin k → Fin K) :
    PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) fun j => digitCyl (k+1) (Fin.snoc u j) := by
  intro j _ j' _ hne
  refine Set.disjoint_left.2 fun v hv hv' => hne ?_
  have a := hv (Fin.last k)
  have b := hv' (Fin.last k)
  simp only [Fin.snoc_last] at a b
  exact a.symm.trans b

/-- The tree of conditional laws of a function of the digits. -/
def digitNode {K : ℕ} [NeZero K] (f : (ℕ → Fin K) → ℝ) (k : ℕ) (u : Fin k → Fin K) : Measure ℝ :=
  ((K:ℝ≥0∞) ^ k) • ((digitLaw K).restrict (digitCyl k u)).map f

theorem digitNode_apply {K : ℕ} [NeZero K] {f : (ℕ → Fin K) → ℝ} (mf : Measurable f) (k : ℕ)
    (u : Fin k → Fin K) {S : Set ℝ} (hS : MeasurableSet S) :
    digitNode f k u S = (K:ℝ≥0∞) ^ k * digitLaw K (f ⁻¹' S ∩ digitCyl k u) := by
  rw [digitNode, Measure.smul_apply, Measure.map_apply mf hS, Measure.restrict_apply (mf hS), smul_eq_mul]

/-- **Trees from digit expansions.** -/
theorem spreadTree_of_digits {K : ℕ} [NeZero K] (hK : 2 ≤ K) (f : (ℕ → Fin K) → ℝ) (mf : Measurable f)
    {D g r : ℝ} (hg : 0 ≤ g)
    (diam : ∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → |f v - f w| ≤ D * r ^ k)
    (sep : ∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → v k ≠ w k → g * r ^ k ≤ |f v - f w|) :
    ∃ T : SpreadTree K D (g / 2) (1 / 2) r, T.root = (digitLaw K).map f := by
  have Kne : (K:ℝ≥0∞) ≠ 0 := by simp [NeZero.ne K]
  have Kt : (K:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have mc := measurableSet_digitCyl (K := K)
  -- a point of each cylinder
  let pt (k : ℕ) (u : Fin k → Fin K) : ℕ → Fin K := fun i => if h : i < k then u ⟨i, h⟩ else 0
  have pt_mem : ∀ k u, pt k u ∈ digitCyl k u := fun k u i => by simp [pt]
  have agree : ∀ k (u : Fin k → Fin K) v w, v ∈ digitCyl k u → w ∈ digitCyl k u → ∀ i < k, v i = w i :=
    fun k u v w hv hw i hi => (hv ⟨i, hi⟩).trans (hw ⟨i, hi⟩).symm
  have prob : ∀ k u, IsProbabilityMeasure (digitNode f k u) := fun k u => ⟨by
    rw [digitNode_apply mf k u MeasurableSet.univ, preimage_univ, univ_inter, digitLaw_cyl]
    exact ENNReal.mul_inv_cancel (pow_ne_zero _ Kne) (ENNReal.pow_ne_top Kt)⟩
  have ae_cyl : ∀ k u, ∀ (P : ℝ → Prop), MeasurableSet {x | P x} → (∀ v ∈ digitCyl k u, P (f v)) →
      ∀ᵐ x ∂digitNode f k u, P x := by
    intro k u P hPm hP
    rw [digitNode, Measure.ae_smul_measure_iff (pow_ne_zero _ Kne), ae_map_iff mf.aemeasurable hPm]
    exact (ae_restrict_mem (mc k u)).mono fun v hv => hP v hv
  have center : ∀ k u, ∃ m, ∀ᵐ x ∂digitNode f k u, |x - m| ≤ D * r ^ k := fun k u =>
    ⟨f (pt k u), ae_cyl k u _ (measurableSet_le (by fun_prop) measurable_const) fun v hv =>
      diam k v (pt k u) (agree k u v _ hv (pt_mem k u))⟩
  have branch : ∀ k u, digitNode f k u = (K:ℝ≥0∞)⁻¹ • ∑ j : Fin K, digitNode f (k+1) (Fin.snoc u j) := by
    intro k u
    ext S hS
    have R : ((K:ℝ≥0∞)⁻¹ • ∑ j : Fin K, digitNode f (k+1) (Fin.snoc u j)) S =
        (K:ℝ≥0∞)⁻¹ * ∑ j : Fin K, (K:ℝ≥0∞) ^ (k+1) * digitLaw K (f ⁻¹' S ∩ digitCyl (k+1) (Fin.snoc u j)) := by
      rw [Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
      congr 1; apply Finset.sum_congr rfl; intro j _; exact digitNode_apply mf (k+1) _ hS
    have U : digitLaw K (f ⁻¹' S ∩ digitCyl k u) =
        ∑ j : Fin K, digitLaw K (f ⁻¹' S ∩ digitCyl (k+1) (Fin.snoc u j)) := by
      rw [digitCyl_eq_union k u, inter_iUnion₂, measure_biUnion_finset]
      · intro j _ j' _ hne
        exact ((digitCyl_disjoint k u) (Finset.mem_coe.2 (Finset.mem_univ j))
          (Finset.mem_coe.2 (Finset.mem_univ j')) hne).mono inter_subset_right inter_subset_right
      · intro j _; exact (mf hS).inter (mc _ _)
    rw [R, digitNode_apply mf k u hS, U, ← Finset.mul_sum, ← mul_assoc, pow_succ, mul_comm _ (K:ℝ≥0∞),
      ← mul_assoc, ENNReal.inv_mul_cancel Kne Kt, one_mul]
  have spread : ∀ k u, Spread (digitNode f k u) (g / 2 * r ^ k) (1 / 2) := by
    classical
    intro k u z
    set ε := g / 2 * r ^ k
    set G := Finset.univ.filter (fun j : Fin K => ∀ v ∈ digitCyl (k+1) (Fin.snoc u j), ε ≤ |f v - z|)
    have hGc : (Finset.univ \ G).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro j hj j' hj'
      simp only [G, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_forall,
        not_le] at hj hj'
      obtain ⟨v, hv, hvz⟩ := hj
      obtain ⟨w, hw, hwz⟩ := hj'
      by_contra hne
      have hvk : v k = j := by have := hv (Fin.last k); simpa using this
      have hwk : w k = j' := by have := hw (Fin.last k); simpa using this
      have s1 := sep k v w (agree k u v w (digitCyl_snoc_subset k u j hv) (digitCyl_snoc_subset k u j' hw))
        (by rw [hvk, hwk]; exact hne)
      have : |f v - f w| < g * r ^ k := by
        calc |f v - f w| = |(f v - z) - (f w - z)| := by ring_nf
          _ ≤ |f v - z| + |f w - z| := abs_sub _ _
          _ < ε + ε := add_lt_add hvz hwz
          _ = g * r ^ k := by simp only [ε]; ring
      linarith
    have hGcard : K - 1 ≤ G.card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    have mS : MeasurableSet {x : ℝ | ε ≤ |x - z|} := measurableSet_le measurable_const (by fun_prop)
    have sub : (⋃ j ∈ G, digitCyl (k+1) (Fin.snoc u j)) ⊆ f ⁻¹' {x | ε ≤ |x - z|} ∩ digitCyl k u := by
      intro v hv
      simp only [mem_iUnion] at hv
      obtain ⟨j, hj, hvj⟩ := hv
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨hj v hvj, digitCyl_snoc_subset k u j hvj⟩
    have mass : digitLaw K (⋃ j ∈ G, digitCyl (k+1) (Fin.snoc u j)) = G.card * ((K:ℝ≥0∞) ^ (k+1))⁻¹ := by
      rw [measure_biUnion_finset]
      · simp_rw [digitLaw_cyl]; rw [Finset.sum_const, nsmul_eq_mul]
      · intro j _ j' _ hne
        exact (digitCyl_disjoint k u) (Finset.mem_coe.2 (Finset.mem_univ j)) (Finset.mem_coe.2 (Finset.mem_univ j')) hne
      · intro j _; exact mc _ _
    have lower : ENNReal.ofReal (1/2) ≤ digitNode f k u {x | ε ≤ |x - z|} := by
      rw [digitNode_apply mf k u mS]
      have Kpos : (0:ℝ) < K := by exact_mod_cast (NeZero.pos K)
      have e1 : (K:ℝ≥0∞) ^ k * (G.card * ((K:ℝ≥0∞) ^ (k+1))⁻¹) = ENNReal.ofReal ((G.card : ℝ) / K) := by
        rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ Kne)) (Or.inl (ENNReal.pow_ne_top Kt)),
          ← mul_assoc, mul_comm ((K:ℝ≥0∞) ^ k), mul_assoc (G.card : ℝ≥0∞), ← mul_assoc ((K:ℝ≥0∞) ^ k),
          ENNReal.mul_inv_cancel (pow_ne_zero _ Kne) (ENNReal.pow_ne_top Kt), one_mul,
          ENNReal.ofReal_div_of_pos Kpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
      calc ENNReal.ofReal (1/2) ≤ (K:ℝ≥0∞) ^ k * (G.card * ((K:ℝ≥0∞) ^ (k+1))⁻¹) := by
            rw [e1]
            apply ENNReal.ofReal_le_ofReal
            rw [le_div_iff₀ Kpos]
            have : (K:ℝ) - 1 ≤ G.card := by
              have h := hGcard
              have : ((K - 1 : ℕ) : ℝ) = (K:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
              rw [← this]; exact_mod_cast h
            have K2 : (2:ℝ) ≤ K := by exact_mod_cast hK
            linarith
        _ ≤ _ := by rw [← mass]; exact mul_le_mul_left' (measure_mono sub) _
    haveI := prob k u
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 lower
  refine ⟨⟨by omega, digitNode f, prob, center, spread, branch⟩, ?_⟩
  show digitNode f 0 Fin.elim0 = (digitLaw K).map f
  have : digitCyl 0 (Fin.elim0 : Fin 0 → Fin K) = univ := by
    ext v; simp [digitCyl]
  rw [digitNode, pow_zero, one_smul, this, Measure.restrict_univ]

end Takagi
