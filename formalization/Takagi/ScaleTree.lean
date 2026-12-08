import Takagi.SlopeMoments

/-! # Spread trees with variable scales

Lemma B.2 for trees whose levels have scales `σ k` with ratios between two
fixed constants. The constants of the small-ball and moment bounds depend
only on the ratio bounds and the size of the root scale, so they are uniform
over families of trees, e.g. over all one-dimensional projections of a
vector law. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open MeasureTheory ProbabilityTheory Complex Set Filter Metric
open scoped ENNReal NNReal Topology ComplexConjugate


/-- A tree of laws with `K` branches: each node is the equal-weight average of its
children, has diameter `D r^k` and spread `a r^k` at level `k`. -/
structure ScaleTree (K : ℕ) (D a p0 : ℝ) (σ : ℕ → ℝ) where
  K_pos : 0 < K
  node : (k : ℕ) → (Fin k → Fin K) → Measure ℝ
  prob : ∀ k f, IsProbabilityMeasure (node k f)
  center : ∀ k f, ∃ m, ∀ᵐ x ∂node k f, |x - m| ≤ D * σ k
  spread : ∀ k f, Spread (node k f) (a * σ k) p0
  branch : ∀ k f, node k f = (K:ℝ≥0∞)⁻¹ • ∑ j : Fin K, node (k+1) (Fin.snoc f j)

namespace ScaleTree
variable {K : ℕ} {D a p0 : ℝ} {σ : ℕ → ℝ} (T : ScaleTree K D a p0 σ)

/-- The law at the root. -/
def root : Measure ℝ := T.node 0 Fin.elim0

instance (k : ℕ) (f : Fin k → Fin K) : IsProbabilityMeasure (T.node k f) := T.prob k f

theorem root_eq_level (k : ℕ) :
    T.root = ((K:ℝ≥0∞) ^ k)⁻¹ • ∑ f : Fin k → Fin K, T.node k f := by
  induction k with
  | zero =>
    simp only [pow_zero, inv_one, one_smul]
    rw [Fintype.sum_unique]; rfl
  | succ k ih =>
    rw [ih]
    have : ∑ f : Fin k → Fin K, T.node k f =
        (K:ℝ≥0∞)⁻¹ • ∑ g : Fin (k+1) → Fin K, T.node (k+1) g := by
      simp_rw [T.branch k]
      rw [← Finset.smul_sum]
      congr 1
      rw [← (Fin.snocEquiv (fun _ : Fin (k+1) => Fin K)).sum_comp, Fintype.sum_prod_type_right]
      rfl
    rw [this, smul_smul, pow_succ, ENNReal.mul_inv (by simp) (by simp)]

/-- Convolution of the laws at a tuple of nodes. -/
def tupleConv {n k : ℕ} (P : Fin n → (Fin k → Fin K)) : Measure ℝ :=
  listConv (List.ofFn fun i => T.node k (P i))

theorem tupleConv_allProb {n k : ℕ} (P : Fin n → (Fin k → Fin K)) :
    AllProb (List.ofFn fun i => T.node k (P i)) := by
  intro μ hμ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hμ
  infer_instance

theorem conv_apply_eq_lintegral (μ ν : Measure ℝ) [SFinite ν] {S : Set ℝ} (hS : MeasurableSet S) :
    (μ.conv ν) S = ∫⁻ x, ν ((x + ·) ⁻¹' S) ∂μ := by
  rw [← lintegral_indicator_one hS, Measure.lintegral_conv (measurable_one.indicator hS)]
  congr 1; funext x
  rw [← lintegral_indicator_one (measurable_const_add x hS)]
  rfl

/-- The `n`-fold convolution of the root is the average of the tuple convolutions
at any level. -/
theorem replicate_eq_tuples (k : ℕ) : ∀ n : ℕ, ∀ S : Set ℝ, MeasurableSet S →
    listConv (List.replicate n T.root) S =
      ((K:ℝ≥0∞) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), T.tupleConv P S
  | 0, S, hS => by
    simp [tupleConv, listConv]
  | n+1, S, hS => by
    have hP : ∀ P : Fin n → (Fin k → Fin K), IsProbabilityMeasure (T.tupleConv P) :=
      fun P => listConv_prob _ (T.tupleConv_allProb P)
    haveI : IsProbabilityMeasure (listConv (List.replicate n T.root)) := by
      apply listConv_prob
      intro μ hμ
      rw [List.eq_of_mem_replicate hμ]
      exact T.prob 0 _
    simp only [List.replicate_succ, listConv]
    rw [conv_apply_eq_lintegral _ _ hS]
    have inner : ∀ x : ℝ, listConv (List.replicate n T.root) ((x + ·) ⁻¹' S) =
        ((K:ℝ≥0∞) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), T.tupleConv P ((x + ·) ⁻¹' S) :=
      fun x => replicate_eq_tuples k n _ (measurable_const_add x hS)
    simp_rw [inner]
    rw [T.root_eq_level k, lintegral_smul_measure, lintegral_finset_sum_measure]
    have meas : ∀ P : Fin n → (Fin k → Fin K), Measurable fun x : ℝ => T.tupleConv P ((x + ·) ⁻¹' S) :=
      fun P => measurable_measure_prodMk_left (s := {w : ℝ × ℝ | w.1 + w.2 ∈ S}) (measurable_add hS)
    have each : ∀ f : Fin k → Fin K, ∫⁻ x, ((K:ℝ≥0∞) ^ (k * n))⁻¹ *
        ∑ P : Fin n → (Fin k → Fin K), T.tupleConv P ((x + ·) ⁻¹' S) ∂T.node k f =
        ((K:ℝ≥0∞) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          T.tupleConv (Fin.cons f P) S := by
      intro f
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun P _ => meas P),
        lintegral_finset_sum _ (fun P _ => meas P)]
      congr 1; apply Finset.sum_congr rfl; intro P _
      haveI : IsProbabilityMeasure (listConv (List.ofFn fun i => T.node k (P i))) := hP P
      simp only [tupleConv, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, listConv]
      rw [conv_apply_eq_lintegral _ _ hS]
    simp_rw [each]
    rw [← Finset.mul_sum, smul_eq_mul, ← mul_assoc, ← ENNReal.mul_inv (by simp) (by simp), ← pow_add,
      show k + k * n = k * (n + 1) by ring]
    congr 1
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin k → Fin K)).sum_comp, Fintype.sum_prod_type]
    rfl


theorem node_spec (k : ℕ) (f : Fin k → Fin K) : Node (T.node k f) (D * σ k) (a * σ k) p0 :=
  ⟨T.prob k f, T.center k f, T.spread k f⟩

/-- Small balls of a tuple convolution, with decay away from its mean. -/
theorem tuple_ball_bound (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) {h k : ℕ} (hσ : 0 < σ k)
    (hh : 0 < h) (P : Fin (h + h) → (Fin k → Fin K)) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    haveI := listConv_prob _ (T.tupleConv_allProb P)
    (T.tupleConv P).real (ball z b) ≤
        Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * σ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * σ k) ^ 2))) ∧
    ∀ x : ℝ, 0 < x → 2 * x + b ≤ |z - lawMean (T.tupleConv P)| →
      (T.tupleConv P).real (ball z b) ≤
        Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * σ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * σ k) ^ 2))) *
        (((h + h : ℕ) : ℝ) * (D * σ k) ^ 2 / x ^ 2) := by
  set β := Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * σ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * σ k) ^ 2)))
  set l1 := List.ofFn fun i : Fin h => T.node k (P (Fin.castAdd h i))
  set l2 := List.ofFn fun j : Fin h => T.node k (P (Fin.natAdd h j))
  have hsplit : (List.ofFn fun i => T.node k (P i)) = l1 ++ l2 := List.ofFn_add _
  have nodes1 : ∀ ν ∈ l1, Node ν (D * σ k) (a * σ k) p0 := fun ν hν => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hν; exact T.node_spec k _
  have nodes2 : ∀ ν ∈ l2, Node ν (D * σ k) (a * σ k) p0 := fun ν hν => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hν; exact T.node_spec k _
  have Dk : 0 ≤ D * σ k := mul_nonneg hD.le hσ.le
  obtain ⟨hp1, ⟨C1, hC1⟩, hV1⟩ := listConv_facts Dk l1 (fun ν hν => ⟨(nodes1 ν hν).prob, (nodes1 ν hν).center⟩)
  obtain ⟨hp2, ⟨C2, hC2⟩, hV2⟩ := listConv_facts Dk l2 (fun ν hν => ⟨(nodes2 ν hν).prob, (nodes2 ν hν).center⟩)
  haveI := hp1; haveI := hp2
  have len1 : l1.length = h := List.length_ofFn
  have len2 : l2.length = h := List.length_ofFn
  have β1 : ∀ z', (listConv l1).real (ball z' b) ≤ β := fun z' => by
    have := listConv_ball_le (mul_pos hD hσ) (mul_pos ha hσ) hp0 l1 nodes1 (by rw [len1]; exact hh) z' hb
    simp only [len1] at this; exact this
  have β2 : ∀ z', (listConv l2).real (ball z' b) ≤ β := fun z' => by
    have := listConv_ball_le (mul_pos hD hσ) (mul_pos ha hσ) hp0 l2 nodes2 (by rw [len2]; exact hh) z' hb
    simp only [len2] at this; exact this
  have hconv : T.tupleConv P = (listConv l1).conv (listConv l2) := by
    unfold tupleConv; rw [hsplit, listConv_append l1 l2 (fun ν hν => (nodes1 ν hν).prob)
      (fun ν hν => (nodes2 ν hν).prob)]
  have hmean : lawMean (T.tupleConv P) = lawMean (listConv l1) + lawMean (listConv l2) := by
    rw [hconv, lawMean_conv hC1 hC2]
  have sp := conv_ball_split (listConv l1) (listConv l2) hC1 hC2 (by positivity) β1 β2 z
  rw [hconv]
  refine ⟨sp.1, fun x hx far => ?_⟩
  rw [lawMean_conv hC1 hC2] at far
  refine (sp.2 x hx far).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [len1] at hV1; rw [len2] at hV2
  push_cast; linarith


/-- Covering a ball by balls of a fixed radius. -/
theorem ball_le_cover (m : Measure ℝ) [IsFiniteMeasure m] {R q : ℝ} (hR : 0 < R)
    (hq : ∀ z, m.real (ball z R) ≤ q) (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    m.real (ball c ρ) ≤ (⌈2 * ρ / R⌉₊ + 1 : ℕ) * q := by
  set N := ⌈2 * ρ / R⌉₊ + 1
  have cover : ball c ρ ⊆ ⋃ i ∈ Finset.range N, ball (c - ρ + i * R) R := by
    intro y hy
    rw [mem_ball, Real.dist_eq, abs_lt] at hy
    set t := (y - (c - ρ)) / R
    have t0 : 0 ≤ t := div_nonneg (by linarith) hR.le
    have t1 : t < 2 * ρ / R := by
      rw [div_lt_div_iff_of_pos_right hR]; linarith
    refine mem_iUnion₂.2 ⟨⌊t⌋₊, Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.floor_le t0
      have h2 : (⌊t⌋₊ : ℝ) < ⌈2 * ρ / R⌉₊ + 1 := by
        have := Nat.le_ceil (2 * ρ / R); linarith
      exact_mod_cast h2
    · rw [mem_ball, Real.dist_eq, abs_lt]
      have f1 := Nat.floor_le t0
      have f2 := Nat.lt_floor_add_one t
      have ht : y = c - ρ + t * R := by simp only [t]; field_simp
      constructor <;> nlinarith
  calc m.real (ball c ρ) ≤ m.real (⋃ i ∈ Finset.range N, ball (c - ρ + i * R) R) :=
        measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ i ∈ Finset.range N, m.real (ball (c - ρ + i * R) R) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, q := Finset.sum_le_sum fun i _ => hq _
    _ = N * q := by simp


theorem inv_sq_partial (n : ℕ) : ∑ j ∈ Finset.range n, (1 : ℝ) / ((j:ℝ) + 1) ^ 2 ≤ 2 := by
  have tel : ∀ j : ℕ, (1 : ℝ) / ((j:ℝ) + 1) ^ 2 ≤ 2 * (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) := by
    intro j
    have e : 2 * (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) = 2 / (((j:ℝ) + 1) * ((j:ℝ) + 2)) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ j ∈ Finset.range n, (1 : ℝ) / ((j:ℝ) + 1) ^ 2
      ≤ ∑ j ∈ Finset.range n, 2 * (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) := Finset.sum_le_sum fun j _ => tel j
    _ = 2 * (1 - 1 / ((n:ℝ) + 1)) := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_range_sub (fun j : ℕ => -(1 / ((j:ℝ) + 1))) n
        simp only [Nat.cast_add, Nat.cast_one, neg_sub_neg, Nat.cast_zero, zero_add, div_one] at this
        rw [show ∑ j ∈ Finset.range n, (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 2)) =
          ∑ j ∈ Finset.range n, (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 1 + 1)) by
            apply Finset.sum_congr rfl; intro j _; ring_nf, this]
    _ ≤ 2 := by have : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
                linarith

theorem inv_sq_summable : Summable fun j : ℕ => (1 : ℝ) / ((j:ℝ) + 1) ^ 2 :=
  summable_of_sum_range_le (fun j => by positivity) inv_sq_partial

theorem inv_sq_tsum_le : ∑' j : ℕ, (1 : ℝ) / ((j:ℝ) + 1) ^ 2 ≤ 2 :=
  Real.tsum_le_of_sum_range_le (fun j => by positivity) inv_sq_partial


theorem replicate_prob (n : ℕ) : IsProbabilityMeasure (listConv (List.replicate n T.root)) := by
  apply listConv_prob
  intro μ hμ
  rw [List.eq_of_mem_replicate hμ]
  exact T.prob 0 _

theorem replicate_real (k n : ℕ) (S : Set ℝ) (hS : MeasurableSet S) :
    (listConv (List.replicate n T.root)).real S =
      ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), (T.tupleConv P).real S := by
  haveI := T.replicate_prob n
  have hP : ∀ P : Fin n → (Fin k → Fin K), IsProbabilityMeasure (T.tupleConv P) :=
    fun P => listConv_prob _ (T.tupleConv_allProb P)
  rw [measureReal_def, T.replicate_eq_tuples k n S hS, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun P _ => measure_ne_top _ _)]
  congr 1
  simp

set_option maxHeartbeats 1000000 in
/-- Propagation of small-ball bounds for the `2h`-fold convolution across `L` levels. -/
theorem propagate (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) {h : ℕ}
    (hh : 0 < h) (k L : ℕ) (hσ : 0 < σ k) (hσL : 0 < σ (k + L)) (mono : σ (k + L) ≤ σ k) {q : ℝ}
    (hq : ∀ z, (listConv (List.replicate (h + h) T.root)).real
      (ball z (Real.sqrt ((h + h : ℕ) : ℝ) * σ k)) ≤ q) (z : ℝ) :
    (listConv (List.replicate (h + h) T.root)).real (ball z (Real.sqrt ((h + h : ℕ) : ℝ) * σ (k + L))) ≤
      Real.exp (1/2) * (Real.sqrt ((h + h : ℕ) : ℝ) * σ (k + L) * Real.sqrt (3 / (h * p0 * (a * σ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * σ (k + L)) ^ 2 / (16 * (D * σ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2)) * q) := by
  haveI := T.replicate_prob (h + h)
  set n := h + h
  set W := listConv (List.replicate n T.root)
  set R := Real.sqrt (n : ℝ) * σ k
  set b := Real.sqrt (n : ℝ) * σ (k + L)
  set β := Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * σ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * σ k) ^ 2)))
  set N := ⌈2 * (2 * D + 1)⌉₊ + 1
  have npos : (0:ℝ) < n := by positivity
  have Rpos : 0 < R := mul_pos (Real.sqrt_pos.2 npos) hσ
  have bpos : 0 < b := mul_pos (Real.sqrt_pos.2 npos) hσL
  have bR : b ≤ R := by
    simp only [b, R]
    exact mul_le_mul_of_nonneg_left mono (Real.sqrt_nonneg _)
  have R2 : R ^ 2 = n * σ k ^ 2 := by
    simp only [R]; rw [mul_pow, Real.sq_sqrt npos.le]
  have β0 : 0 ≤ β := by positivity
  have q0 : 0 ≤ q := measureReal_nonneg.trans (hq 0)
  have hP : ∀ P : Fin n → (Fin k → Fin K), IsProbabilityMeasure (T.tupleConv P) :=
    fun P => listConv_prob _ (T.tupleConv_allProb P)
  -- covering
  have cov : ∀ c, W.real (ball c ((2 * D + 1) * R)) ≤ N * q := by
    intro c
    have := ball_le_cover W Rpos hq c (ρ := (2 * D + 1) * R) (by positivity)
    rwa [show 2 * ((2 * D + 1) * R) / R = 2 * (2 * D + 1) by field_simp; ring] at this
  -- per tuple facts
  have Dk : 0 ≤ D * σ k := mul_nonneg hD.le hσ.le
  have facts : ∀ P : Fin n → (Fin k → Fin K), (∃ C, ∀ᵐ x ∂T.tupleConv P, |x| ≤ C) ∧
      lawVar (T.tupleConv P) ≤ n * (D * σ k) ^ 2 := by
    intro P
    obtain ⟨_, hC, hV⟩ := listConv_facts Dk (List.ofFn fun i => T.node k (P i)) (fun ν hν => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hν; exact ⟨T.prob k _, T.center k _⟩)
    refine ⟨hC, ?_⟩
    simpa [List.length_ofFn] using hV
  have cheb : ∀ (P : Fin n → (Fin k → Fin K)) (c : ℝ), |lawMean (T.tupleConv P) - c| < R →
      3/4 ≤ (T.tupleConv P).real (ball c ((2 * D + 1) * R)) := by
    intro P c hc
    obtain ⟨⟨C, hC⟩, hV⟩ := facts P
    have y0 : 0 < 2 * D * R := by positivity
    have ch := chebyshev_law hC y0
    have quarter : lawVar (T.tupleConv P) / (2 * D * R) ^ 2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity), mul_pow, R2]
      have : (D * σ k) ^ 2 = D ^ 2 * σ k ^ 2 := by rw [mul_pow]
      rw [this] at hV
      nlinarith
    have sub : {x : ℝ | 2 * D * R ≤ |x - lawMean (T.tupleConv P)|}ᶜ ⊆ ball c ((2 * D + 1) * R) := by
      intro x hx
      simp only [mem_compl_iff, mem_setOf_eq, not_le] at hx
      rw [mem_ball, Real.dist_eq]
      calc |x - c| = |(x - lawMean (T.tupleConv P)) + (lawMean (T.tupleConv P) - c)| := by ring_nf
        _ ≤ |x - lawMean (T.tupleConv P)| + |lawMean (T.tupleConv P) - c| := abs_add _ _
        _ < 2 * D * R + R := by linarith
        _ = (2 * D + 1) * R := by ring
    have mS : MeasurableSet {x : ℝ | 2 * D * R ≤ |x - lawMean (T.tupleConv P)|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hc' := measureReal_mono (μ := T.tupleConv P) sub (measure_ne_top _ _)
    rw [measureReal_compl mS, measureReal_univ_eq_one] at hc'
    linarith
  -- counting tuples whose mean is near a point
  have count : ∀ c, ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
      (if |lawMean (T.tupleConv P) - c| < R then (1:ℝ) else 0) ≤ (4/3) * (N * q) := by
    intro c
    calc ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          (if |lawMean (T.tupleConv P) - c| < R then (1:ℝ) else 0)
        ≤ ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          (4/3) * (T.tupleConv P).real (ball c ((2 * D + 1) * R)) := by
          gcongr with P
          split_ifs with hc
          · have := cheb P c hc; linarith
          · positivity
      _ = (4/3) * W.real (ball c ((2 * D + 1) * R)) := by
          rw [T.replicate_real k n _ measurableSet_ball, ← Finset.mul_sum]; ring
      _ ≤ (4/3) * (N * q) := by gcongr; exact cov c
  -- weights
  let Φ (y : ℝ) : ℝ := if |z - y| < 3 * R then 1 else 9 * D ^ 2 * R ^ 2 / |z - y| ^ 2
  have tupleB : ∀ P : Fin n → (Fin k → Fin K),
      (T.tupleConv P).real (ball z b) ≤ β * Φ (lawMean (T.tupleConv P)) := by
    intro P
    have tb := T.tuple_ball_bound hD ha hp0 hσ hh P bpos z
    simp only [Φ]
    split_ifs with hnear
    · rw [mul_one]; exact tb.1
    · push_neg at hnear
      set y := |z - lawMean (T.tupleConv P)|
      have y0 : 0 < y := by linarith
      have hx : 0 < y / 3 := by positivity
      have far : 2 * (y / 3) + b ≤ y := by linarith
      refine (tb.2 (y / 3) hx far).trans (le_of_eq ?_)
      congr 1
      have : (D * σ k) ^ 2 = D ^ 2 * σ k ^ 2 := by rw [mul_pow]
      rw [this, R2]; field_simp; simp only [n, Nat.cast_add]; ring
  let ψ (j : ℕ) : ℝ := 16 * (1 + 9 * D ^ 2) / ((j:ℝ) + 1) ^ 2
  let I (j : ℕ) (y : ℝ) : ℝ := (if |y - (z + j * R)| < R then 1 else 0) + (if |y - (z - j * R)| < R then 1 else 0)
  have I02 : ∀ j y, 0 ≤ I j y ∧ I j y ≤ 2 := fun j y => by
    simp only [I]; constructor <;> split_ifs <;> norm_num
  have ψsum : Summable ψ :=
    (inv_sq_summable.mul_left (16 * (1 + 9 * D ^ 2))).congr fun j => by simp only [ψ]; ring
  have ψ0 : ∀ j, 0 ≤ ψ j := fun j => by positivity
  have sumI : ∀ y, Summable fun j => ψ j * I j y := fun y =>
    (ψsum.mul_right 2).of_nonneg_of_le (fun j => mul_nonneg (ψ0 j) (I02 j y).1)
      (fun j => mul_le_mul_of_nonneg_left (I02 j y).2 (ψ0 j))
  have major : ∀ y, Φ y ≤ ∑' j, ψ j * I j y := by
    intro y
    set j0 := ⌊|z - y| / R⌋₊
    have f1 : (j0 : ℝ) ≤ |z - y| / R := Nat.floor_le (by positivity)
    have f2 : |z - y| / R < j0 + 1 := Nat.lt_floor_add_one _
    have f1' : j0 * R ≤ |z - y| := by rwa [le_div_iff₀ Rpos] at f1
    have f2' : |z - y| < (j0 + 1) * R := by rwa [div_lt_iff₀ Rpos] at f2
    have Ij : 1 ≤ I j0 y := by
      simp only [I]
      rcases le_or_lt z y with hzy | hzy
      · rw [abs_of_nonpos (show z - y ≤ 0 by linarith)] at f1' f2'
        have : |y - (z + j0 * R)| < R := by rw [abs_lt]; constructor <;> linarith
        rw [if_pos this]; split_ifs <;> norm_num
      · rw [abs_of_pos (show 0 < z - y by linarith)] at f1' f2'
        have : |y - (z - j0 * R)| < R := by rw [abs_lt]; constructor <;> linarith
        rw [if_pos this]; split_ifs <;> norm_num
    have Φψ : Φ y ≤ ψ j0 := by
      simp only [Φ, ψ]
      split_ifs with hn
      · have j2 : (j0 : ℝ) + 1 ≤ 3 := by
          have : (j0 : ℝ) * R < 3 * R := lt_of_le_of_lt f1' hn
          have := lt_of_mul_lt_mul_right this Rpos.le
          have : j0 < 3 := by exact_mod_cast this
          have : (j0 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 this
          linarith
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg D, pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (j0:ℝ) + 1) j2 2]
      · push_neg at hn
        have j3 : (3:ℝ) ≤ j0 + 1 := by
          have := lt_of_le_of_lt hn f2'
          have := lt_of_mul_lt_mul_right this Rpos.le
          linarith [this]
        have j0pos : (0:ℝ) < j0 := by linarith
        have yy : (j0 * R) ^ 2 ≤ |z - y| ^ 2 := pow_le_pow_left₀ (by positivity) f1' 2
        have yp : 0 < |z - y| := lt_of_lt_of_le (by positivity) hn
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hj : ((j0:ℝ) + 1) ^ 2 ≤ 4 * (j0:ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg D, mul_le_mul_of_nonneg_left yy (sq_nonneg D), sq_nonneg R,
          mul_le_mul_of_nonneg_left hj (mul_nonneg (sq_nonneg D) (sq_nonneg R))]
    calc Φ y ≤ ψ j0 := Φψ
      _ ≤ ψ j0 * I j0 y := le_mul_of_one_le_right (ψ0 j0) Ij
      _ ≤ ∑' j, ψ j * I j y := (sumI y).le_tsum j0 (fun j _ => mul_nonneg (ψ0 j) (I02 j y).1)
  -- assemble
  rw [T.replicate_real k n _ measurableSet_ball]
  have Kp : (0:ℝ) < K := by exact_mod_cast T.K_pos
  have c3 : (0:ℝ) < ((K:ℝ) ^ (k * n))⁻¹ := by positivity
  calc ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), (T.tupleConv P).real (ball z b)
      ≤ ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          β * ∑' j, ψ j * I j (lawMean (T.tupleConv P)) := by
        gcongr with P
        exact (tupleB P).trans (mul_le_mul_of_nonneg_left (major _) β0)
    _ = β * ∑' j, ψ j * (((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
          I j (lawMean (T.tupleConv P))) := by
        have ex : ∑ P : Fin n → (Fin k → Fin K), ∑' j, ψ j * I j (lawMean (T.tupleConv P)) =
            ∑' j, ∑ P : Fin n → (Fin k → Fin K), ψ j * I j (lawMean (T.tupleConv P)) :=
          (Summable.tsum_finsetSum (fun P _ => sumI _)).symm
        calc ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
              β * ∑' j, ψ j * I j (lawMean (T.tupleConv P))
            = β * (((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
                ∑' j, ψ j * I j (lawMean (T.tupleConv P))) := by rw [← Finset.mul_sum]; ring
          _ = β * (((K:ℝ) ^ (k * n))⁻¹ * ∑' j, ∑ P : Fin n → (Fin k → Fin K),
                ψ j * I j (lawMean (T.tupleConv P))) := by rw [ex]
          _ = β * ∑' j, ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
                ψ j * I j (lawMean (T.tupleConv P)) := by rw [tsum_mul_left]
          _ = _ := by
            congr 1; apply tsum_congr; intro j; rw [← Finset.mul_sum]; ring
    _ ≤ β * ∑' j, ψ j * (2 * ((4/3) * (N * q))) := by
        have bound : ∀ j, ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
            I j (lawMean (T.tupleConv P)) ≤ 2 * ((4/3) * (N * q)) := by
          intro j
          have e : ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K), I j (lawMean (T.tupleConv P)) =
              ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
                (if |lawMean (T.tupleConv P) - (z + j * R)| < R then (1:ℝ) else 0) +
              ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
                (if |lawMean (T.tupleConv P) - (z - j * R)| < R then (1:ℝ) else 0) := by
            rw [← mul_add, ← Finset.sum_add_distrib]
          rw [e]
          have h1 := count (z + j * R)
          have h2 := count (z - j * R)
          linarith
        have nonneg : ∀ j, 0 ≤ ((K:ℝ) ^ (k * n))⁻¹ * ∑ P : Fin n → (Fin k → Fin K),
            I j (lawMean (T.tupleConv P)) := fun j =>
          mul_nonneg c3.le (Finset.sum_nonneg fun P _ => (I02 j _).1)
        apply mul_le_mul_of_nonneg_left _ β0
        exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (bound j) (ψ0 j))
          ((ψsum.mul_right (2 * ((4/3) * (N * q)))).of_nonneg_of_le
            (fun j => mul_nonneg (ψ0 j) (nonneg j)) (fun j => mul_le_mul_of_nonneg_left (bound j) (ψ0 j)))
          (ψsum.mul_right _)
    _ = β * ((8/3) * N * q * ∑' j, ψ j) := by rw [tsum_mul_right]; ring
    _ ≤ β * ((8/3) * N * q * (16 * (1 + 9 * D ^ 2) * 2)) := by
        apply mul_le_mul_of_nonneg_left _ β0
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have e : ∑' j, ψ j = 16 * (1 + 9 * D ^ 2) * ∑' j : ℕ, (1 : ℝ) / ((j:ℝ) + 1) ^ 2 := by
          rw [← tsum_mul_left]; congr 1; funext j; simp only [ψ]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left inv_sq_tsum_le (by positivity)
    _ = _ := by ring


end ScaleTree

/-- Ratio bounds for a scale sequence, with a lower bound on the root scale. -/
structure ScaleRatios (σ : ℕ → ℝ) (r₁ r₂ c₀ : ℝ) : Prop where
  pos : ∀ k, 0 < σ k
  lower : ∀ k, r₁ * σ k ≤ σ (k+1)
  upper : ∀ k, σ (k+1) ≤ r₂ * σ k
  root : c₀ ≤ σ 0

theorem ScaleRatios.block {σ : ℕ → ℝ} {r₁ r₂ c₀ : ℝ} (S : ScaleRatios σ r₁ r₂ c₀) (hr₁ : 0 ≤ r₁) (k L : ℕ) :
    r₁ ^ L * σ k ≤ σ (k + L) ∧ σ (k + L) ≤ r₂ ^ L * σ k := by
  induction L with
  | zero => simp
  | succ L ih =>
    have r₂0 : 0 ≤ r₂ := by
      have := (S.lower k).trans (S.upper k)
      by_contra h; push_neg at h
      have : r₂ * σ k < 0 := mul_neg_of_neg_of_pos h (S.pos k)
      linarith [S.pos (k+1), S.upper k]
    rw [← add_assoc]
    constructor
    · calc r₁ ^ (L+1) * σ k = r₁ * (r₁ ^ L * σ k) := by ring
        _ ≤ r₁ * σ (k + L) := mul_le_mul_of_nonneg_left ih.1 hr₁
        _ ≤ σ (k + L + 1) := S.lower _
    · calc σ (k + L + 1) ≤ r₂ * σ (k + L) := S.upper _
        _ ≤ r₂ * (r₂ ^ L * σ k) := mul_le_mul_of_nonneg_left ih.2 r₂0
        _ = r₂ ^ (L+1) * σ k := by ring

namespace ScaleTree
variable {K : ℕ} {D a p0 : ℝ} {σ : ℕ → ℝ} (T : ScaleTree K D a p0 σ)

theorem first_term (ha : 0 < a) (hp0 : 0 < p0) {h : ℕ} (hh : 0 < h) {s t : ℝ} (hs : 0 < s) :
    Real.sqrt ((h + h : ℕ) : ℝ) * t * Real.sqrt (3 / (h * p0 * (a * s) ^ 2)) =
      t / s * Real.sqrt (6 / (p0 * a ^ 2)) := by
  have hpos : (0:ℝ) < h := by exact_mod_cast hh
  rw [mul_comm (Real.sqrt _) t, mul_assoc, ← Real.sqrt_mul (by positivity)]
  have e : ((h + h : ℕ) : ℝ) * (3 / (h * p0 * (a * s) ^ 2)) = (6 / (p0 * a ^ 2)) * (s⁻¹) ^ 2 := by
    push_cast; field_simp; ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.2 hs.le), div_eq_mul_inv]
  ring

theorem second_term (hD : 0 < D) (h : ℕ) {s t : ℝ} (hs : 0 < s) :
    Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * t) ^ 2 / (16 * (D * s) ^ 2)) =
      Real.exp (-((h + h : ℕ) : ℝ) * (t / s) ^ 2 / (16 * D ^ 2)) := by
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]
  field_simp
  ring

/-- Iterated propagation along blocks of `L` levels. -/
theorem iterate_blocks (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (pos : ∀ k, 0 < σ k)
    (anti : ∀ k L, σ (k + L) ≤ σ k) {h : ℕ} (hh : 0 < h) (L : ℕ) {ρ : ℝ} (hρ : ρ < 1)
    (hA : ∀ k : ℕ, Real.exp (1/2) * (Real.sqrt ((h + h : ℕ) : ℝ) * σ (k + L) *
          Real.sqrt (3 / (h * p0 * (a * σ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * σ (k + L)) ^ 2 / (16 * (D * σ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2))) ≤ (σ (k + L) / σ k) ^ (1 - ρ)) :
    ∀ j : ℕ, ∀ z, (listConv (List.replicate (h + h) T.root)).real
      (ball z (Real.sqrt ((h + h : ℕ) : ℝ) * σ (j * L))) ≤ (σ (j * L) / σ 0) ^ (1 - ρ) := by
  haveI := T.replicate_prob (h + h)
  intro j
  induction j with
  | zero => intro z; simp only [zero_mul]; rw [div_self (pos 0).ne', Real.one_rpow]; exact measureReal_le_one
  | succ j ih =>
    intro z
    have step := T.propagate hD ha hp0 hh (j * L) L (pos _) (pos _) (anti _ _) ih z
    rw [show j * L + L = (j + 1) * L by ring] at step
    refine step.trans ?_
    have bound := hA (j * L)
    rw [show j * L + L = (j + 1) * L by ring] at bound
    have q0 : 0 ≤ (σ (j * L) / σ 0) ^ (1 - ρ) := Real.rpow_nonneg (div_nonneg (pos _).le (pos 0).le) _
    calc _ = (Real.exp (1/2) * (Real.sqrt ((h + h : ℕ) : ℝ) * σ ((j + 1) * L) *
          Real.sqrt (3 / (h * p0 * (a * σ (j * L)) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * σ ((j + 1) * L)) ^ 2 /
            (16 * (D * σ (j * L)) ^ 2))) *
          ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2)))) *
            (σ (j * L) / σ 0) ^ (1 - ρ) := by ring
      _ ≤ (σ ((j + 1) * L) / σ (j * L)) ^ (1 - ρ) * (σ (j * L) / σ 0) ^ (1 - ρ) :=
          mul_le_mul_of_nonneg_right bound q0
      _ = (σ ((j + 1) * L) / σ 0) ^ (1 - ρ) := by
          rw [← Real.mul_rpow (div_nonneg (pos _).le (pos _).le) (div_nonneg (pos _).le (pos 0).le)]
          congr 1; field_simp [(pos (j * L)).ne']

end ScaleTree

/-- **Small balls for convolution powers, uniformly over trees with given ratios.** -/
theorem scaleTree_frostman {K : ℕ} {D a p0 r₁ r₂ c₀ : ℝ} (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) (hc₀ : 0 < c₀) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 0 < C ∧ ∀ {σ : ℕ → ℝ} (T : ScaleTree K D a p0 σ), ScaleRatios σ r₁ r₂ c₀ →
      ∀ z s, 0 < s → (listConv (List.replicate n T.root)).real (ball z s) ≤ C * s ^ (1 - ρ) := by
  set N := ⌈2 * (2 * D + 1)⌉₊ + 1
  set S6 := Real.sqrt (6 / (p0 * a ^ 2))
  have S6p : 0 < S6 := Real.sqrt_pos.2 (by positivity)
  set K1 := (8/3) * (N:ℝ) * (32 * (1 + 9 * D ^ 2))
  have K1p : 0 < K1 := by positivity
  set K0 := 2 * Real.exp (1/2) * S6 * K1
  have K0p : 0 < K0 := by positivity
  have r₂0 : 0 < r₂ := hr₁.trans_le hr₁₂
  -- choice of L
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ K0 * (r₂ ^ L) ^ ρ ≤ 1 := by
    have lim : Tendsto (fun L : ℕ => K0 * (r₂ ^ L) ^ ρ) atTop (𝓝 0) := by
      have t := tendsto_pow_atTop_nhds_zero_of_lt_one r₂0.le hr₂
      have := ((Real.continuousAt_rpow_const 0 ρ (Or.inr hρ0.le)).tendsto.comp t).const_mul K0
      simpa [Real.zero_rpow hρ0.ne'] using this
    obtain ⟨L, hL⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1))
    exact ⟨L, (hL L le_rfl).2, (hL L le_rfl).1.le⟩
  set t := r₁ ^ L
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := pow_le_one₀ hr₁.le (hr₁₂.trans hr₂.le)
  -- choice of h
  set H0 := 16 * Real.sqrt 2 * D ^ 2 / (2 * t ^ 3 * S6)
  set h := ⌈H0⌉₊ + 1
  have hpos : 0 < h := Nat.succ_pos _
  have hge : H0 ≤ h := by have := Nat.le_ceil H0; push_cast [h]; linarith
  have expo : Real.sqrt 2 * Real.exp (-((h + h : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2)) ≤ t * S6 := by
    set x := ((h + h : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2)
    have xp : 0 < x := by positivity
    have ex : Real.exp (-x) ≤ x⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ xp (by linarith [Real.add_one_le_exp x])
    have e2 : -((h + h : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2) = -x := by simp only [x]; ring
    rw [e2]
    calc Real.sqrt 2 * Real.exp (-x) ≤ Real.sqrt 2 * x⁻¹ := mul_le_mul_of_nonneg_left ex (by positivity)
      _ ≤ t * S6 := by
        simp only [x]
        rw [inv_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have : H0 * (2 * t ^ 3 * S6) = 16 * Real.sqrt 2 * D ^ 2 := by
          simp only [H0]; field_simp
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hge (show (0:ℝ) ≤ 2 * t ^ 3 * S6 by positivity)]
  set n := h + h
  have npos : (0:ℝ) < n := by positivity
  have sqp : 0 < Real.sqrt n := Real.sqrt_pos.2 npos
  refine ⟨n, by omega, (Real.sqrt n * t * c₀) ^ (-(1 - ρ)), by positivity, ?_⟩
  intro σ T S z s hs
  have pos := S.pos
  have blk := S.block hr₁.le
  have anti : ∀ k L, σ (k + L) ≤ σ k := fun k L =>
    (blk k L).2.trans (mul_le_of_le_one_left (pos k).le (pow_le_one₀ r₂0.le hr₂.le))
  -- the per-block factor
  have hA : ∀ k : ℕ, Real.exp (1/2) * (Real.sqrt ((h + h : ℕ) : ℝ) * σ (k + L) *
          Real.sqrt (3 / (h * p0 * (a * σ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((h + h : ℕ) : ℝ) * σ (k + L)) ^ 2 / (16 * (D * σ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2))) ≤ (σ (k + L) / σ k) ^ (1 - ρ) := by
    intro k
    set τ := σ (k + L) / σ k
    have τlo : t ≤ τ := (le_div_iff₀ (pos k)).2 (blk k L).1
    have τhi : τ ≤ r₂ ^ L := (div_le_iff₀ (pos k)).2 (blk k L).2
    have τ0 : 0 < τ := t0.trans_le τlo
    rw [ScaleTree.first_term ha hp0 hpos (pos k), ScaleTree.second_term hD h (pos k)]
    have ex : Real.sqrt 2 * Real.exp (-((h + h : ℕ) : ℝ) * τ ^ 2 / (16 * D ^ 2)) ≤ τ * S6 := by
      refine le_trans ?_ (expo.trans (mul_le_mul_of_nonneg_right τlo S6p.le))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.2
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : t ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ t0.le τlo 2
      have : (0:ℝ) ≤ ((h + h : ℕ) : ℝ) := by positivity
      nlinarith
    have step : Real.exp (1/2) * (τ * S6 + Real.sqrt 2 * Real.exp (-((h + h : ℕ) : ℝ) * τ ^ 2 / (16 * D ^ 2))) *
        K1 ≤ K0 * τ := by
      have : Real.exp (1/2) * (τ * S6 + Real.sqrt 2 * Real.exp (-((h + h : ℕ) : ℝ) * τ ^ 2 / (16 * D ^ 2))) ≤
          Real.exp (1/2) * (2 * τ * S6) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le; linarith
      calc _ ≤ Real.exp (1/2) * (2 * τ * S6) * K1 := mul_le_mul_of_nonneg_right this K1p.le
        _ = K0 * τ := by simp only [K0]; ring
    have last : K0 * τ ≤ τ ^ (1 - ρ) := by
      rw [Real.rpow_sub τ0, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos τ0 _)]
      have : τ ^ ρ ≤ (r₂ ^ L) ^ ρ := Real.rpow_le_rpow τ0.le τhi hρ0.le
      calc K0 * τ * τ ^ ρ = τ * (K0 * τ ^ ρ) := by ring
        _ ≤ τ * (K0 * (r₂ ^ L) ^ ρ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this K0p.le) τ0.le
        _ ≤ τ * 1 := mul_le_mul_of_nonneg_left hL τ0.le
        _ = τ := mul_one τ
    exact step.trans last
  have iter := T.iterate_blocks hD ha hp0 pos anti hpos L hρ1 hA
  haveI := T.replicate_prob n
  set A := Real.sqrt n * c₀
  have Ap : 0 < A := mul_pos sqp hc₀
  have Cform : (Real.sqrt n * t * c₀) ^ (-(1 - ρ)) = (A * t) ^ (-(1 - ρ)) := by
    congr 1; simp only [A]; ring
  rw [Cform]
  have bound : ∀ x : ℝ, 0 < x → x ≤ s / (A * t) → x ^ (1 - ρ) ≤ (A * t) ^ (-(1 - ρ)) * s ^ (1 - ρ) := by
    intro x hx le
    calc x ^ (1 - ρ) ≤ (s / (A * t)) ^ (1 - ρ) := Real.rpow_le_rpow hx.le le (by linarith)
      _ = (A * t) ^ (-(1 - ρ)) * s ^ (1 - ρ) := by
        rw [Real.div_rpow hs.le (by positivity), Real.rpow_neg (by positivity), div_eq_inv_mul]
  by_cases big : Real.sqrt n * σ 0 ≤ s
  · refine measureReal_le_one.trans ?_
    refine le_trans (Real.one_rpow (1 - ρ)).ge (bound 1 one_pos ?_)
    rw [le_div_iff₀ (by positivity), one_mul]
    calc A * t ≤ A * 1 := mul_le_mul_of_nonneg_left t1 Ap.le
      _ = Real.sqrt n * c₀ := by simp [A]
      _ ≤ Real.sqrt n * σ 0 := mul_le_mul_of_nonneg_left S.root sqp.le
      _ ≤ s := big
  · push_neg at big
    have ex : ∃ j : ℕ, Real.sqrt n * σ (j * L) < s := by
      have lim : Tendsto (fun j : ℕ => Real.sqrt n * (r₂ ^ L) ^ j * σ 0) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg r₂0.le L)
          (pow_lt_one₀ r₂0.le hr₂ (by omega))).const_mul (Real.sqrt n)
        simpa using this.mul_const (σ 0)
      obtain ⟨j, hj⟩ := (lim.eventually (gt_mem_nhds hs)).exists
      refine ⟨j, lt_of_le_of_lt ?_ hj⟩
      have e := (blk 0 (j * L)).2
      rw [zero_add, mul_comm j L, pow_mul] at e
      rw [mul_comm j L, mul_assoc]; exact mul_le_mul_of_nonneg_left e sqp.le
    classical
    let j' := Nat.find ex
    have j'0 : j' ≠ 0 := by
      intro e
      have := Nat.find_spec ex
      rw [show Nat.find ex = j' from rfl, e, zero_mul] at this
      linarith
    set j := j' - 1
    have jj : j + 1 = j' := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 j'0)
    have le_s : s ≤ Real.sqrt n * σ (j * L) := by
      have := Nat.find_min ex (show j < j' by omega)
      push_neg at this; exact this
    have lt_s : Real.sqrt n * σ ((j + 1) * L) < s := by
      rw [jj]; exact Nat.find_spec ex
    have mono : (listConv (List.replicate n T.root)).real (ball z s) ≤
        (listConv (List.replicate n T.root)).real (ball z (Real.sqrt n * σ (j * L))) :=
      measureReal_mono (ball_subset_ball le_s) (measure_ne_top _ _)
    refine mono.trans ((iter j z).trans ?_)
    apply bound _ (div_pos (pos _) (pos 0))
    rw [div_le_div_iff₀ (pos 0) (by positivity)]
    have e := (blk (j * L) L).1
    rw [show j * L + L = (j + 1) * L by ring] at e
    have : Real.sqrt n * (t * σ (j * L)) < s := lt_of_le_of_lt (mul_le_mul_of_nonneg_left e sqp.le) lt_s
    have r0 : c₀ ≤ σ 0 := S.root
    calc σ (j * L) * (A * t) = Real.sqrt n * (t * σ (j * L)) * c₀ := by simp only [A]; ring
      _ ≤ s * c₀ := mul_le_mul_of_nonneg_right this.le hc₀.le
      _ ≤ s * σ 0 := mul_le_mul_of_nonneg_left r0 hs.le

/-- **Lemma B.2 with variable scales, uniform over trees with given ratios.** -/
theorem scaleTree_moment_bound {K : ℕ} {D a p0 r₁ r₂ c₀ : ℝ} (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) (hc₀ : 0 < c₀) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ p Cω : ℝ, 1 < p ∧ 1 ≤ Cω ∧ ∀ {σ : ℕ → ℝ} (T : ScaleTree K D a p0 σ), ScaleRatios σ r₁ r₂ c₀ →
      ∀ w : ℝ≥0, 1 ≤ (w:ℝ) → ∫ ξ, ‖charFun T.root ξ‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2) := by
  obtain ⟨n, hn, C, hC, ball⟩ := scaleTree_frostman (K := K) hD ha hp0 hr₁ hr₁₂ hr₂ hc₀ hρ0 hρ1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨2 * n, max 1 (8 * C), by linarith, le_max_left _ _, fun T S w hw => ?_⟩
  haveI := T.replicate_prob n
  haveI : IsProbabilityMeasure T.root := T.prob 0 _
  set W := listConv (List.replicate n T.root)
  have hall : AllProb (List.replicate n T.root) := fun μ hμ => by
    rw [List.eq_of_mem_replicate hμ]; infer_instance
  have pt : ∀ ξ : ℝ, ‖charFun T.root ξ‖ ^ ((2 * n : ℕ) : ℝ) = ‖charFun W ξ‖ ^ 2 := by
    intro ξ
    rw [Real.rpow_natCast, charFun_listConv _ hall, List.map_replicate, List.prod_replicate,
      norm_pow, ← pow_mul, mul_comm]
  have e2 : ∫ ξ, ‖charFun T.root ξ‖ ^ ((2 * n : ℕ) : ℝ) ∂gaussianReal 0 w = gaussEnergy w W := by
    unfold gaussEnergy; congr 1; funext ξ; exact pt ξ
  push_cast at e2
  rw [e2]
  have hb : ∀ᵐ z ∂W, ∀ r : ℝ, 0 < r → W (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ (1 - ρ)) :=
    ae_of_all _ fun z r hr => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top W _)]
      exact ENNReal.ofReal_le_ofReal (ball T S z r hr)
  have := gaussEnergy_le_of_ball W hC.le (by linarith) hb w (by linarith)
  rw [measureReal_univ_eq_one, mul_one] at this
  refine this.trans ?_
  apply mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Takagi
