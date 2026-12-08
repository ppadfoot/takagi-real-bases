import Takagi.SlopeMoments
import Takagi.DigitTrees
import Takagi.SliceProjection

/-! # Slope moments with rare bad depths

Lemma D.2 of the preprint, scalar case with a restriction. A tree of laws
whose nodes have diameter `D r^k` carries spread `a r^k` only at its *good*
nodes. If a set of digit paths of positive probability meets bad nodes with
small frequency, uniformly after a fixed depth, then the normalized restriction
of the law to these paths has Fourier moments.

Instead of counting failure patterns, the proof weights tuples of nodes by
`θ^{#failures}` along a residue class of depths: one step of `L` levels gains a
factor `A` at good tuples and loses nothing at failed ones, so with `θ = A` the
weighted ball masses decay like `(2A)^j`. Only Mathlib is used. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open MeasureTheory ProbabilityTheory Complex Set Filter Metric
open scoped ENNReal NNReal Topology

/-! ### Convolutions with some spread factors -/

theorem norm_charFun_listConv_le_countP {D a p0 : ℝ} (hD : 0 < D) (ha : 0 ≤ a)
    (g : Measure ℝ → Bool) :
    ∀ l : List (Measure ℝ), AllProb l → (∀ ν ∈ l, g ν = true → Node ν D a p0) →
      ∀ u : ℝ, |u| ≤ 1 / (2 * D) →
      ‖charFun (listConv l) u‖ ≤ Real.exp (-((l.countP g : ℕ) * (p0 * a ^ 2 / 6)) * u ^ 2)
  | [], _, _, u, _ => by simp [listConv, charFun_apply_real]
  | ν :: l, hp, h, u, hu => by
    haveI := hp ν (List.mem_cons_self ..)
    have hl : AllProb l := fun μ hμ => hp μ (List.mem_cons_of_mem _ hμ)
    have hg : ∀ μ ∈ l, g μ = true → Node μ D a p0 := fun μ hμ => h μ (List.mem_cons_of_mem _ hμ)
    haveI := listConv_prob l hl
    simp only [listConv]
    rw [charFun_conv, norm_mul]
    have rest := norm_charFun_listConv_le_countP hD ha g l hl hg u hu
    by_cases hν : g ν = true
    · have node := h ν (List.mem_cons_self ..) hν
      obtain ⟨m, hm⟩ := node.center
      have q := norm_sq_charFun_le ν hD hm ha node.spread hu
      have one : ‖charFun ν u‖ ≤ Real.exp (-(p0 * a ^ 2 / 6) * u ^ 2) := by
        have e : Real.exp (-(p0 * a ^ 2 / 6) * u ^ 2) ^ 2 = Real.exp (-(p0 * a ^ 2 * u ^ 2 / 3)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have := Real.add_one_le_exp (-(p0 * a ^ 2 * u ^ 2 / 3))
        apply pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (two_ne_zero) |>.1
        rw [e]; linarith
      have cnt : (ν :: l).countP g = l.countP g + 1 := by simp [List.countP_cons, hν]
      rw [cnt]
      calc ‖charFun ν u‖ * ‖charFun (listConv l) u‖
          ≤ Real.exp (-(p0 * a ^ 2 / 6) * u ^ 2) *
              Real.exp (-((l.countP g : ℕ) * (p0 * a ^ 2 / 6)) * u ^ 2) :=
            mul_le_mul one rest (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring
    · have cnt : (ν :: l).countP g = l.countP g := by simp [List.countP_cons, hν]
      rw [cnt]
      calc ‖charFun ν u‖ * ‖charFun (listConv l) u‖ ≤ 1 * ‖charFun (listConv l) u‖ :=
            mul_le_mul_of_nonneg_right (norm_charFun_le_one u) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact rest

/-- Small balls for a convolution in which some factors are spread laws. -/
theorem listConv_ball_le_countP {D a p0 : ℝ} (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0)
    (g : Measure ℝ → Bool) (l : List (Measure ℝ)) (hp : AllProb l)
    (hl : ∀ ν ∈ l, g ν = true → Node ν D a p0) {c : ℕ} (hc : 0 < c) (hcl : c ≤ l.countP g)
    (z : ℝ) {b : ℝ} (hb : 0 < b) :
    haveI := listConv_prob l hp
    (listConv l).real (ball z b) ≤
      Real.exp (1/2) * (b * Real.sqrt (3 / (c * p0 * a ^ 2)) +
        Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * D ^ 2))) := by
  haveI := listConv_prob l hp
  set N := gaussianReal 0 ⟨b⁻¹ ^ 2, by positivity⟩
  set κ := (c:ℝ) * (p0 * a ^ 2 / 6)
  have κp : 0 < κ := by positivity
  have vpos : (0:ℝ) < (⟨b⁻¹ ^ 2, by positivity⟩ : ℝ≥0) := by simp; positivity
  have hk : 0 < 1 + 2 * κ * (⟨b⁻¹ ^ 2, by positivity⟩ : ℝ≥0) := by positivity
  have mS : MeasurableSet {u : ℝ | 1 / (2 * D) ≤ |u|} := measurableSet_le measurable_const (by fun_prop)
  refine (measure_ball_le_charFun _ z hb).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have pt : ∀ u, ‖charFun (listConv l) u‖ ≤ Real.exp (-κ * u ^ 2) +
      {u : ℝ | 1 / (2 * D) ≤ |u|}.indicator 1 u := by
    intro u
    by_cases h : 1 / (2 * D) ≤ |u|
    · rw [indicator_of_mem (show u ∈ {u : ℝ | 1 / (2 * D) ≤ |u|} from h), Pi.one_apply]
      exact (norm_charFun_le_one u).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [indicator_of_not_mem (show u ∉ {u : ℝ | 1 / (2 * D) ≤ |u|} from h), add_zero]
      refine (norm_charFun_listConv_le_countP hD ha.le g l hp hl u (le_of_not_le h)).trans ?_
      apply Real.exp_le_exp.2
      have : (c:ℝ) ≤ (l.countP g : ℕ) := by exact_mod_cast hcl
      have : 0 ≤ p0 * a ^ 2 / 6 * u ^ 2 := by positivity
      simp only [κ]; nlinarith
  have i1 := integrable_exp_neg_mul_sq_gaussianReal vpos.ne' hk
  have i2 : Integrable ({u : ℝ | 1 / (2 * D) ≤ |u|}.indicator (1 : ℝ → ℝ)) N :=
    (integrable_const 1).indicator mS
  calc ∫ u, ‖charFun (listConv l) u‖ ∂N
      ≤ ∫ u, (Real.exp (-κ * u ^ 2) + {u : ℝ | 1 / (2 * D) ≤ |u|}.indicator 1 u) ∂N :=
        integral_mono (integrable_of_norm_le (measurable_charFun.norm.aestronglyMeasurable) 1
          fun u => by rw [norm_norm]; exact norm_charFun_le_one u) (i1.add i2) pt
    _ = (1 + 2 * κ * (⟨b⁻¹ ^ 2, by positivity⟩ : ℝ≥0)) ^ (-(1/2 : ℝ)) +
          N.real {u | 1 / (2 * D) ≤ |u|} := by
        rw [integral_add i1 i2, integral_exp_neg_mul_sq_gaussianReal vpos.ne' hk,
          integral_indicator_one mS]; rfl
    _ ≤ _ := by
        apply add_le_add
        · set v : ℝ := ((⟨b⁻¹ ^ 2, by positivity⟩ : ℝ≥0) : ℝ)
          have hv : v = b⁻¹ ^ 2 := rfl
          have y0 : 0 < 2 * κ * v := by positivity
          refine (Real.rpow_le_rpow_of_nonpos y0 (by linarith) (by norm_num)).trans (le_of_eq ?_)
          have e : (2 * κ * v)⁻¹ = b ^ 2 * (3 / (c * p0 * a ^ 2)) := by
            simp only [κ, hv]; field_simp; ring
          rw [Real.rpow_neg y0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, e,
            Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
        · refine (gaussianReal_tail_le vpos (by positivity)).trans (le_of_eq ?_)
          congr 2; simp only [NNReal.coe_mk]; field_simp; ring

/-- A list with `h₁ + h₂` marked entries splits into an initial and a final part
with at least `h₁` and `h₂` marked entries. -/
theorem exists_split_countP {α : Type*} (g : α → Bool) :
    ∀ (l : List α) (h₁ h₂ : ℕ), h₁ + h₂ ≤ l.countP g →
      ∃ t, h₁ ≤ (l.take t).countP g ∧ h₂ ≤ (l.drop t).countP g
  | l, 0, h₂, hl => ⟨0, by simp, by simpa using hl⟩
  | [], h₁+1, h₂, hl => by simp at hl
  | x :: l, h₁+1, h₂, hl => by
    by_cases hx : g x = true
    · have : h₁ + h₂ ≤ l.countP g := by simp [List.countP_cons, hx] at hl; omega
      obtain ⟨t, h1, h2⟩ := exists_split_countP g l h₁ h₂ this
      exact ⟨t+1, by simp [List.countP_cons, hx]; omega, by simpa using h2⟩
    · have : h₁ + 1 + h₂ ≤ l.countP g := by simpa [List.countP_cons, hx] using hl
      obtain ⟨t, h1, h2⟩ := exists_split_countP g l (h₁+1) h₂ this
      exact ⟨t+1, by simpa [List.countP_cons, hx] using h1, by simpa using h2⟩

/-- Convolution with a further probability does not increase the largest ball mass. -/
theorem conv_ball_le_of_left (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {β b : ℝ} (hβ : 0 ≤ β) (hμ : ∀ z, μ.real (ball z b) ≤ β) (z : ℝ) :
    (μ.conv ν).real (ball z b) ≤ β := by
  have mB : MeasurableSet {w : ℝ × ℝ | w.1 + w.2 ∈ ball z b} :=
    measurableSet_ball.preimage (by fun_prop)
  have hconv : (μ.conv ν) (ball z b) = (μ.prod ν) {w : ℝ × ℝ | w.1 + w.2 ∈ ball z b} := by
    unfold Measure.conv; rw [Measure.map_apply (by fun_prop) measurableSet_ball]; rfl
  have hβμ : ∀ c, μ (ball (z - c) b) ≤ ENNReal.ofReal β := fun c => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal (hμ _)
  rw [measureReal_def, hconv, Measure.prod_apply_symm mB]
  apply ENNReal.toReal_le_of_le_ofReal hβ
  calc ∫⁻ c, μ ((fun a => (a, c)) ⁻¹' {w : ℝ × ℝ | w.1 + w.2 ∈ ball z b}) ∂ν
      ≤ ∫⁻ _c, ENNReal.ofReal β ∂ν := lintegral_mono fun c => by
        refine (measure_mono fun a ha => ?_).trans (hβμ c)
        simp only [mem_preimage, mem_setOf_eq, mem_ball, Real.dist_eq] at ha ⊢
        rwa [show a - (z - c) = a + c - z by ring]
    _ = ENNReal.ofReal β := by simp

theorem conv_apply_eq_lintegral' (μ ν : Measure ℝ) [SFinite ν] {S : Set ℝ} (hS : MeasurableSet S) :
    (μ.conv ν) S = ∫⁻ x, ν ((x + ·) ⁻¹' S) ∂μ := by
  rw [← lintegral_indicator_one hS, Measure.lintegral_conv (measurable_one.indicator hS)]
  congr 1; funext x
  rw [← lintegral_indicator_one (measurable_const_add x hS)]
  rfl

/-! ### Trees of laws without spread -/

/-- A tree of probability laws with `K` branches: each node is the equal-weight
average of its children and has diameter `D r^k` at level `k`. -/
structure DTree (K : ℕ) (D r : ℝ) where
  K_pos : 0 < K
  node : (k : ℕ) → (Fin k → Fin K) → Measure ℝ
  prob : ∀ k f, IsProbabilityMeasure (node k f)
  center : ∀ k f, ∃ m, ∀ᵐ x ∂node k f, |x - m| ≤ D * r ^ k
  branch : ∀ k f, node k f = (K:ℝ≥0∞)⁻¹ • ∑ j : Fin K, node (k+1) (Fin.snoc f j)

namespace DTree
variable {K : ℕ} {D r : ℝ} (T : DTree K D r)

instance (k : ℕ) (f : Fin k → Fin K) : IsProbabilityMeasure (T.node k f) := T.prob k f

/-- Convolution of the laws at a tuple of nodes. -/
def tupleConv {n k : ℕ} (P : Fin n → (Fin k → Fin K)) : Measure ℝ :=
  listConv (List.ofFn fun i => T.node k (P i))

theorem tupleConv_allProb {n k : ℕ} (P : Fin n → (Fin k → Fin K)) :
    AllProb (List.ofFn fun i => T.node k (P i)) := by
  intro μ hμ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hμ
  infer_instance

instance {n k : ℕ} (P : Fin n → (Fin k → Fin K)) : IsProbabilityMeasure (T.tupleConv P) :=
  listConv_prob _ (T.tupleConv_allProb P)

/-- One level of refinement of a tuple convolution. -/
theorem tupleConv_refine : ∀ (n : ℕ) {k : ℕ} (P : Fin n → (Fin k → Fin K)) (S : Set ℝ),
    MeasurableSet S → T.tupleConv P S =
      ((K:ℝ≥0∞) ^ n)⁻¹ * ∑ J : Fin n → Fin K, T.tupleConv (fun i => Fin.snoc (P i) (J i)) S
  | 0, k, P, S, hS => by simp [tupleConv]
  | n+1, k, P, S, hS => by
    have tail : ∀ x : ℝ, T.tupleConv (fun i : Fin n => P i.succ) ((x + ·) ⁻¹' S) =
        ((K:ℝ≥0∞) ^ n)⁻¹ * ∑ J : Fin n → Fin K,
          T.tupleConv (fun i => Fin.snoc (P i.succ) (J i)) ((x + ·) ⁻¹' S) :=
      fun x => tupleConv_refine n _ _ (measurable_const_add x hS)
    have split : ∀ (Q : Fin (n+1) → (Fin k → Fin K)) (S : Set ℝ), MeasurableSet S →
        T.tupleConv Q S = ∫⁻ x, T.tupleConv (fun i : Fin n => Q i.succ) ((x + ·) ⁻¹' S) ∂T.node k (Q 0) := by
      intro Q S hS
      haveI : IsProbabilityMeasure (listConv (List.ofFn fun i : Fin n => T.node k (Q i.succ))) :=
        listConv_prob _ (T.tupleConv_allProb _)
      simp only [tupleConv, List.ofFn_succ, listConv]
      exact conv_apply_eq_lintegral' _ _ hS
    have split' : ∀ (Q : Fin (n+1) → (Fin (k+1) → Fin K)) (S : Set ℝ), MeasurableSet S →
        T.tupleConv Q S = ∫⁻ x, T.tupleConv (fun i : Fin n => Q i.succ) ((x + ·) ⁻¹' S) ∂T.node (k+1) (Q 0) := by
      intro Q S hS
      haveI : IsProbabilityMeasure (listConv (List.ofFn fun i : Fin n => T.node (k+1) (Q i.succ))) :=
        listConv_prob _ (T.tupleConv_allProb _)
      simp only [tupleConv, List.ofFn_succ, listConv]
      exact conv_apply_eq_lintegral' _ _ hS
    have meas : ∀ (Q : Fin n → (Fin (k+1) → Fin K)),
        Measurable fun x : ℝ => T.tupleConv Q ((x + ·) ⁻¹' S) :=
      fun Q => measurable_measure_prodMk_left (s := {w : ℝ × ℝ | w.1 + w.2 ∈ S}) (measurable_add hS)
    rw [split P S hS]
    simp_rw [tail]
    rw [T.branch k (P 0), lintegral_smul_measure, lintegral_finset_sum_measure]
    simp_rw [lintegral_const_mul _ (Finset.measurable_sum _ fun Q _ => meas _),
      lintegral_finset_sum _ (fun Q _ => meas _)]
    -- reorganize the double sum over the first digit and the remaining digits
    have e : ∀ (j : Fin K) (J : Fin n → Fin K),
        ∫⁻ x, T.tupleConv (fun i => Fin.snoc (P i.succ) (J i)) ((x + ·) ⁻¹' S)
          ∂T.node (k+1) (Fin.snoc (P 0) j) =
        T.tupleConv (fun i => Fin.snoc (P i) ((Fin.cons j J : Fin (n+1) → Fin K) i)) S := by
      intro j J
      rw [split' _ S hS]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [e]
    simp_rw [← Finset.mul_sum]
    rw [smul_eq_mul, ← mul_assoc, ← ENNReal.mul_inv (by simp) (by simp), ← pow_succ']
    congr 1
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin K)).sum_comp, Fintype.sum_prod_type]
    rfl


/-- Restriction of a prefix to a shorter level. -/
def pre {k m : ℕ} (h : k ≤ m) (p : Fin m → Fin K) : Fin k → Fin K := fun j => p (Fin.castLE h j)

theorem sum_snoc_tuple {n k : ℕ} {M : Type*} [AddCommMonoid M]
    (g : (Fin n → (Fin (k+1) → Fin K)) → M) :
    ∑ P' : Fin n → (Fin (k+1) → Fin K), g P' =
      ∑ P : Fin n → (Fin k → Fin K), ∑ J : Fin n → Fin K, g (fun i => Fin.snoc (P i) (J i)) := by
  rw [← (Equiv.piCongrRight (fun _ : Fin n => Fin.snocEquiv (fun _ : Fin (k+1) => Fin K))).sum_comp,
    ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin K) (fun _ => Fin k → Fin K)).symm.sum_comp,
    Fintype.sum_prod_type_right]
  rfl

/-- Weighted average of tuple convolutions at level `k`, as a measure. -/
def wmeas {n : ℕ} (k : ℕ) (w : (Fin n → (Fin k → Fin K)) → ℝ) : Measure ℝ :=
  ∑ P : Fin n → (Fin k → Fin K), ENNReal.ofReal (((K:ℝ) ^ (k * n))⁻¹ * w P) • T.tupleConv P

instance {n k : ℕ} (w : (Fin n → (Fin k → Fin K)) → ℝ) : IsFiniteMeasure (T.wmeas k w) :=
  ⟨by
    rw [wmeas, Measure.coe_finset_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 (fun P _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

theorem wmeas_real {n k : ℕ} (w : (Fin n → (Fin k → Fin K)) → ℝ) (hw : ∀ P, 0 ≤ w P) (S : Set ℝ) :
    (T.wmeas k w).real S = ((K:ℝ) ^ (k * n))⁻¹ * ∑ P, w P * (T.tupleConv P).real S := by
  have Kp : (0:ℝ) < K := by exact_mod_cast T.K_pos
  rw [measureReal_def, wmeas, Measure.coe_finset_sum, Finset.sum_apply,
    ENNReal.toReal_sum (fun P _ => by simp [ENNReal.mul_eq_top]), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro P _
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
    have := hw P; positivity), measureReal_def]
  ring

theorem wmeas_mono {n k : ℕ} {w w' : (Fin n → (Fin k → Fin K)) → ℝ} (hw : ∀ P, w P ≤ w' P) :
    T.wmeas k w ≤ T.wmeas k w' := by
  refine Measure.le_iff'.2 fun S => ?_
  rw [wmeas, wmeas, Measure.coe_finset_sum, Measure.coe_finset_sum, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_le_sum; intro P _
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_right'
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hw P) (by
    have : (0:ℝ) ≤ K := Nat.cast_nonneg K; positivity))

theorem wmeas_add {n k : ℕ} (w w' : (Fin n → (Fin k → Fin K)) → ℝ) (hw : ∀ P, 0 ≤ w P)
    (hw' : ∀ P, 0 ≤ w' P) : T.wmeas k (w + w') = T.wmeas k w + T.wmeas k w' := by
  unfold wmeas
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro P _
  rw [← add_smul, ← ENNReal.ofReal_add (by have := hw P; have : (0:ℝ) ≤ K := Nat.cast_nonneg K; positivity)
    (by have := hw' P; have : (0:ℝ) ≤ K := Nat.cast_nonneg K; positivity)]
  simp only [Pi.add_apply, mul_add]

theorem wmeas_smul {n k : ℕ} (c : ℝ) (hc : 0 ≤ c) (w : (Fin n → (Fin k → Fin K)) → ℝ)
    (hw : ∀ P, 0 ≤ w P) : T.wmeas k (c • w) = ENNReal.ofReal c • T.wmeas k w := by
  unfold wmeas
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro P _
  rw [smul_smul, ← ENNReal.ofReal_mul hc]
  simp only [Pi.smul_apply, smul_eq_mul]; ring_nf

theorem wmeas_one_univ {n k : ℕ} : T.wmeas k (fun _ : Fin n → (Fin k → Fin K) => (1:ℝ)) univ = 1 := by
  have Kp : (0:ℝ) < K := by exact_mod_cast T.K_pos
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    T.wmeas_real _ (fun _ => zero_le_one)]
  simp only [one_mul, measureReal_univ_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [← pow_mul]; push_cast
  rw [mul_comm k n, inv_mul_cancel₀ (by positivity)]; simp

/-- One level of refinement of a weighted average. -/
theorem wmeas_succ {n k : ℕ} (w : (Fin n → (Fin k → Fin K)) → ℝ) (hw : ∀ P, 0 ≤ w P) :
    T.wmeas k w = T.wmeas (k+1) (fun P' => w (fun i => Fin.init (P' i))) := by
  have Kp : (0:ℝ) < K := by exact_mod_cast T.K_pos
  ext S hS
  have e1 := T.wmeas_real w hw S
  have e2 := T.wmeas_real (k := k+1) (fun P' => w (fun i => Fin.init (P' i))) (fun _ => hw _) S
  rw [← ENNReal.ofReal_toReal (measure_ne_top (T.wmeas k w) S),
    ← ENNReal.ofReal_toReal (measure_ne_top (T.wmeas (k+1) _) S), ← measureReal_def, ← measureReal_def,
    e1, e2, sum_snoc_tuple]
  congr 1
  simp only [Fin.init_snoc]
  have ref : ∀ P : Fin n → (Fin k → Fin K), (T.tupleConv P).real S =
      ((K:ℝ) ^ n)⁻¹ * ∑ J : Fin n → Fin K, (T.tupleConv (fun i => Fin.snoc (P i) (J i))).real S := by
    intro P
    rw [measureReal_def, T.tupleConv_refine n P S hS, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun J _ => measure_ne_top _ _)]
    simp [measureReal_def]
  simp_rw [ref, ← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro P _
  rw [show (k + 1) * n = k * n + n by ring, pow_add]
  field_simp

/-- Refinement of a weighted average across any number of levels. -/
theorem wmeas_refine {n k : ℕ} (w : (Fin n → (Fin k → Fin K)) → ℝ) (hw : ∀ P, 0 ≤ w P) (L : ℕ) :
    T.wmeas k w = T.wmeas (k+L) (fun P' => w (fun i => pre (Nat.le_add_right k L) (P' i))) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [ih, T.wmeas_succ _ (fun _ => hw _)]
    rfl

/-! ### Tuples with many spread nodes -/

/-- Marking of spread laws at a given scale. -/
def gnode (D' a' p0 : ℝ) (ν : Measure ℝ) : Bool := @decide (Node ν D' a' p0) (Classical.dec _)

theorem node_of_gnode {D' a' p0 : ℝ} {ν : Measure ℝ} (h : gnode D' a' p0 ν = true) : Node ν D' a' p0 :=
  @of_decide_eq_true _ (Classical.dec _) h

/-- The number of spread nodes in a tuple at level `k`. -/
def tgood (a p0 : ℝ) {n k : ℕ} (P : Fin n → (Fin k → Fin K)) : ℕ :=
  (List.ofFn fun i => T.node k (P i)).countP (gnode (D * r ^ k) (a * r ^ k) p0)

theorem countP_ofFn {α : Type*} (g : α → Bool) : ∀ {n : ℕ} (f : Fin n → α),
    (List.ofFn f).countP g = ∑ i, if g (f i) then 1 else 0
  | 0, f => by simp
  | n+1, f => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn g (fun i => f i.succ), Fin.sum_univ_succ]
    split_ifs <;> simp <;> ring

open Classical in
/-- Spread nodes are counted. -/
theorem card_good_le_tgood {a p0 : ℝ} (good : ∀ k, (Fin k → Fin K) → Prop)
    (hgood : ∀ k p, good k p → Spread (T.node k p) (a * r ^ k) p0) {n k : ℕ}
    (P : Fin n → (Fin k → Fin K)) :
    (Finset.univ.filter (fun i => good k (P i))).card ≤ T.tgood a p0 P := by
  rw [tgood, countP_ofFn, Finset.card_filter]
  apply Finset.sum_le_sum; intro i _
  by_cases hg : good k (P i)
  · have : gnode (D * r ^ k) (a * r ^ k) p0 (T.node k (P i)) = true := by
      unfold gnode
      exact @decide_eq_true _ (Classical.dec _) ⟨T.prob k _, T.center k _, hgood k _ hg⟩
    simp [hg, this]
  · simp [hg]

/-- Small balls of a tuple convolution with at least `2h` spread nodes, with
decay away from its mean. -/
theorem tuple_ball_bound_count {a p0 : ℝ} (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (hr : 0 < r)
    {h k n : ℕ} (hh : 0 < h) (P : Fin n → (Fin k → Fin K)) (hP : h + h ≤ T.tgood a p0 P)
    {b : ℝ} (hb : 0 < b) (z : ℝ) :
    (T.tupleConv P).real (ball z b) ≤
        Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * r ^ k) ^ 2))) ∧
    ∀ x : ℝ, 0 < x → 2 * x + b ≤ |z - lawMean (T.tupleConv P)| →
      (T.tupleConv P).real (ball z b) ≤
        Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * r ^ k) ^ 2))) *
        ((n : ℝ) * (D * r ^ k) ^ 2 / x ^ 2) := by
  set β := Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * r ^ k) ^ 2)))
  set g := gnode (D * r ^ k) (a * r ^ k) p0
  set l := List.ofFn fun i => T.node k (P i)
  obtain ⟨t, h1, h2⟩ := exists_split_countP g l h h hP
  set l1 := l.take t
  set l2 := l.drop t
  have all : AllProb l := T.tupleConv_allProb P
  have all1 : AllProb l1 := fun ν hν => all ν (List.mem_of_mem_take hν)
  have all2 : AllProb l2 := fun ν hν => all ν (List.mem_of_mem_drop hν)
  have nodes : ∀ ν ∈ l, g ν = true → Node ν (D * r ^ k) (a * r ^ k) p0 := fun ν _ hν => node_of_gnode hν
  have nodes1 : ∀ ν ∈ l1, g ν = true → Node ν (D * r ^ k) (a * r ^ k) p0 :=
    fun ν hν => nodes ν (List.mem_of_mem_take hν)
  have nodes2 : ∀ ν ∈ l2, g ν = true → Node ν (D * r ^ k) (a * r ^ k) p0 :=
    fun ν hν => nodes ν (List.mem_of_mem_drop hν)
  have centers : ∀ ν ∈ l, IsProbabilityMeasure ν ∧ ∃ m, ∀ᵐ x ∂ν, |x - m| ≤ D * r ^ k := by
    intro ν hν
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hν
    exact ⟨T.prob k _, T.center k _⟩
  have Dk : 0 ≤ D * r ^ k := by positivity
  obtain ⟨hp1, ⟨C1, hC1⟩, hV1⟩ := listConv_facts Dk l1 (fun ν hν => centers ν (List.mem_of_mem_take hν))
  obtain ⟨hp2, ⟨C2, hC2⟩, hV2⟩ := listConv_facts Dk l2 (fun ν hν => centers ν (List.mem_of_mem_drop hν))
  haveI := hp1; haveI := hp2
  have β1 : ∀ z', (listConv l1).real (ball z' b) ≤ β := fun z' =>
    listConv_ball_le_countP (by positivity) (by positivity) hp0 g l1 all1 nodes1 hh h1 z' hb
  have β2 : ∀ z', (listConv l2).real (ball z' b) ≤ β := fun z' =>
    listConv_ball_le_countP (by positivity) (by positivity) hp0 g l2 all2 nodes2 hh h2 z' hb
  have hconv : T.tupleConv P = (listConv l1).conv (listConv l2) := by
    unfold tupleConv
    rw [← listConv_append l1 l2 all1 all2, List.take_append_drop]
  have sp := conv_ball_split (listConv l1) (listConv l2) hC1 hC2 (by positivity) β1 β2 z
  rw [hconv]
  refine ⟨sp.1, fun x hx far => ?_⟩
  rw [lawMean_conv hC1 hC2] at far
  refine (sp.2 x hx far).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply div_le_div_of_nonneg_right _ (by positivity)
  have len : (l1.length : ℝ) + l2.length = n := by
    have := congrArg List.length (List.take_append_drop t l)
    rw [List.length_append, List.length_ofFn] at this
    exact_mod_cast this
  have : (D * r ^ k) ^ 2 * (l1.length + l2.length) = n * (D * r ^ k) ^ 2 := by rw [len]; ring
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Weighted propagation of small-ball bounds across `L` levels, for weights
supported on tuples with at least `2h` spread nodes. -/
theorem wpropagate {a p0 : ℝ} (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (k L : ℕ) (w : (Fin n → (Fin k → Fin K)) → ℝ)
    (hw0 : ∀ P, 0 ≤ w P) (hwg : ∀ P, w P ≠ 0 → h + h ≤ T.tgood a p0 P) {q : ℝ}
    (hq : ∀ z, (T.wmeas k w).real (ball z (Real.sqrt (n : ℝ) * r ^ k)) ≤ q) (z : ℝ) :
    (T.wmeas k w).real (ball z (Real.sqrt (n : ℝ) * r ^ (k + L))) ≤
      Real.exp (1/2) * (Real.sqrt (n : ℝ) * r ^ (k + L) * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt (n : ℝ) * r ^ (k + L)) ^ 2 / (16 * (D * r ^ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2)) * q) := by
  set W := T.wmeas k w
  set R := Real.sqrt (n : ℝ) * r ^ k
  set b := Real.sqrt (n : ℝ) * r ^ (k + L)
  set β := Real.exp (1/2) * (b * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-b ^ 2 / (16 * (D * r ^ k) ^ 2)))
  set N := ⌈2 * (2 * D + 1)⌉₊ + 1
  set c0 := ((K:ℝ) ^ (k * n))⁻¹
  have Kp : (0:ℝ) < K := by exact_mod_cast T.K_pos
  have c0p : 0 < c0 := by positivity
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have Rpos : 0 < R := by positivity
  have bpos : 0 < b := by positivity
  have bR : b ≤ R := by
    simp only [b, R, pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0.le hr1))
      (by positivity)
  have R2 : R ^ 2 = n * r ^ (2 * k) := by
    simp only [R]; rw [mul_pow, Real.sq_sqrt npos.le, ← pow_mul, mul_comm k 2]
  have β0 : 0 ≤ β := by positivity
  have q0 : 0 ≤ q := measureReal_nonneg.trans (hq 0)
  have Wreal : ∀ S, W.real S = c0 * ∑ P, w P * (T.tupleConv P).real S := fun S => T.wmeas_real w hw0 S
  -- covering
  have cov : ∀ c, W.real (ball c ((2 * D + 1) * R)) ≤ N * q := by
    intro c
    have := SpreadTree.ball_le_cover W Rpos hq c (ρ := (2 * D + 1) * R) (by positivity)
    rwa [show 2 * ((2 * D + 1) * R) / R = 2 * (2 * D + 1) by field_simp; ring] at this
  -- per tuple facts
  have Dk : 0 ≤ D * r ^ k := by positivity
  have facts : ∀ P : Fin n → (Fin k → Fin K), (∃ C, ∀ᵐ x ∂T.tupleConv P, |x| ≤ C) ∧
      lawVar (T.tupleConv P) ≤ n * (D * r ^ k) ^ 2 := by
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
      have : (D * r ^ k) ^ 2 = D ^ 2 * r ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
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
  -- counting weighted tuples whose mean is near a point
  have count : ∀ c, c0 * ∑ P : Fin n → (Fin k → Fin K),
      w P * (if |lawMean (T.tupleConv P) - c| < R then (1:ℝ) else 0) ≤ (4/3) * (N * q) := by
    intro c
    calc c0 * ∑ P : Fin n → (Fin k → Fin K),
          w P * (if |lawMean (T.tupleConv P) - c| < R then (1:ℝ) else 0)
        ≤ c0 * ∑ P : Fin n → (Fin k → Fin K),
          w P * ((4/3) * (T.tupleConv P).real (ball c ((2 * D + 1) * R))) := by
          gcongr with P
          · exact hw0 P
          split_ifs with hc
          · have := cheb P c hc; linarith
          · positivity
      _ = (4/3) * W.real (ball c ((2 * D + 1) * R)) := by
          rw [Wreal, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro P _; ring
      _ ≤ (4/3) * (N * q) := by gcongr; exact cov c
  -- weights
  let Φ (y : ℝ) : ℝ := if |z - y| < 3 * R then 1 else 9 * D ^ 2 * R ^ 2 / |z - y| ^ 2
  have tupleB : ∀ P : Fin n → (Fin k → Fin K),
      w P * (T.tupleConv P).real (ball z b) ≤ w P * (β * Φ (lawMean (T.tupleConv P))) := by
    intro P
    by_cases hP : w P = 0
    · simp [hP]
    apply mul_le_mul_of_nonneg_left _ (hw0 P)
    have tb := T.tuple_ball_bound_count hD ha hp0 hr0 hh P (hwg P hP) bpos z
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
      have : (D * r ^ k) ^ 2 = D ^ 2 * r ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
      rw [this, R2]; field_simp; ring
  let ψ (j : ℕ) : ℝ := 16 * (1 + 9 * D ^ 2) / ((j:ℝ) + 1) ^ 2
  let I (j : ℕ) (y : ℝ) : ℝ := (if |y - (z + j * R)| < R then 1 else 0) + (if |y - (z - j * R)| < R then 1 else 0)
  have I02 : ∀ j y, 0 ≤ I j y ∧ I j y ≤ 2 := fun j y => by
    simp only [I]; constructor <;> split_ifs <;> norm_num
  have ψsum : Summable ψ :=
    (SpreadTree.inv_sq_summable.mul_left (16 * (1 + 9 * D ^ 2))).congr fun j => by simp only [ψ]; ring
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
  rw [Wreal]
  have sw : ∀ P : Fin n → (Fin k → Fin K),
      Summable fun j => ψ j * (w P * I j (lawMean (T.tupleConv P))) :=
    fun P => ((sumI (lawMean (T.tupleConv P))).mul_left (w P)).congr fun j => by ring
  calc c0 * ∑ P : Fin n → (Fin k → Fin K), w P * (T.tupleConv P).real (ball z b)
      ≤ c0 * ∑ P : Fin n → (Fin k → Fin K),
          β * ∑' j, ψ j * (w P * I j (lawMean (T.tupleConv P))) := by
        apply mul_le_mul_of_nonneg_left _ c0p.le
        apply Finset.sum_le_sum; intro P _
        refine (tupleB P).trans ?_
        have m := major (lawMean (T.tupleConv P))
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m β0) (hw0 P)
        refine this.trans (le_of_eq ?_)
        rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
        congr 1; funext j; ring
    _ = β * ∑' j, ψ j * (c0 * ∑ P : Fin n → (Fin k → Fin K),
          w P * I j (lawMean (T.tupleConv P))) := by
        have ex : ∑ P : Fin n → (Fin k → Fin K), ∑' j, ψ j * (w P * I j (lawMean (T.tupleConv P))) =
            ∑' j, ∑ P : Fin n → (Fin k → Fin K), ψ j * (w P * I j (lawMean (T.tupleConv P))) :=
          (Summable.tsum_finsetSum (fun P _ => sw P)).symm
        have each : ∀ j, ψ j * (c0 * ∑ P : Fin n → (Fin k → Fin K), w P * I j (lawMean (T.tupleConv P))) =
            c0 * ∑ P : Fin n → (Fin k → Fin K), ψ j * (w P * I j (lawMean (T.tupleConv P))) := by
          intro j
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro P _; ring
        rw [← Finset.mul_sum, ex]
        simp_rw [each]
        rw [tsum_mul_left]; ring
    _ ≤ β * ∑' j, ψ j * (2 * ((4/3) * (N * q))) := by
        have bound : ∀ j, c0 * ∑ P : Fin n → (Fin k → Fin K),
            w P * I j (lawMean (T.tupleConv P)) ≤ 2 * ((4/3) * (N * q)) := by
          intro j
          have e : c0 * ∑ P : Fin n → (Fin k → Fin K), w P * I j (lawMean (T.tupleConv P)) =
              c0 * ∑ P : Fin n → (Fin k → Fin K),
                w P * (if |lawMean (T.tupleConv P) - (z + j * R)| < R then (1:ℝ) else 0) +
              c0 * ∑ P : Fin n → (Fin k → Fin K),
                w P * (if |lawMean (T.tupleConv P) - (z - j * R)| < R then (1:ℝ) else 0) := by
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1; apply Finset.sum_congr rfl; intro P _; simp only [I]; ring
          rw [e]
          have h1 := count (z + j * R)
          have h2 := count (z - j * R)
          linarith
        have nonneg : ∀ j, 0 ≤ c0 * ∑ P : Fin n → (Fin k → Fin K),
            w P * I j (lawMean (T.tupleConv P)) := fun j =>
          mul_nonneg c0p.le (Finset.sum_nonneg fun P _ => mul_nonneg (hw0 P) (I02 j _).1)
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
        exact mul_le_mul_of_nonneg_left SpreadTree.inv_sq_tsum_le (by positivity)
    _ = _ := by ring

/-! ### Iteration along a residue class of depths -/

/-- Truncation (or extension by zeros) of a prefix to length `l`. -/
def cut {m : ℕ} (l : ℕ) (p : Fin m → Fin K) : Fin l → Fin K :=
  fun j => if h : (j:ℕ) < m then p ⟨j, h⟩ else ⟨0, T.K_pos⟩

theorem cut_pre {k m : ℕ} (hkm : k ≤ m) (l : ℕ) (hl : l ≤ k) (p : Fin m → Fin K) :
    T.cut l (pre hkm p) = T.cut l p := by
  funext j
  have hj : (j:ℕ) < k := lt_of_lt_of_le j.2 hl
  simp [cut, pre, hj, lt_of_lt_of_le hj hkm]

theorem cut_self {m : ℕ} (p : Fin m → Fin K) : T.cut m p = p := by
  funext j; simp [cut]

theorem wmeas_refine_le {n k m : ℕ} (hkm : k ≤ m) (w : (Fin n → (Fin k → Fin K)) → ℝ)
    (hw : ∀ P, 0 ≤ w P) : T.wmeas k w = T.wmeas m (fun P' => w (fun i => pre hkm (P' i))) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact T.wmeas_refine w hw L

/-- A tuple fails at level `l` if fewer than `2h` of its nodes there are spread. -/
def failAt (a p0 : ℝ) (h l : ℕ) {n m : ℕ} (P : Fin n → (Fin m → Fin K)) : Prop :=
  T.tgood a p0 (fun i => T.cut l (P i)) < h + h

open Classical in
/-- The weight `θ^{#failures}` at the levels `a, a+L, …, a+(i-1)L`. -/
def wt (a p0 θ : ℝ) (h b L i : ℕ) {n m : ℕ} (P : Fin n → (Fin m → Fin K)) : ℝ :=
  θ ^ ((Finset.range i).filter (fun t => T.failAt a p0 h (b + L * t) P)).card

theorem wt_nonneg {a p0 θ : ℝ} (hθ : 0 ≤ θ) (h b L i : ℕ) {n m : ℕ} (P : Fin n → (Fin m → Fin K)) :
    0 ≤ T.wt a p0 θ h b L i P := pow_nonneg hθ _

theorem failAt_pre {a p0 : ℝ} {h l k m n : ℕ} (hkm : k ≤ m) (hl : l ≤ k) (P : Fin n → (Fin m → Fin K)) :
    T.failAt a p0 h l (fun i => pre hkm (P i)) ↔ T.failAt a p0 h l P := by
  simp only [failAt, T.cut_pre hkm l hl]

theorem wt_pre {a p0 θ : ℝ} {h b L i k m n : ℕ} (hkm : k ≤ m) (hk : b + L * i ≤ k)
    (P : Fin n → (Fin m → Fin K)) :
    T.wt a p0 θ h b L i (fun j => pre hkm (P j)) = T.wt a p0 θ h b L i P := by
  classical
  unfold wt
  congr 2
  apply Finset.filter_congr; intro t ht
  have : b + L * t ≤ k := le_trans (by have := Finset.mem_range.1 ht; nlinarith) hk
  exact T.failAt_pre hkm this P

open Classical in
theorem wt_succ {a p0 θ : ℝ} {h b L i n : ℕ} (P : Fin n → (Fin (b + L * (i+1)) → Fin K)) :
    T.wt a p0 θ h b L (i+1) P =
      T.wt a p0 θ h b L i (fun j => pre (show b + L * i ≤ b + L * (i+1) by nlinarith) (P j)) *
        (if T.failAt a p0 h (b + L * i) (fun j => pre (show b + L * i ≤ b + L * (i+1) by nlinarith) (P j))
          then θ else 1) := by
  classical
  rw [T.wt_pre _ le_rfl, T.failAt_pre _ le_rfl]
  unfold wt
  rw [Finset.range_succ, Finset.filter_insert]
  split_ifs with hf
  · rw [Finset.card_insert_of_not_mem (by simp), pow_succ]
  · rw [mul_one]

/-- Iteration of the weighted propagation along one residue class. -/
theorem iterate_weighted {a p0 A : ℝ} (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (b L : ℕ)
    (hA : ∀ k : ℕ, Real.exp (1/2) * (Real.sqrt (n : ℝ) * r ^ (k + L) *
          Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt (n : ℝ) * r ^ (k + L)) ^ 2 / (16 * (D * r ^ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2))) ≤ A) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    ∀ i : ℕ, ∀ z, (T.wmeas (b + L * i) (fun P : Fin n → (Fin (b + L * i) → Fin K) =>
      T.wt a p0 A h b L i P)).real (ball z (Real.sqrt (n : ℝ) * r ^ (b + L * i))) ≤ (2 * A) ^ i := by
  intro i
  induction i with
  | zero =>
    intro z
    have e : (fun P : Fin n → (Fin (b + L * 0) → Fin K) => T.wt a p0 A h b L 0 P) = fun _ => 1 := by
      funext P; simp [wt]
    rw [e, pow_zero]
    refine (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans (le_of_eq ?_)
    rw [measureReal_def, T.wmeas_one_univ]; rfl
  | succ i ih =>
    classical
    intro z
    set k := b + L * i
    have hk : k ≤ b + L * (i+1) := by simp only [k]; nlinarith
    set u := fun P : Fin n → (Fin k → Fin K) => T.wt a p0 A h b L i P
    have u0 : ∀ P, 0 ≤ u P := fun P => T.wt_nonneg hA0 _ _ _ _ P
    set g := fun P : Fin n → (Fin k → Fin K) => if T.failAt a p0 h k P then A else 1
    have g0 : ∀ P, 0 ≤ g P := fun P => by simp only [g]; split_ifs <;> linarith
    -- refine the weight to the coarser level
    have e1 : (fun P : Fin n → (Fin (b + L * (i+1)) → Fin K) => T.wt a p0 A h b L (i+1) P) =
        fun P' => (fun P => u P * g P) (fun j => pre hk (P' j)) := by
      funext P'; exact T.wt_succ P'
    rw [e1, ← T.wmeas_refine_le hk _ (fun P => mul_nonneg (u0 P) (g0 P))]
    -- split into tuples that do not fail and tuples that fail
    set ug := fun P : Fin n → (Fin k → Fin K) => if T.failAt a p0 h k P then 0 else u P
    set uf := fun P : Fin n → (Fin k → Fin K) => if T.failAt a p0 h k P then u P else 0
    have ug0 : ∀ P, 0 ≤ ug P := fun P => by simp only [ug]; split_ifs; exacts [le_rfl, u0 P]
    have uf0 : ∀ P, 0 ≤ uf P := fun P => by simp only [uf]; split_ifs; exacts [u0 P, le_rfl]
    have split : (fun P => u P * g P) = ug + A • uf := by
      funext P; simp only [g, ug, uf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rw [split, T.wmeas_add ug (A • uf) ug0 (fun P => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hA0 (uf0 P)), T.wmeas_smul A hA0 uf uf0]
    have rad : Real.sqrt (n : ℝ) * r ^ (b + L * (i+1)) = Real.sqrt (n : ℝ) * r ^ (k + L) := by
      congr 2; simp only [k]; ring
    rw [rad, measureReal_add_apply (measure_ne_top _ _) (by
      rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hA0]
    have le_u : ∀ {w : (Fin n → (Fin k → Fin K)) → ℝ}, (∀ P, w P ≤ u P) → ∀ S,
        (T.wmeas k w).real S ≤ (T.wmeas k u).real S := fun hw S =>
      ENNReal.toReal_mono (measure_ne_top _ S) (Measure.le_iff'.1 (T.wmeas_mono hw) S)
    -- tuples that do not fail
    have good_part : (T.wmeas k ug).real (ball z (Real.sqrt (n : ℝ) * r ^ (k + L))) ≤ A * (2 * A) ^ i := by
      have hq : ∀ z', (T.wmeas k ug).real (ball z' (Real.sqrt (n : ℝ) * r ^ k)) ≤ (2 * A) ^ i := by
        intro z'
        refine le_trans (le_u (fun P => ?_) _) (ih z')
        simp only [ug]; split_ifs; exacts [u0 P, le_rfl]
      have hwg : ∀ P, ug P ≠ 0 → h + h ≤ T.tgood a p0 P := by
        intro P hP
        simp only [ug] at hP
        split_ifs at hP with hf
        · exact absurd rfl hP
        · simpa [failAt, T.cut_self] using hf
      have prop := T.wpropagate hD ha hp0 hr0 hr1 hh hn k L ug ug0 hwg hq z
      refine prop.trans ?_
      have := mul_le_mul_of_nonneg_right (hA k) (pow_nonneg (by linarith : (0:ℝ) ≤ 2 * A) i)
      refine le_trans (le_of_eq ?_) this
      ring
    -- tuples that fail lose nothing
    have fail_part : (T.wmeas k uf).real (ball z (Real.sqrt (n : ℝ) * r ^ (k + L))) ≤ (2 * A) ^ i := by
      refine le_trans (le_u (fun P => ?_) _) ?_
      · simp only [uf]; split_ifs; exacts [le_rfl, u0 P]
      refine le_trans (measureReal_mono (ball_subset_ball ?_) (measure_ne_top _ _)) (ih z)
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [pow_add]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0.le hr1)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left fail_part hA0]

open Classical in
/-- Counting failures: if every component of a tuple of `4h` prefixes has at most
`ε m` bad levels below `m`, then some residue class modulo `L` carries at most
`2 ε m / L` failed levels among its first `j` members. -/
theorem exists_residue_few_failures {a p0 ε : ℝ} (good : ∀ k, (Fin k → Fin K) → Prop)
    (hgood : ∀ k p, good k p → Spread (T.node k p) (a * r ^ k) p0) {h : ℕ} (hh : 0 < h)
    {L : ℕ} (hL : 0 < L) (j : ℕ) (P : Fin (4 * h) → (Fin (L * (j+1)) → Fin K))
    (few : ∀ i, (((Finset.range (L * (j+1))).filter (fun l => ¬ good l (T.cut l (P i)))).card : ℝ) ≤
      ε * (L * (j+1) : ℕ)) :
    ∃ b ∈ Finset.range L, (((Finset.range j).filter
      (fun t => T.failAt a p0 h (b + L * t) P)).card : ℝ) ≤ 2 * ε * (j+1) := by
  set Fl := (Finset.range (L * (j+1))).filter (fun l => T.failAt a p0 h l P)
  -- bad pairs
  have bad_at : ∀ l ∈ Fl, h + h <
      (Finset.univ.filter (fun i : Fin (4 * h) => ¬ good l (T.cut l (P i)))).card := by
    intro l hl
    have hf := (Finset.mem_filter.1 hl).2
    have cg := T.card_good_le_tgood good hgood (fun i => T.cut l (P i))
    have split : (Finset.univ.filter (fun i : Fin (4 * h) => good l (T.cut l (P i)))).card +
        (Finset.univ.filter (fun i : Fin (4 * h) => ¬ good l (T.cut l (P i)))).card = 4 * h := by
      rw [Finset.filter_card_add_filter_neg_card_eq_card]; simp
    unfold failAt at hf
    omega
  -- double counting
  have dc : ∑ l ∈ Finset.range (L * (j+1)),
      (Finset.univ.filter (fun i : Fin (4 * h) => ¬ good l (T.cut l (P i)))).card =
      ∑ i : Fin (4 * h), ((Finset.range (L * (j+1))).filter (fun l => ¬ good l (T.cut l (P i)))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have tot : ((∑ i : Fin (4 * h), ((Finset.range (L * (j+1))).filter
      (fun l => ¬ good l (T.cut l (P i)))).card : ℕ) : ℝ) ≤ (4 * h : ℕ) * (ε * (L * (j+1) : ℕ)) := by
    push_cast
    calc ∑ i : Fin (4 * h), (((Finset.range (L * (j+1))).filter
          (fun l => ¬ good l (T.cut l (P i)))).card : ℝ)
        ≤ ∑ _i : Fin (4 * h), ε * ((L * (j+1) : ℕ) : ℝ) := Finset.sum_le_sum fun i _ => few i
      _ = _ := by simp
  have lower : Fl.card * (h + h + 1) ≤ ∑ l ∈ Finset.range (L * (j+1)),
      (Finset.univ.filter (fun i : Fin (4 * h) => ¬ good l (T.cut l (P i)))).card := by
    calc Fl.card * (h + h + 1) = ∑ _l ∈ Fl, (h + h + 1) := by simp
      _ ≤ ∑ l ∈ Fl, (Finset.univ.filter (fun i : Fin (4 * h) => ¬ good l (T.cut l (P i)))).card :=
          Finset.sum_le_sum fun l hl => bad_at l hl
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have εm : 0 ≤ ε * ((L * (j+1) : ℕ) : ℝ) :=
    le_trans (Nat.cast_nonneg _) (few ⟨0, by omega⟩)
  have Fcard : (Fl.card : ℝ) ≤ 2 * ε * (L * (j+1) : ℕ) := by
    have e : ((Fl.card * (h + h + 1) : ℕ) : ℝ) ≤ (4 * h : ℕ) * (ε * (L * (j+1) : ℕ)) := by
      rw [dc] at lower; exact (Nat.cast_le.2 lower).trans tot
    push_cast at e εm ⊢
    have hpos : (0:ℝ) < h := by exact_mod_cast hh
    nlinarith
  -- residues
  have inj : Set.InjOn (fun p : ℕ × ℕ => p.1 + L * p.2) ↑((Finset.range L ×ˢ Finset.range j).filter
      (fun p => T.failAt a p0 h (p.1 + L * p.2) P)) := by
    intro p hp p' hp' e
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at hp hp'
    simp only at e
    have h1 : (p.1 + L * p.2) % L = p.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]
    have h2 : (p'.1 + L * p'.2) % L = p'.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp'.1.1]
    have a1 : p.1 = p'.1 := by rw [← h1, ← h2, e]
    have a2 : p.2 = p'.2 := by
      have : L * p.2 = L * p'.2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hL this
    exact Prod.ext a1 a2
  have sum_le : ∑ b ∈ Finset.range L,
      ((Finset.range j).filter (fun t => T.failAt a p0 h (b + L * t) P)).card ≤ Fl.card := by
    have e : ∑ b ∈ Finset.range L, ((Finset.range j).filter (fun t => T.failAt a p0 h (b + L * t) P)).card =
        ((Finset.range L ×ˢ Finset.range j).filter (fun p => T.failAt a p0 h (p.1 + L * p.2) P)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      simp only [Finset.card_filter]
    rw [e]
    apply Finset.card_le_card_of_injOn (fun p => p.1 + L * p.2) _ inj
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Fl, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp.2⟩
    have : L * (p.2 + 1) ≤ L * j := Nat.mul_le_mul_left L hp.1.2
    nlinarith [hp.1.1]
  apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hL.ne')
  calc ∑ b ∈ Finset.range L, (((Finset.range j).filter (fun t => T.failAt a p0 h (b + L * t) P)).card : ℝ)
      ≤ Fl.card := by exact_mod_cast sum_le
    _ ≤ 2 * ε * (L * (j+1) : ℕ) := Fcard
    _ = ∑ _b ∈ Finset.range L, 2 * ε * ((j:ℝ) + 1) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

open Classical in
/-- Weighted ball masses of tuples whose components have few bad levels. -/
theorem few_bad_bound {a p0 A ε : ℝ} (hD : 0 < D) (ha : 0 < a) (hp0 : 0 < p0) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (good : ∀ k, (Fin k → Fin K) → Prop)
    (hgood : ∀ k p, good k p → Spread (T.node k p) (a * r ^ k) p0) {h : ℕ} (hh : 0 < h)
    {L : ℕ} (hL : 0 < L)
    (hA : ∀ k : ℕ, Real.exp (1/2) * (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (k + L) *
          Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (k + L)) ^ 2 / (16 * (D * r ^ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2))) ≤ A)
    (hA0 : 0 < A) (hA1 : A ≤ 1) (j : ℕ) (z : ℝ) :
    (T.wmeas (L * (j+1)) (fun P : Fin (4 * h) → (Fin (L * (j+1)) → Fin K) =>
        if ∀ i, (((Finset.range (L * (j+1))).filter (fun l => ¬ good l (T.cut l (P i)))).card : ℝ) ≤
          ε * (L * (j+1) : ℕ) then 1 else 0)).real
      (ball z (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (L * j))) ≤
    (A ^ ⌊2 * ε * (j+1)⌋₊)⁻¹ * (L * ((⌈2 * (r ^ L)⁻¹⌉₊ + 1 : ℕ) * (2 * A) ^ j)) := by
  set M := ⌊2 * ε * (j+1)⌋₊
  set ind := fun P : Fin (4 * h) → (Fin (L * (j+1)) → Fin K) =>
    if ∀ i, (((Finset.range (L * (j+1))).filter (fun l => ¬ good l (T.cut l (P i)))).card : ℝ) ≤
      ε * (L * (j+1) : ℕ) then (1:ℝ) else 0
  set wb := fun (b : ℕ) (P : Fin (4 * h) → (Fin (L * (j+1)) → Fin K)) => T.wt a p0 A h b L j P
  have AM : 0 < A ^ M := pow_pos hA0 M
  have ind0 : ∀ P, 0 ≤ ind P := fun P => by simp only [ind]; split_ifs <;> norm_num
  have wb0 : ∀ b P, 0 ≤ wb b P := fun b P => T.wt_nonneg hA0.le _ _ _ _ P
  -- the pointwise weight inequality
  have point : ∀ P, ind P ≤ (A ^ M)⁻¹ * ∑ b ∈ Finset.range L, wb b P := by
    intro P
    simp only [ind]
    split_ifs with hP
    · obtain ⟨b, hb, hfew⟩ := T.exists_residue_few_failures good hgood hh hL j P hP
      have cM : ((Finset.range j).filter (fun t => T.failAt a p0 h (b + L * t) P)).card ≤ M :=
        Nat.le_floor hfew
      have wle : A ^ M ≤ wb b P := pow_le_pow_of_le_one hA0.le hA1 cM
      have single : wb b P ≤ ∑ b ∈ Finset.range L, wb b P :=
        Finset.single_le_sum (fun b _ => wb0 b P) hb
      rw [le_inv_mul_iff₀ AM, mul_one]
      exact wle.trans single
    · exact mul_nonneg (inv_nonneg.2 AM.le) (Finset.sum_nonneg fun b _ => wb0 b P)
  -- the bound for one residue
  have one : ∀ b ∈ Finset.range L,
      (T.wmeas (L * (j+1)) (wb b)).real (ball z (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (L * j))) ≤
        (⌈2 * (r ^ L)⁻¹⌉₊ + 1 : ℕ) * (2 * A) ^ j := by
    intro b hb
    have hbL : b < L := Finset.mem_range.1 hb
    have hk : b + L * j ≤ L * (j+1) := by nlinarith
    have e : (wb b) = fun P' => (fun P : Fin (4 * h) → (Fin (b + L * j) → Fin K) => T.wt a p0 A h b L j P)
        (fun i => pre hk (P' i)) := by
      funext P'; exact (T.wt_pre hk le_rfl P').symm
    rw [e, ← T.wmeas_refine_le hk _ (fun P => T.wt_nonneg hA0.le _ _ _ _ P)]
    have it := T.iterate_weighted hD ha hp0 hr0 hr1 hh (by positivity) b L hA hA0.le hA1 j
    have npos : (0:ℝ) < ((4 * h : ℕ) : ℝ) := by exact_mod_cast (show 0 < 4 * h by omega)
    have Rpos : 0 < Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (b + L * j) := by positivity
    have cov := SpreadTree.ball_le_cover _ Rpos it z (ρ := Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (L * j))
      (by positivity)
    refine cov.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) j))
    have ratio : 2 * (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (L * j)) /
        (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (b + L * j)) = 2 * (r ^ b)⁻¹ := by
      have s0 : Real.sqrt ((4 * h : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 npos).ne'
      have r1 : r ^ b ≠ 0 := (pow_pos hr0 b).ne'
      have r2 : r ^ (L * j) ≠ 0 := (pow_pos hr0 _).ne'
      rw [pow_add]; field_simp; ring
    rw [ratio]
    have : 2 * (r ^ b)⁻¹ ≤ 2 * (r ^ L)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact inv_anti₀ (pow_pos hr0 _) (pow_le_pow_of_le_one hr0.le hr1 hbL.le)
    exact_mod_cast Nat.add_le_add_right (Nat.ceil_mono this) 1
  -- assemble
  have c0p : (0:ℝ) ≤ ((K:ℝ) ^ (L * (j+1) * (4 * h)))⁻¹ := by positivity
  rw [T.wmeas_real ind ind0]
  calc ((K:ℝ) ^ (L * (j+1) * (4 * h)))⁻¹ * ∑ P, ind P * (T.tupleConv P).real
        (ball z (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (L * j)))
      ≤ ((K:ℝ) ^ (L * (j+1) * (4 * h)))⁻¹ * ∑ P, ((A ^ M)⁻¹ * ∑ b ∈ Finset.range L, wb b P) *
          (T.tupleConv P).real (ball z (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (L * j))) := by
        apply mul_le_mul_of_nonneg_left _ c0p
        exact Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_right (point P) measureReal_nonneg
    _ = (A ^ M)⁻¹ * ∑ b ∈ Finset.range L,
          (T.wmeas (L * (j+1)) (wb b)).real (ball z (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (L * j))) := by
        simp_rw [T.wmeas_real (wb _) (wb0 _)]
        set X := fun P : Fin (4 * h) → (Fin (L * (j+1)) → Fin K) =>
          (T.tupleConv P).real (ball z (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (L * j)))
        set c0 := ((K:ℝ) ^ (L * (j+1) * (4 * h)))⁻¹
        have l : ∀ P, ((A ^ M)⁻¹ * ∑ b ∈ Finset.range L, wb b P) * X P =
            ∑ b ∈ Finset.range L, (A ^ M)⁻¹ * (wb b P * X P) := by
          intro P; rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; ring
        rw [Finset.sum_congr rfl (fun P _ => l P), Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro P _
        ring
    _ ≤ (A ^ M)⁻¹ * ∑ _b ∈ Finset.range L, ((⌈2 * (r ^ L)⁻¹⌉₊ + 1 : ℕ) * (2 * A) ^ j) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum one) (inv_nonneg.2 AM.le)
    _ = _ := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end DTree

/-! ### Restricted laws of digit expansions -/

section Digits
variable {K : ℕ} [NeZero K]

theorem digitNode_prob (f : (ℕ → Fin K) → ℝ) (mf : Measurable f) (k : ℕ) (u : Fin k → Fin K) :
    IsProbabilityMeasure (digitNode f k u) := ⟨by
  have Kne : (K:ℝ≥0∞) ≠ 0 := by simp [NeZero.ne K]
  have Kt : (K:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  rw [digitNode_apply mf k u MeasurableSet.univ, preimage_univ, univ_inter, digitLaw_cyl]
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ Kne) (ENNReal.pow_ne_top Kt)⟩

theorem digitNode_ae_of_cyl (f : (ℕ → Fin K) → ℝ) (mf : Measurable f) (k : ℕ) (u : Fin k → Fin K)
    (Q : ℝ → Prop) (hQ : MeasurableSet {x | Q x}) (h : ∀ v ∈ digitCyl k u, Q (f v)) :
    ∀ᵐ x ∂digitNode f k u, Q x := by
  have Kne : (K:ℝ≥0∞) ≠ 0 := by simp [NeZero.ne K]
  rw [digitNode, Measure.ae_smul_measure_iff (pow_ne_zero _ Kne), ae_map_iff mf.aemeasurable hQ]
  exact (ae_restrict_mem (measurableSet_digitCyl k u)).mono fun v hv => h v hv

theorem digitNode_branch (f : (ℕ → Fin K) → ℝ) (mf : Measurable f) (k : ℕ) (u : Fin k → Fin K) :
    digitNode f k u = (K:ℝ≥0∞)⁻¹ • ∑ j : Fin K, digitNode f (k+1) (Fin.snoc u j) := by
  have Kne : (K:ℝ≥0∞) ≠ 0 := by simp [NeZero.ne K]
  have Kt : (K:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have mc := measurableSet_digitCyl (K := K)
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

/-- The tree of conditional laws of a function of the digits. -/
def digitDTree (f : (ℕ → Fin K) → ℝ) (mf : Measurable f) {D r : ℝ}
    (diam : ∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → |f v - f w| ≤ D * r ^ k) : DTree K D r where
  K_pos := NeZero.pos K
  node := digitNode f
  prob := digitNode_prob f mf
  center := fun k u => by
    let pt : ℕ → Fin K := fun i => if h : i < k then u ⟨i, h⟩ else 0
    refine ⟨f pt, digitNode_ae_of_cyl f mf k u _ (measurableSet_le (by fun_prop) measurable_const) ?_⟩
    intro v hv
    apply diam k v pt
    intro i hi
    rw [hv ⟨i, hi⟩]; simp [pt, hi]
  branch := digitNode_branch f mf

/-- The prefixes at level `m` of a set of digit paths. -/
noncomputable def prefixes (F : Set (ℕ → Fin K)) (m : ℕ) : Finset (Fin m → Fin K) := by
  classical
  exact Finset.univ.filter (fun p => (digitCyl m p ∩ F).Nonempty)

theorem restrict_map_le (f : (ℕ → Fin K) → ℝ) (mf : Measurable f) (F : Set (ℕ → Fin K))
    (hF : MeasurableSet F) (m : ℕ) :
    ((digitLaw K).restrict F).map f ≤ ((K:ℝ≥0∞) ^ m)⁻¹ • ∑ p ∈ prefixes F m, digitNode f m p := by
  classical
  have Kne : (K:ℝ≥0∞) ≠ 0 := by simp [NeZero.ne K]
  have Kt : (K:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.map_apply mf hS, Measure.restrict_apply (mf hS), Measure.smul_apply, Measure.coe_finset_sum,
    Finset.sum_apply, smul_eq_mul]
  have cover : f ⁻¹' S ∩ F ⊆ ⋃ p ∈ prefixes F m, f ⁻¹' S ∩ digitCyl m p := by
    intro v hv
    let p : Fin m → Fin K := fun i => v i
    refine mem_iUnion₂.2 ⟨p, ?_, hv.1, fun i => rfl⟩
    simp only [prefixes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, fun i => rfl, hv.2⟩
  refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [digitNode_apply mf m p hS, ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ Kne)
    (ENNReal.pow_ne_top Kt), one_mul]

end Digits

namespace DTree
variable {K : ℕ} {D r : ℝ} (T : DTree K D r)

open Classical in
/-- Convolution powers of a law dominated by an average of nodes over a set of prefixes. -/
theorem replicate_le_tuples (ω : Measure ℝ) [IsProbabilityMeasure ω] {m : ℕ} (A : Finset (Fin m → Fin K))
    (c : ℝ≥0∞) (hω : ω ≤ c • ∑ p ∈ A, T.node m p) :
    ∀ n : ℕ, ∀ S : Set ℝ, MeasurableSet S → listConv (List.replicate n ω) S ≤
      c ^ n * ∑ P : Fin n → (Fin m → Fin K), (if ∀ i, P i ∈ A then 1 else 0) * T.tupleConv P S
  | 0, S, hS => by simp [tupleConv, listConv]
  | n+1, S, hS => by
    haveI : IsProbabilityMeasure (listConv (List.replicate n ω)) := by
      apply listConv_prob; intro μ hμ; rw [List.eq_of_mem_replicate hμ]; infer_instance
    simp only [List.replicate_succ, listConv]
    rw [conv_apply_eq_lintegral' _ _ hS]
    have meas : ∀ P : Fin n → (Fin m → Fin K), Measurable fun x : ℝ => T.tupleConv P ((x + ·) ⁻¹' S) :=
      fun P => measurable_measure_prodMk_left (s := {w : ℝ × ℝ | w.1 + w.2 ∈ S}) (measurable_add hS)
    have measR : Measurable fun x : ℝ => c ^ n * ∑ P : Fin n → (Fin m → Fin K),
        (if ∀ i, P i ∈ A then 1 else 0) * T.tupleConv P ((x + ·) ⁻¹' S) :=
      measurable_const.mul (Finset.measurable_sum _ fun P _ => measurable_const.mul (meas P))
    calc ∫⁻ x, listConv (List.replicate n ω) ((x + ·) ⁻¹' S) ∂ω
        ≤ ∫⁻ x, c ^ n * ∑ P : Fin n → (Fin m → Fin K),
            (if ∀ i, P i ∈ A then 1 else 0) * T.tupleConv P ((x + ·) ⁻¹' S) ∂ω :=
          lintegral_mono fun x => replicate_le_tuples ω A c hω n _ (measurable_const_add x hS)
      _ ≤ ∫⁻ x, c ^ n * ∑ P : Fin n → (Fin m → Fin K),
            (if ∀ i, P i ∈ A then 1 else 0) * T.tupleConv P ((x + ·) ⁻¹' S) ∂(c • ∑ p ∈ A, T.node m p) :=
          lintegral_mono' hω le_rfl
      _ = c ^ (n+1) * ∑ P : Fin (n+1) → (Fin m → Fin K),
            (if ∀ i, P i ∈ A then 1 else 0) * T.tupleConv P S := by
          rw [lintegral_smul_measure, lintegral_finset_sum_measure]
          simp_rw [lintegral_const_mul _ (Finset.measurable_sum _ fun P _ => measurable_const.mul (meas P)),
            lintegral_finset_sum _ (fun P _ => measurable_const.mul (meas P)),
            lintegral_const_mul _ (meas _)]
          have e : ∀ (p : Fin m → Fin K) (P : Fin n → (Fin m → Fin K)),
              ∫⁻ x, T.tupleConv P ((x + ·) ⁻¹' S) ∂T.node m p = T.tupleConv (Fin.cons p P) S := by
            intro p P
            haveI : IsProbabilityMeasure (listConv (List.ofFn fun i : Fin n => T.node m (P i))) :=
              listConv_prob _ (T.tupleConv_allProb _)
            simp only [tupleConv, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, listConv]
            exact (conv_apply_eq_lintegral' _ _ hS).symm
          simp_rw [e]
          rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin m → Fin K)).sum_comp, Fintype.sum_prod_type,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∈ A)]
          have zero : ∑ p ∈ Finset.univ.filter (fun p => p ∉ A), ∑ P : Fin n → (Fin m → Fin K),
              (if ∀ i, (Fin.consEquiv (fun _ : Fin (n+1) => Fin m → Fin K) (p, P)) i ∈ A then (1:ℝ≥0∞) else 0) *
                T.tupleConv ((Fin.consEquiv (fun _ : Fin (n+1) => Fin m → Fin K)) (p, P)) S = 0 := by
            apply Finset.sum_eq_zero; intro p hp
            apply Finset.sum_eq_zero; intro P _
            have : ¬ ∀ i, (Fin.consEquiv (fun _ : Fin (n+1) => Fin m → Fin K) (p, P)) i ∈ A := fun h =>
              (Finset.mem_filter.1 hp).2 (by simpa using h 0)
            rw [if_neg this, zero_mul]
          rw [zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, smul_eq_mul, pow_succ,
            mul_comm (c ^ n) c, mul_assoc]
          congr 1
          rw [← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl; intro p hp
          apply Finset.sum_congr rfl; intro P _
          have iff : (∀ i, (Fin.consEquiv (fun _ : Fin (n+1) => Fin m → Fin K) (p, P)) i ∈ A) ↔
              ∀ i, P i ∈ A := by
            constructor
            · intro h i; simpa using h i.succ
            · intro h i
              refine Fin.cases ?_ (fun i => ?_) i
              · simpa using hp
              · simpa using h i
          rw [if_congr iff rfl rfl]
          rfl

end DTree

section Restricted
variable {K : ℕ} [NeZero K]

/-- The normalized restriction of the law of `f` to a set of paths. -/
def restrictedLaw (f : (ℕ → Fin K) → ℝ) (F : Set (ℕ → Fin K)) : Measure ℝ :=
  (digitLaw K F)⁻¹ • ((digitLaw K).restrict F).map f

theorem restrictedLaw_prob (f : (ℕ → Fin K) → ℝ) (mf : Measurable f) (F : Set (ℕ → Fin K))
    (hF : MeasurableSet F) (pos : digitLaw K F ≠ 0) : IsProbabilityMeasure (restrictedLaw f F) := ⟨by
  rw [restrictedLaw, Measure.smul_apply, Measure.map_apply mf MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel pos (measure_ne_top _ _)⟩

open Classical in
/-- Convolution powers of the restricted law are dominated by weighted tuple averages
over tuples whose components have few bad levels. -/
theorem restricted_replicate_le (f : (ℕ → Fin K) → ℝ) (mf : Measurable f) {D r : ℝ}
    (diam : ∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → |f v - f w| ≤ D * r ^ k)
    (F : Set (ℕ → Fin K)) (hF : MeasurableSet F) (pos : digitLaw K F ≠ 0)
    (good : ∀ k, (Fin k → Fin K) → Prop) {ε : ℝ} {M0 : ℕ}
    (hM0 : ∀ u ∈ F, ∀ m ≥ M0, (((Finset.range m).filter (fun l => ¬ good l (fun i => u i))).card : ℝ) ≤ ε * m)
    {m : ℕ} (hm : M0 ≤ m) (n : ℕ) (S : Set ℝ) (hS : MeasurableSet S) :
    haveI := restrictedLaw_prob f mf F hF pos
    haveI := listConv_prob (List.replicate n (restrictedLaw f F)) (fun μ hμ => by
      rw [List.eq_of_mem_replicate hμ]; infer_instance)
    (listConv (List.replicate n (restrictedLaw f F))).real S ≤
      ((digitLaw K F).toReal)⁻¹ ^ n * ((digitDTree f mf diam).wmeas m (fun P : Fin n → (Fin m → Fin K) =>
        if ∀ i, (((Finset.range m).filter (fun l => ¬ good l ((digitDTree f mf diam).cut l (P i)))).card : ℝ) ≤
          ε * (m : ℕ) then 1 else 0)).real S := by
  haveI := restrictedLaw_prob f mf F hF pos
  haveI := listConv_prob (List.replicate n (restrictedLaw f F)) (fun μ hμ => by
      rw [List.eq_of_mem_replicate hμ]; infer_instance)
  set T := digitDTree f mf diam
  set A := prefixes F m
  set ind := fun P : Fin n → (Fin m → Fin K) =>
    if ∀ i, (((Finset.range m).filter (fun l => ¬ good l (T.cut l (P i)))).card : ℝ) ≤ ε * (m : ℕ)
      then (1:ℝ) else 0
  have Kne : (K:ℝ≥0∞) ≠ 0 := by simp [NeZero.ne K]
  have Kt : (K:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  set c := (digitLaw K F)⁻¹ * ((K:ℝ≥0∞) ^ m)⁻¹
  have hω : restrictedLaw f F ≤ c • ∑ p ∈ A, T.node m p := by
    refine Measure.le_iff'.2 fun S => ?_
    have := Measure.le_iff'.1 (restrict_map_le f mf F hF m) S
    rw [restrictedLaw, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [Measure.smul_apply, smul_eq_mul] at this
    exact mul_le_mul_left' this _
  have rep := T.replicate_le_tuples (restrictedLaw f F) A c hω n S hS
  -- components of tuples in `A` have few bad levels
  have indA : ∀ P : Fin n → (Fin m → Fin K), (∀ i, P i ∈ A) → ind P = 1 := by
    intro P hP
    simp only [ind, if_pos]
    rw [if_pos]
    intro i
    obtain ⟨v, hv, hvF⟩ := (Finset.mem_filter.1 (hP i)).2
    have e : ∀ l ∈ Finset.range m, (¬ good l (T.cut l (P i)) ↔ ¬ good l (fun j : Fin l => v j)) := by
      intro l hl
      have : T.cut l (P i) = fun j : Fin l => v j := by
        funext j
        have hj : (j:ℕ) < m := lt_trans j.2 (Finset.mem_range.1 hl)
        simp only [T, DTree.cut, hj, dif_pos]
        exact (hv ⟨j, hj⟩).symm
      rw [this]
    rw [Finset.filter_congr e]
    exact hM0 v hvF m hm
  have le_ind : ∀ P : Fin n → (Fin m → Fin K),
      (if ∀ i, P i ∈ A then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (ind P) := by
    intro P
    split_ifs with hP
    · rw [indA P hP, ENNReal.ofReal_one]
    · exact zero_le _
  have Kp : (0:ℝ) < K := by exact_mod_cast NeZero.pos K
  have Kpow : (((K:ℝ≥0∞) ^ m)⁻¹) ^ n = ENNReal.ofReal (((K:ℝ) ^ (m * n))⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.inv_pow, ← pow_mul, ENNReal.ofReal_pow
      (by positivity), ENNReal.ofReal_natCast]
  have total : listConv (List.replicate n (restrictedLaw f F)) S ≤
      ((digitLaw K F)⁻¹) ^ n * T.wmeas m ind S := by
    refine rep.trans ?_
    calc c ^ n * ∑ P : Fin n → (Fin m → Fin K), (if ∀ i, P i ∈ A then (1:ℝ≥0∞) else 0) * T.tupleConv P S
        = ((digitLaw K F)⁻¹) ^ n * ∑ P : Fin n → (Fin m → Fin K),
            (ENNReal.ofReal (((K:ℝ) ^ (m * n))⁻¹) * (if ∀ i, P i ∈ A then (1:ℝ≥0∞) else 0)) *
              T.tupleConv P S := by
          rw [mul_pow, Kpow, mul_assoc, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro P _; ring
      _ ≤ ((digitLaw K F)⁻¹) ^ n * ∑ P : Fin n → (Fin m → Fin K),
            ENNReal.ofReal (((K:ℝ) ^ (m * n))⁻¹ * ind P) * T.tupleConv P S := by
          gcongr with P
          rw [ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_left' (le_ind P) _
      _ = _ := by
          rw [DTree.wmeas, Measure.coe_finset_sum, Finset.sum_apply]
          simp only [Measure.smul_apply, smul_eq_mul]
  have ind0 : ∀ P, 0 ≤ ind P := fun P => by simp only [ind]; split_ifs <;> norm_num
  rw [measureReal_def, measureReal_def]
  refine (ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 pos)) (measure_ne_top _ _)) total).trans
    (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]

theorem decay_factor {A ρ' : ℝ} (A0 : 0 < A) (A1 : A ≤ 1) (j M : ℕ) (hM : (M:ℝ) ≤ ρ' * (j+1)) :
    (A ^ M)⁻¹ * (2 * A) ^ j ≤ A ^ (-ρ') * (2 * A ^ (1 - ρ')) ^ j := by
  have h1 : A ^ (ρ' * (j+1)) ≤ A ^ M := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge A0 A1 hM
  have h2 : (A ^ M)⁻¹ ≤ A ^ (-(ρ' * (j+1))) := by
    rw [Real.rpow_neg A0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos A0 _) h1
  have e1 : A ^ (-(ρ' * (j+1))) = A ^ (-ρ') * (A ^ (-ρ')) ^ j := by
    rw [← Real.rpow_natCast (A ^ (-ρ')), ← Real.rpow_mul A0.le, ← Real.rpow_add A0]; congr 1; ring
  have e2 : (A ^ (-ρ')) ^ j * (2 * A) ^ j = (2 * A ^ (1 - ρ')) ^ j := by
    rw [← mul_pow]; congr 1
    rw [show 1 - ρ' = -ρ' + 1 by ring, Real.rpow_add A0, Real.rpow_one]; ring
  calc (A ^ M)⁻¹ * (2 * A) ^ j ≤ A ^ (-(ρ' * (j+1))) * (2 * A) ^ j :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) j)
    _ = _ := by rw [e1, mul_assoc, e2]

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Small balls for convolution powers of a restricted law with rare bad depths.** -/
theorem restricted_ball_power (f : (ℕ → Fin K) → ℝ) (mf : Measurable f) {D r : ℝ} (hD : 0 < D)
    (hr0 : 0 < r) (hr1 : r < 1)
    (diam : ∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → |f v - f w| ≤ D * r ^ k)
    (F : Set (ℕ → Fin K)) (hF : MeasurableSet F) (pos : digitLaw K F ≠ 0)
    (rare : ∀ ε > 0, ∃ (a p0 : ℝ) (good : ∀ k, (Fin k → Fin K) → Prop), 0 < a ∧ 0 < p0 ∧
      (∀ k p, good k p → Spread (digitNode f k p) (a * r ^ k) p0) ∧
      ∃ M : ℕ, ∀ u ∈ F, ∀ m ≥ M,
        (((Finset.range m).filter (fun l => ¬ good l (fun i => u i))).card : ℝ) ≤ ε * m)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    haveI := restrictedLaw_prob f mf F hF pos
    ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 0 < C ∧ ∀ z s, 0 < s →
      (listConv (List.replicate n (restrictedLaw f F))).real (ball z s) ≤ C * s ^ (1 - ρ) := by
  haveI := restrictedLaw_prob f mf F hF pos
  obtain ⟨a, p0, good, ha, hp0, hgood, M0, hM0⟩ := rare (ρ / 4) (by positivity)
  set T := digitDTree f mf diam
  have hgoodT : ∀ k p, good k p → Spread (T.node k p) (a * r ^ k) p0 := hgood
  set N := ⌈2 * (2 * D + 1)⌉₊ + 1
  set S12 := Real.sqrt (12 / (p0 * a ^ 2))
  have S12p : 0 < S12 := Real.sqrt_pos.2 (by positivity)
  set K0 := 2 * Real.exp (1/2) * S12 * ((8/3) * N * (32 * (1 + 9 * D ^ 2)))
  have K0p : 0 < K0 := by positivity
  set K1 := max 1 K0
  have K1p : 1 ≤ K1 := le_max_left _ _
  -- choice of L
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ 2 * K1 * (r ^ L) ^ (ρ / 2) ≤ 1 := by
    have lim : Tendsto (fun L : ℕ => 2 * K1 * (r ^ L) ^ (ρ / 2)) atTop (𝓝 0) := by
      have t := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
      have := ((Real.continuousAt_rpow_const 0 (ρ / 2) (Or.inr (by positivity))).tendsto.comp t).const_mul
        (2 * K1)
      simpa [Real.zero_rpow (show ρ / 2 ≠ 0 by positivity)] using this
    obtain ⟨L, hL⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1))
    exact ⟨L, (hL L le_rfl).2, (hL L le_rfl).1.le⟩
  set t := r ^ L
  have t0 : 0 < t := by positivity
  have t1 : t < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  -- choice of h
  set H0 := 4 * Real.sqrt 2 * D ^ 2 / (t ^ 3 * S12)
  set h := ⌈H0⌉₊ + 1
  have hpos : 0 < h := Nat.succ_pos _
  have hge : H0 ≤ h := by have := Nat.le_ceil H0; push_cast [h]; linarith
  set n := 4 * h
  have npos : (0:ℝ) < (n : ℝ) := by simp only [n]; positivity
  have expo : Real.sqrt 2 * Real.exp (-((n : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2)) ≤ t * S12 := by
    set x := ((n : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2)
    have xp : 0 < x := by positivity
    have ex : Real.exp (-x) ≤ x⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ xp (by linarith [Real.add_one_le_exp x])
    have e2 : -((n : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2) = -x := by simp only [x]; ring
    rw [e2]
    calc Real.sqrt 2 * Real.exp (-x) ≤ Real.sqrt 2 * x⁻¹ := mul_le_mul_of_nonneg_left ex (by positivity)
      _ ≤ t * S12 := by
        simp only [x, n]
        rw [inv_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have : H0 * (t ^ 3 * S12) = 4 * Real.sqrt 2 * D ^ 2 := by
          simp only [H0]; field_simp
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hge (show (0:ℝ) ≤ t ^ 3 * S12 by positivity)]
  have first : ∀ k : ℕ, Real.sqrt ((n : ℕ) : ℝ) * r ^ (k + L) * Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) =
      t * S12 := by
    intro k
    have hpos' : (0:ℝ) < h := by exact_mod_cast hpos
    rw [mul_comm (Real.sqrt _) (r ^ (k + L)), mul_assoc, ← Real.sqrt_mul (by positivity)]
    have e : ((n : ℕ) : ℝ) * (3 / (h * p0 * (a * r ^ k) ^ 2)) = (12 / (p0 * a ^ 2)) * ((r ^ k)⁻¹) ^ 2 := by
      simp only [n]; push_cast; field_simp; ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), pow_add]
    have hk : r ^ k ≠ 0 := (pow_pos hr0 k).ne'
    calc r ^ k * r ^ L * (Real.sqrt (12 / (p0 * a ^ 2)) * (r ^ k)⁻¹)
        = r ^ L * Real.sqrt (12 / (p0 * a ^ 2)) * (r ^ k * (r ^ k)⁻¹) := by ring
      _ = t * S12 := by rw [mul_inv_cancel₀ hk, mul_one]
  have second : ∀ k : ℕ, Real.exp (-(Real.sqrt ((n : ℕ) : ℝ) * r ^ (k + L)) ^ 2 / (16 * (D * r ^ k) ^ 2)) =
      Real.exp (-((n : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2)) := by
    intro k
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity), pow_add]
    simp only [t]; field_simp; ring
  have hA : ∀ k : ℕ, Real.exp (1/2) * (Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (k + L) *
          Real.sqrt (3 / (h * p0 * (a * r ^ k) ^ 2)) +
          Real.sqrt 2 * Real.exp (-(Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (k + L)) ^ 2 / (16 * (D * r ^ k) ^ 2))) *
        ((8/3) * (⌈2 * (2 * D + 1)⌉₊ + 1 : ℕ) * (32 * (1 + 9 * D ^ 2))) ≤ K0 * t := by
    intro k
    rw [first k, second k]
    have : Real.exp (1/2) * (t * S12 + Real.sqrt 2 * Real.exp (-((n : ℕ) : ℝ) * t ^ 2 / (16 * D ^ 2))) ≤
        Real.exp (1/2) * (2 * t * S12) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le; linarith
    calc _ ≤ Real.exp (1/2) * (2 * t * S12) * ((8/3) * (N:ℝ) * (32 * (1 + 9 * D ^ 2))) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by simp only [K0]; ring
  set A := K0 * t
  have A0 : 0 < A := by positivity
  have tρ : t ≤ t ^ (ρ / 2) := by
    have := Real.rpow_le_rpow_of_exponent_ge t0 t1.le (show ρ / 2 ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have A1 : A ≤ 1 := by
    have : A ≤ K1 * t ^ (ρ / 2) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) t0.le).trans (mul_le_mul_of_nonneg_left tρ (by linarith))
    have : 2 * (K1 * t ^ (ρ / 2)) ≤ 1 := by simpa [t, mul_assoc] using hL
    linarith [Real.rpow_nonneg t0.le (ρ / 2)]
  have decay : 2 * A ^ (1 - ρ / 2) ≤ t ^ (1 - ρ) := by
    have hK : K0 ^ (1 - ρ / 2) ≤ K1 := by
      rcases le_or_lt K0 1 with hk | hk
      · exact (Real.rpow_le_one K0p.le hk (by linarith)).trans K1p
      · refine le_trans ?_ (le_max_right _ _)
        have := Real.rpow_le_rpow_of_exponent_le hk.le (show 1 - ρ / 2 ≤ 1 by linarith)
        rwa [Real.rpow_one] at this
    have split : t ^ (1 - ρ / 2) = t ^ (ρ / 2) * t ^ (1 - ρ) := by
      rw [← Real.rpow_add t0]; congr 1; ring
    rw [show A = K0 * t from rfl, Real.mul_rpow K0p.le t0.le, split]
    have hL' : 2 * K1 * t ^ (ρ / 2) ≤ 1 := hL
    have p1 := Real.rpow_nonneg t0.le (ρ / 2)
    have p2 := Real.rpow_nonneg t0.le (1 - ρ)
    calc 2 * (K0 ^ (1 - ρ / 2) * (t ^ (ρ / 2) * t ^ (1 - ρ)))
        ≤ 2 * (K1 * (t ^ (ρ / 2) * t ^ (1 - ρ))) := by gcongr
      _ = (2 * K1 * t ^ (ρ / 2)) * t ^ (1 - ρ) := by ring
      _ ≤ 1 * t ^ (1 - ρ) := mul_le_mul_of_nonneg_right hL' p2
      _ = t ^ (1 - ρ) := one_mul _
  -- the ball bound at the scales `√n t^j`
  set pF := (digitLaw K F).toReal
  have pFp : 0 < pF := ENNReal.toReal_pos pos (measure_ne_top _ _)
  set C1 := (pF⁻¹) ^ n * (L * ((⌈2 * (r ^ L)⁻¹⌉₊ + 1 : ℕ) : ℝ) * A ^ (-(ρ / 2)))
  have C1p : 0 < C1 := by positivity
  haveI := listConv_prob (List.replicate n (restrictedLaw f F)) (fun μ hμ => by
      rw [List.eq_of_mem_replicate hμ]; infer_instance)
  set W := listConv (List.replicate n (restrictedLaw f F))
  have scale : ∀ j : ℕ, M0 ≤ L * (j+1) → ∀ z,
      W.real (ball z (Real.sqrt (n : ℝ) * t ^ j)) ≤ C1 * (t ^ (1 - ρ)) ^ j := by
    intro j hj z
    have link := restricted_replicate_le f mf diam F hF pos good hM0 hj n
      (ball z (Real.sqrt (n : ℝ) * t ^ j)) measurableSet_ball
    have fb := T.few_bad_bound hD ha hp0 hr0 hr1.le good hgoodT hpos (L := L) (by omega) hA A0 A1 j z
      (ε := ρ / 4)
    have rad : Real.sqrt ((4 * h : ℕ) : ℝ) * r ^ (L * j) = Real.sqrt (n : ℝ) * t ^ j := by
      simp only [t, n]; rw [← pow_mul]
    rw [rad] at fb
    refine link.trans ((mul_le_mul_of_nonneg_left fb (by positivity)).trans ?_)
    have M_le : ((⌊2 * (ρ / 4) * ((j:ℝ) + 1)⌋₊ : ℕ) : ℝ) ≤ ρ / 2 * ((j:ℝ) + 1) := by
      have := Nat.floor_le (show 0 ≤ 2 * (ρ / 4) * ((j:ℝ) + 1) by positivity)
      linarith
    have df := decay_factor A0 A1 j _ M_le
    have pw : (2 * A ^ (1 - ρ / 2)) ^ j ≤ (t ^ (1 - ρ)) ^ j :=
      pow_le_pow_left₀ (by positivity) decay j
    set c2 := ((⌈2 * (r ^ L)⁻¹⌉₊ + 1 : ℕ) : ℝ)
    calc (pF⁻¹) ^ n * ((A ^ ⌊2 * (ρ / 4) * ((j:ℝ) + 1)⌋₊)⁻¹ * (L * (c2 * (2 * A) ^ j)))
        = (pF⁻¹) ^ n * (L * c2) * ((A ^ ⌊2 * (ρ / 4) * ((j:ℝ) + 1)⌋₊)⁻¹ * (2 * A) ^ j) := by ring
      _ ≤ (pF⁻¹) ^ n * (L * c2) * (A ^ (-(ρ / 2)) * (2 * A ^ (1 - ρ / 2)) ^ j) :=
          mul_le_mul_of_nonneg_left df (by positivity)
      _ ≤ (pF⁻¹) ^ n * (L * c2) * (A ^ (-(ρ / 2)) * (t ^ (1 - ρ)) ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pw (by positivity)) (by positivity)
      _ = C1 * (t ^ (1 - ρ)) ^ j := by simp only [C1]; ring
  -- interpolation
  set s0 := Real.sqrt (n : ℝ) * t ^ M0
  have s0p : 0 < s0 := by positivity
  have sqp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 npos
  refine ⟨n, by simp only [n]; omega, max (s0 ^ (-(1 - ρ))) (C1 * (Real.sqrt n * t) ^ (-(1 - ρ))),
    lt_max_of_lt_left (by positivity), fun z s hs => ?_⟩
  by_cases big : s0 ≤ s
  · refine measureReal_le_one.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [Real.rpow_neg s0p.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact Real.rpow_le_rpow s0p.le big (by linarith)
  · push_neg at big
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (show 1 ≤ Real.sqrt n / s by
      rw [le_div_iff₀ hs, one_mul]
      exact big.le.trans (mul_le_of_le_one_right sqp.le (pow_le_one₀ t0.le t1.le)))
      (show 1 < t⁻¹ from one_lt_inv_iff₀.2 ⟨t0, t1⟩)
    rw [inv_pow, inv_le_comm₀ (pow_pos t0 j) (by positivity), inv_div] at hj1
    rw [inv_pow, lt_inv_comm₀ (by positivity) (pow_pos t0 (j+1)), inv_div] at hj2
    have sle : s ≤ Real.sqrt n * t ^ j := by rwa [div_le_iff₀ sqp, mul_comm] at hj1
    have slt : Real.sqrt n * t ^ (j + 1) < s := by rwa [lt_div_iff₀ sqp, mul_comm] at hj2
    have jge : M0 ≤ j := by
      refine not_lt.1 fun hlt => ?_
      have : t ^ M0 ≤ t ^ (j + 1) := pow_le_pow_of_le_one t0.le t1.le (by omega)
      have : s0 ≤ Real.sqrt n * t ^ (j + 1) := mul_le_mul_of_nonneg_left this sqp.le
      linarith
    have hj : M0 ≤ L * (j+1) := le_trans jge (by nlinarith)
    have mono : W.real (ball z s) ≤ W.real (ball z (Real.sqrt n * t ^ j)) :=
      measureReal_mono (ball_subset_ball sle) (measure_ne_top _ _)
    refine mono.trans ((scale j hj z).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have tj : t ^ j < s / (Real.sqrt n * t) := by
      rw [lt_div_iff₀ (by positivity)]
      calc t ^ j * (Real.sqrt n * t) = Real.sqrt n * t ^ (j + 1) := by ring
        _ < s := slt
    calc C1 * (t ^ (1 - ρ)) ^ j = C1 * (t ^ j) ^ (1 - ρ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul t0.le, ← Real.rpow_mul t0.le]
          congr 2; ring
      _ ≤ C1 * (s / (Real.sqrt n * t)) ^ (1 - ρ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) tj.le (by linarith)) C1p.le
      _ = C1 * (Real.sqrt n * t) ^ (-(1 - ρ)) * s ^ (1 - ρ) := by
          rw [Real.div_rpow hs.le (by positivity), Real.rpow_neg (by positivity), div_eq_inv_mul]; ring

open Classical in
/-- **Lemma D.2, scalar case with rare bad depths.** The normalized restriction
of the law of `f` to a set of paths of positive probability, along which bad
nodes have arbitrarily small frequency after a uniform depth, has Fourier moments. -/
theorem fourierMoments_restricted (f : (ℕ → Fin K) → ℝ) (mf : Measurable f) {D r : ℝ} (hD : 0 < D)
    (hr0 : 0 < r) (hr1 : r < 1)
    (diam : ∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → |f v - f w| ≤ D * r ^ k)
    (F : Set (ℕ → Fin K)) (hF : MeasurableSet F) (pos : digitLaw K F ≠ 0)
    (rare : ∀ ε > 0, ∃ (a p0 : ℝ) (good : ∀ k, (Fin k → Fin K) → Prop), 0 < a ∧ 0 < p0 ∧
      (∀ k p, good k p → Spread (digitNode f k p) (a * r ^ k) p0) ∧
      ∃ M : ℕ, ∀ u ∈ F, ∀ m ≥ M,
        (((Finset.range m).filter (fun l => ¬ good l (fun i => u i))).card : ℝ) ≤ ε * m) :
    FourierMoments (restrictedLaw f F) := by
  haveI := restrictedLaw_prob f mf F hF pos
  intro ρ hρ0 hρ1
  obtain ⟨n, hn, C, hC, ball⟩ := restricted_ball_power f mf hD hr0 hr1 diam F hF pos rare hρ0 hρ1
  have hall : AllProb (List.replicate n (restrictedLaw f F)) := fun μ hμ => by
    rw [List.eq_of_mem_replicate hμ]; infer_instance
  haveI := listConv_prob _ hall
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨2 * n, max 1 (8 * C), by linarith, le_max_left _ _, fun e he w hw => ?_⟩
  set W := listConv (List.replicate n (restrictedLaw f F))
  have pt : ∀ ξ : ℝ, ‖charFun (restrictedLaw f F) (ξ • e)‖ ^ ((2 * n : ℕ) : ℝ) = ‖charFun W ξ‖ ^ 2 := by
    intro ξ
    have ee : e = 1 ∨ e = -1 := by
      rw [Real.norm_eq_abs] at he; rcases abs_eq (zero_le_one) |>.1 he with h | h <;> simp [h]
    have nm : ‖charFun (restrictedLaw f F) (ξ • e)‖ = ‖charFun (restrictedLaw f F) ξ‖ := by
      rcases ee with rfl | rfl
      · simp
      · rw [smul_eq_mul, mul_neg_one, charFun_neg, RCLike.norm_conj]
    rw [nm, Real.rpow_natCast, charFun_listConv _ hall, List.map_replicate, List.prod_replicate,
      norm_pow, ← pow_mul, mul_comm]
  have e2 : ∫ ξ, ‖charFun (restrictedLaw f F) (ξ • e)‖ ^ ((2 * n : ℕ) : ℝ) ∂gaussianReal 0 w =
      gaussEnergy w W := by
    unfold gaussEnergy; congr 1; funext ξ; exact pt ξ
  push_cast at e2
  rw [e2]
  have hb : ∀ᵐ z ∂W, ∀ r : ℝ, 0 < r → W (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ (1 - ρ)) :=
    ae_of_all _ fun z r hr => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top W _)]
      exact ENNReal.ofReal_le_ofReal (ball z r hr)
  have := gaussEnergy_le_of_ball W hC.le (by linarith) hb w (by linarith)
  rw [measureReal_univ_eq_one, mul_one] at this
  refine this.trans ?_
  apply mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Restricted

end Takagi
