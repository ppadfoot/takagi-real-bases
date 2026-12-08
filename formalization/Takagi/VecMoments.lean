import Takagi.ScaleTree
import Takagi.DigitTrees
import Takagi.HProjection

/-! # Vector Fourier moments from digit trees with anisotropic scales

A law of a digit series in a Euclidean space has Fourier moments uniformly in
all directions if every one-dimensional projection is organized by the digit
tree with scales of bounded ratios: at each level the projection has diameter
comparable to the scale and one child of every node escapes every point by a
fixed fraction of the scale. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology InnerProductSpace

/-- **Trees from digit expansions with escaping children.** -/
theorem scaleTree_of_digits {K : ℕ} [NeZero K] (f : (ℕ → Fin K) → ℝ) (mf : Measurable f)
    {D g : ℝ} {σ : ℕ → ℝ}
    (diam : ∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → |f v - f w| ≤ D * σ k)
    (escape : ∀ k (u : Fin k → Fin K) (z : ℝ), ∃ j : Fin K, ∀ v ∈ digitCyl (k+1) (Fin.snoc u j),
      g * σ k ≤ |f v - z|) :
    ∃ T : ScaleTree K D g (1 / K) σ, T.root = (digitLaw K).map f := by
  have Kne : (K:ℝ≥0∞) ≠ 0 := by simp [NeZero.ne K]
  have Kt : (K:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have mc := measurableSet_digitCyl (K := K)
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
  have center : ∀ k u, ∃ m, ∀ᵐ x ∂digitNode f k u, |x - m| ≤ D * σ k := fun k u =>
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
  have spread : ∀ k u, Spread (digitNode f k u) (g * σ k) (1 / K) := by
    intro k u z
    obtain ⟨j, hj⟩ := escape k u z
    have mS : MeasurableSet {x : ℝ | g * σ k ≤ |x - z|} := measurableSet_le measurable_const (by fun_prop)
    have sub : digitCyl (k+1) (Fin.snoc u j) ⊆ f ⁻¹' {x | g * σ k ≤ |x - z|} ∩ digitCyl k u :=
      fun v hv => ⟨hj v hv, digitCyl_snoc_subset k u j hv⟩
    have lower : ENNReal.ofReal (1 / K) ≤ digitNode f k u {x | g * σ k ≤ |x - z|} := by
      rw [digitNode_apply mf k u mS]
      have Kpos : (0:ℝ) < K := by exact_mod_cast (NeZero.pos K)
      have e1 : (K:ℝ≥0∞) ^ k * ((K:ℝ≥0∞) ^ (k+1))⁻¹ = ENNReal.ofReal (1 / K) := by
        rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ Kne)) (Or.inl (ENNReal.pow_ne_top Kt)),
          ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ Kne) (ENNReal.pow_ne_top Kt), one_mul,
          ENNReal.ofReal_div_of_pos Kpos, ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]
      rw [← e1, ← digitLaw_cyl]
      exact mul_le_mul_left' (measure_mono sub) _
    haveI := prob k u
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 lower
  refine ⟨⟨NeZero.pos K, digitNode f, prob, center, spread, branch⟩, ?_⟩
  show digitNode f 0 Fin.elim0 = (digitLaw K).map f
  have : digitCyl 0 (Fin.elim0 : Fin 0 → Fin K) = univ := by
    ext v; simp [digitCyl]
  rw [digitNode, pow_zero, one_smul, this, Measure.restrict_univ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The characteristic function along a line is that of the projected law. -/
theorem charFun_smul_eq_map_inner (μ : Measure E) (e : E) (ξ : ℝ) :
    charFun μ (ξ • e) = charFun (μ.map (fun x => ⟪e, x⟫_ℝ)) ξ := by
  have m : Measurable (fun x : E => ⟪e, x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  have c : Continuous (fun y : ℝ => Complex.exp (↑⟪y, ξ⟫_ℝ * Complex.I)) := by
    simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    fun_prop
  rw [charFun_apply, charFun_apply, integral_map m.aemeasurable c.aestronglyMeasurable]
  congr 1; funext x
  simp [inner_smul_right, real_inner_comm, mul_comm]

/-- **Vector Fourier moments of digit laws whose projections escape at all scales.** -/
theorem vecFourierMoments_of_digits {K : ℕ} [NeZero K] (hK : 2 ≤ K) (G : (ℕ → Fin K) → E) (mG : Measurable G)
    {D g r₁ r₂ c₀ : ℝ} (hD : 0 < D) (hg : 0 < g) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) (hc₀ : 0 < c₀)
    (scales : ∀ e : E, ‖e‖ = 1 → ∃ σ : ℕ → ℝ, ScaleRatios σ r₁ r₂ c₀ ∧
      (∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → |⟪e, G v⟫_ℝ - ⟪e, G w⟫_ℝ| ≤ D * σ k) ∧
      (∀ k (u : Fin k → Fin K) (z : ℝ), ∃ j : Fin K, ∀ v ∈ digitCyl (k+1) (Fin.snoc u j),
        g * σ k ≤ |⟪e, G v⟫_ℝ - z|)) :
    VecFourierMoments ((digitLaw K).map G) := by
  intro ρ hρ0 hρ1
  have p0 : (0:ℝ) < 1 / K := by
    have : (0:ℝ) < K := by exact_mod_cast (NeZero.pos K)
    positivity
  obtain ⟨p, Cω, hp, hC, bound⟩ := scaleTree_moment_bound (K := K) hD hg p0 hr₁ hr₁₂ hr₂ hc₀ hρ0 hρ1
  refine ⟨p, Cω, hp, hC, fun e he w hw => ?_⟩
  obtain ⟨σ, S, diam, esc⟩ := scales e he
  have mI : Measurable (fun x : E => ⟪e, x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  have mf : Measurable (fun v => ⟪e, G v⟫_ℝ) := mI.comp mG
  obtain ⟨T, hT⟩ := scaleTree_of_digits (fun v => ⟪e, G v⟫_ℝ) mf diam esc
  have proj : ((digitLaw K).map G).map (fun x => ⟪e, x⟫_ℝ) = T.root := by
    rw [hT, Measure.map_map mI mG]; rfl
  simp_rw [charFun_smul_eq_map_inner, proj]
  exact bound T S w hw

end Takagi
