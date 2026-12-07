import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Prod

/-! Lemma B.1 of the preprint (gain over the vertical slices), Fourier part.
For a measure on `E × ℝ` written as a horizontal law times vertical slice laws,
the Gaussian energy of its projections `(u,y) ↦ y + ⟪θ,u⟫`, averaged over a
direction law with a Fourier moment bound, decays faster than the slice energies.
Only Mathlib is used. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open MeasureTheory ProbabilityTheory Complex Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

/-- Gaussian energy of a finite measure on `ℝ` at Gaussian variance `v`,
written on the Fourier side. -/
def gaussEnergy (v : ℝ≥0) (ν : Measure ℝ) : ℝ :=
  ∫ ξ, ‖charFun ν ξ‖ ^ 2 ∂(gaussianReal 0 v)

theorem gaussEnergy_nonneg (v : ℝ≥0) (ν : Measure ℝ) : 0 ≤ gaussEnergy v ν :=
  integral_nonneg fun _ => by positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The form `(u,y) ↦ y + ⟪θ,u⟫`. -/
def slopeProj (θ : E) (z : E × ℝ) : ℝ := z.2 + ⟪θ, z.1⟫_ℝ

theorem measurable_slopeProj : Measurable (fun p : E × (E × ℝ) => slopeProj p.1 p.2) := by
  unfold slopeProj; fun_prop

theorem measurable_slopeProj' (θ : E) : Measurable (slopeProj θ) :=
  measurable_slopeProj.comp (measurable_const.prodMk measurable_id)

/-- Bounded measurable functions are integrable for finite measures. -/
theorem integrable_of_norm_le {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → F} (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (h : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf (ae_of_all _ h)

theorem norm_charFun_le_of_le_one {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ν univ ≤ 1) (ξ : ℝ) :
    ‖charFun ν ξ‖ ≤ 1 :=
  (norm_charFun_le ξ).trans (by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h))

/-- The characteristic function of a projection of `σ ⊗ κ`. -/
theorem charFun_map_slopeProj (σ : Measure E) [IsFiniteMeasure σ] (κ : Kernel E ℝ)
    [IsFiniteKernel κ] (θ : E) (ξ : ℝ) :
    charFun ((σ ⊗ₘ κ).map (slopeProj θ)) ξ =
      ∫ u, cexp (⟪θ, u⟫_ℝ * ξ * I) * charFun (κ u) ξ ∂σ := by
  rw [charFun_apply_real, integral_map (measurable_slopeProj' θ).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [Measure.integral_compProd]
  · congr 1; funext u
    rw [charFun_apply_real, ← integral_const_mul]
    congr 1; funext y
    rw [← Complex.exp_add]; congr 1; simp only [slopeProj]; push_cast; ring
  · refine integrable_of_norm_le (((by fun_prop : Continuous fun x : ℝ => cexp (ξ * x * I)).measurable).comp
      (measurable_slopeProj' θ)).aestronglyMeasurable 1 fun z => ?_
    rw [show (ξ : ℂ) * (slopeProj θ z : ℂ) * I = ((ξ * slopeProj θ z : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]

theorem measurable_charFun_kernel (κ : Kernel E ℝ) [IsFiniteKernel κ] :
    Measurable (fun p : E × ℝ => charFun (κ p.1) p.2) := by
  let K : Kernel (E × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  have h : StronglyMeasurable (fun q : (E × ℝ) × ℝ => cexp (q.1.2 * q.2 * I)) :=
    (Continuous.stronglyMeasurable (by fun_prop))
  have := (h.integral_kernel_prod_right' (κ := K)).measurable
  simpa [charFun_apply_real, K] using this

/-- Integrand of the direction-averaged squared Fourier transform. -/
def pairPhase (κ : Kernel E ℝ) (θ : E) (ξ : ℝ) (w : E × E) : ℂ :=
  cexp (⟪θ, w.1 - w.2⟫_ℝ * ξ * I) * (charFun (κ w.1) ξ * conj (charFun (κ w.2) ξ))

theorem measurable_pairPhase (κ : Kernel E ℝ) [IsFiniteKernel κ] :
    Measurable (fun x : E × ℝ × (E × E) => pairPhase κ x.1 x.2.1 x.2.2) := by
  have m := measurable_charFun_kernel κ
  have m1 : Measurable (fun x : E × ℝ × (E × E) => charFun (κ x.2.2.1) x.2.1) :=
    m.comp (measurable_snd.snd.fst.prodMk measurable_snd.fst)
  have m2 : Measurable (fun x : E × ℝ × (E × E) => charFun (κ x.2.2.2) x.2.1) :=
    m.comp (measurable_snd.snd.snd.prodMk measurable_snd.fst)
  have m0 : Measurable (fun x : E × ℝ × (E × E) => cexp (⟪x.1, x.2.2.1 - x.2.2.2⟫_ℝ * x.2.1 * I)) :=
    (Continuous.measurable (by fun_prop))
  exact m0.mul (m1.mul (Complex.continuous_conj.measurable.comp m2))

theorem norm_pairPhase_le (κ : Kernel E ℝ) [IsFiniteKernel κ] (hκ1 : ∀ u, κ u univ ≤ 1)
    (θ : E) (ξ : ℝ) (w : E × E) : ‖pairPhase κ θ ξ w‖ ≤ 1 := by
  unfold pairPhase
  rw [norm_mul, norm_mul, RCLike.norm_conj,
    show (⟪θ, w.1 - w.2⟫_ℝ : ℂ) * ξ * I = ((⟪θ, w.1 - w.2⟫_ℝ * ξ : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_one₀ (norm_charFun_le_of_le_one (hκ1 _) _) (norm_nonneg _)
    (norm_charFun_le_of_le_one (hκ1 _) _)

theorem norm_sq_charFun_map_slopeProj (σ : Measure E) [IsFiniteMeasure σ] (κ : Kernel E ℝ)
    [IsFiniteKernel κ] (θ : E) (ξ : ℝ) :
    ((‖charFun ((σ ⊗ₘ κ).map (slopeProj θ)) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ w, pairPhase κ θ ξ w ∂(σ.prod σ) := by
  rw [ofReal_pow, ← Complex.mul_conj', charFun_map_slopeProj, ← integral_conj, ← integral_prod_mul]
  congr 1; funext w
  simp only [pairPhase, map_mul, ← Complex.exp_conj, conj_ofReal, conj_I, inner_sub_right]
  rw [show cexp (⟪θ, w.1⟫_ℝ * ξ * I) * charFun (κ w.1) ξ *
      (cexp (⟪θ, w.2⟫_ℝ * ξ * -I) * conj (charFun (κ w.2) ξ)) =
      (cexp (⟪θ, w.1⟫_ℝ * ξ * I) * cexp (⟪θ, w.2⟫_ℝ * ξ * -I)) *
      (charFun (κ w.1) ξ * conj (charFun (κ w.2) ξ)) by ring, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem integral_pairPhase (κ : Kernel E ℝ) (ω : Measure E) (ξ : ℝ) (w : E × E) :
    ∫ θ, pairPhase κ θ ξ w ∂ω =
      charFun ω (ξ • (w.1 - w.2)) * (charFun (κ w.1) ξ * conj (charFun (κ w.2) ξ)) := by
  unfold pairPhase
  rw [integral_mul_const, charFun_apply]
  congr 2; funext θ; congr 1; rw [inner_smul_right]; push_cast; ring


/-- Hölder's inequality for the pair integrand, with the slice factors
bounded through their Gaussian energies. -/
theorem pair_holder {N : Measure ℝ} [IsProbabilityMeasure N] {p q : ℝ} (hpq : p.HolderConjugate q)
    {A B1 B2 : ℝ → ℝ} (mA : Measurable A) (m1 : Measurable B1) (m2 : Measurable B2)
    (hA : ∀ ξ, 0 ≤ A ξ ∧ A ξ ≤ 1) (h1 : ∀ ξ, 0 ≤ B1 ξ ∧ B1 ξ ≤ 1) (h2 : ∀ ξ, 0 ≤ B2 ξ ∧ B2 ξ ≤ 1) :
    ∫ ξ, A ξ * (B1 ξ * B2 ξ) ∂N ≤
      (∫ ξ, A ξ ^ p ∂N) ^ (1/p) * ((∫ ξ, B1 ξ ^ 2 ∂N + ∫ ξ, B2 ξ ^ 2 ∂N) / 2) ^ (1/q) := by
  have hq : 1 < q := hpq.symm.lt
  have hB ξ : 0 ≤ B1 ξ * B2 ξ ∧ B1 ξ * B2 ξ ≤ 1 :=
    ⟨mul_nonneg (h1 ξ).1 (h2 ξ).1, mul_le_one₀ (h1 ξ).2 (h2 ξ).1 (h2 ξ).2⟩
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := N) hpq (ae_of_all _ fun ξ => (hA ξ).1)
    (ae_of_all _ fun ξ => (hB ξ).1)
    (MemLp.of_bound mA.aestronglyMeasurable 1 (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hA ξ).1]; exact (hA ξ).2))
    (MemLp.of_bound (m1.mul m2).aestronglyMeasurable 1 (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB ξ).1]; exact (hB ξ).2))
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by
    exact Real.rpow_nonneg (integral_nonneg fun ξ => Real.rpow_nonneg (hA ξ).1 _) _))
  apply Real.rpow_le_rpow (integral_nonneg fun ξ => Real.rpow_nonneg (hB ξ).1 _) ?_
    (by have := hpq.symm.pos; positivity)
  have i1 : Integrable (fun ξ => B1 ξ ^ 2) N := integrable_of_norm_le (μ := N)
    (m1.pow_const (2:ℕ)).aestronglyMeasurable 1 fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; nlinarith [h1 ξ]
  have i2 : Integrable (fun ξ => B2 ξ ^ 2) N := integrable_of_norm_le (μ := N)
    (m2.pow_const (2:ℕ)).aestronglyMeasurable 1 fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; nlinarith [h2 ξ]
  rw [← integral_add i1 i2, ← integral_div]
  apply integral_mono (integrable_of_norm_le (μ := N) ((m1.mul m2).pow_const q).aestronglyMeasurable 1
    fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hB ξ).1 _)]
      exact Real.rpow_le_one (hB ξ).1 (hB ξ).2 (by linarith)) ((i1.add i2).div_const 2)
  intro ξ
  have e : (B1 ξ * B2 ξ) ^ q ≤ (B1 ξ * B2 ξ) ^ (1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' (hB ξ).1 (hB ξ).2 zero_le_one hq.le
  rw [Real.rpow_one] at e
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (B1 ξ - B2 ξ)]

/-- The direction factor of a pair. Rescaling the Gaussian variable reduces
it to the moment hypothesis in the unit direction of the difference. -/
theorem direction_factor_le (ω : Measure E) [IsProbabilityMeasure ω] {p ρ Cω : ℝ} (hp : 0 < p)
    (hρ : ρ ≤ 1) (hC : 1 ≤ Cω)
    (hω : ∀ e : E, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
      ∫ ξ, ‖charFun ω (ξ • e)‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2))
    (v : ℝ≥0) (hv : 0 < (v:ℝ)) {Δ : E} (hΔ : Δ ≠ 0) :
    (∫ ξ, ‖charFun ω (ξ • Δ)‖ ^ p ∂gaussianReal 0 v) ^ (1/p) ≤
      Cω ^ (1/p) * ((v:ℝ) ^ (-((1 - ρ) / p) / 2) * ‖Δ‖ ^ (-((1 - ρ) / p))) := by
  set c := ‖Δ‖ with hc
  have cp : 0 < c := norm_pos_iff.2 hΔ
  set e : E := c⁻¹ • Δ
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv]
    rw [Real.norm_eq_abs, abs_of_pos cp, hc]; exact inv_mul_cancel₀ (hc ▸ cp.ne')
  have resc : ∀ ξ : ℝ, ξ • Δ = (c * ξ) • e := fun ξ => by
    simp only [e, smul_smul]; congr 1; field_simp
  set w : ℝ≥0 := ⟨c ^ 2, sq_nonneg _⟩ * v with hw
  have wv : (w:ℝ) = c ^ 2 * v := rfl
  have wpos : 0 < (w:ℝ) := by rw [wv]; positivity
  have mg : Measurable (fun s : ℝ => ‖charFun ω (s • e)‖ ^ p) :=
    (((measurable_charFun (μ := ω)).comp (measurable_id.smul_const e)).norm).pow_const p
  have eq : ∫ ξ, ‖charFun ω (ξ • Δ)‖ ^ p ∂gaussianReal 0 v =
      ∫ s, ‖charFun ω (s • e)‖ ^ p ∂gaussianReal 0 w := by
    have hmap : (gaussianReal 0 v).map (c * ·) = gaussianReal 0 w := by
      rw [gaussianReal_map_const_mul, mul_zero]
    simp_rw [resc]
    rw [← hmap, integral_map (measurable_id'.const_mul c).aemeasurable mg.aestronglyMeasurable]
  rw [eq]
  have bnd : ∀ s : ℝ, ‖charFun ω (s • e)‖ ^ p ≤ 1 := fun s =>
    Real.rpow_le_one (norm_nonneg _) (norm_charFun_le_one _) hp.le
  have rhs : Cω ^ (1/p) * ((v:ℝ) ^ (-((1 - ρ) / p) / 2) * c ^ (-((1 - ρ) / p))) =
      Cω ^ (1/p) * (w:ℝ) ^ (-((1 - ρ) / p) / 2) := by
    rw [wv, Real.mul_rpow (by positivity) (by positivity), mul_comm ((c ^ 2) ^ _) _,
      ← Real.rpow_natCast c 2, ← Real.rpow_mul cp.le]
    congr 3; push_cast; ring
  rw [rhs]
  have I0 : 0 ≤ ∫ s, ‖charFun ω (s • e)‖ ^ p ∂gaussianReal 0 w :=
    integral_nonneg fun s => by positivity
  by_cases big : 1 ≤ (w:ℝ)
  · calc (∫ s, ‖charFun ω (s • e)‖ ^ p ∂gaussianReal 0 w) ^ (1/p)
        ≤ (Cω * (w:ℝ) ^ (-(1 - ρ) / 2)) ^ (1/p) :=
          Real.rpow_le_rpow I0 (hω e he w big) (by positivity)
      _ = _ := by
          rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul wpos.le]
          congr 2; ring
  · push_neg at big
    calc (∫ s, ‖charFun ω (s • e)‖ ^ p ∂gaussianReal 0 w) ^ (1/p)
        ≤ 1 := Real.rpow_le_one I0 ((integral_mono (integrable_of_norm_le mg.aestronglyMeasurable 1
            fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact bnd s)
            (integrable_const 1) bnd).trans (by simp)) (by positivity)
      _ ≤ _ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hC (by positivity))
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos wpos big.le
            (by have : 0 ≤ (1 - ρ) / p := div_nonneg (by linarith) hp.le; linarith))


/-- Averaged integrand after integrating out the direction. -/
def averagedPhase (κ : Kernel E ℝ) (ω : Measure E) (ξ : ℝ) (w : E × E) : ℂ :=
  charFun ω (ξ • (w.1 - w.2)) * (charFun (κ w.1) ξ * conj (charFun (κ w.2) ξ))

theorem measurable_averagedPhase (κ : Kernel E ℝ) [IsFiniteKernel κ] (ω : Measure E)
    [IsFiniteMeasure ω] : Measurable (fun x : ℝ × (E × E) => averagedPhase κ ω x.1 x.2) := by
  have m := measurable_charFun_kernel κ
  have m1 : Measurable (fun x : ℝ × (E × E) => charFun (κ x.2.1) x.1) :=
    m.comp (measurable_snd.fst.prodMk measurable_fst)
  have m2 : Measurable (fun x : ℝ × (E × E) => charFun (κ x.2.2) x.1) :=
    m.comp (measurable_snd.snd.prodMk measurable_fst)
  have m0 : Measurable (fun x : ℝ × (E × E) => charFun ω (x.1 • (x.2.1 - x.2.2))) :=
    (measurable_charFun (μ := ω)).comp (Continuous.measurable (by fun_prop))
  exact m0.mul (m1.mul (Complex.continuous_conj.measurable.comp m2))

/-- **Fourier core of Lemma B.1.** The direction average of the Gaussian energy
of the projections is bounded by the product of the direction factor, the slice
factor and the horizontal Riesz energy. -/
theorem averaged_gaussEnergy_le (σ : Measure E) [IsFiniteMeasure σ] (κ : Kernel E ℝ)
    [IsFiniteKernel κ] (hκ1 : ∀ u, κ u univ ≤ 1) (ω : Measure E) [IsProbabilityMeasure ω]
    {p q ρ Cω Dκ Dσ : ℝ} (hpq : p.HolderConjugate q) (hρ : ρ ≤ 1) (hC : 1 ≤ Cω)
    (hω : ∀ e : E, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
      ∫ ξ, ‖charFun ω (ξ • e)‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2))
    (v : ℝ≥0) (hv : 0 < (v:ℝ)) (hκ : ∀ u, gaussEnergy v (κ u) ≤ Dκ)
    (hdiag : (σ.prod σ) {w | w.1 = w.2} = 0)
    (hint : Integrable (fun w : E × E => ‖w.1 - w.2‖ ^ (-((1 - ρ) / p))) (σ.prod σ))
    (hσ : ∫ w, ‖w.1 - w.2‖ ^ (-((1 - ρ) / p)) ∂(σ.prod σ) ≤ Dσ) :
    ∫ θ, gaussEnergy v ((σ ⊗ₘ κ).map (slopeProj θ)) ∂ω ≤
      Cω ^ (1/p) * Dκ ^ (1/q) * ((v:ℝ) ^ (-((1 - ρ) / p) / 2) * Dσ) := by
  set N := gaussianReal 0 v
  set S := σ.prod σ
  set a := (1 - ρ) / p
  have hp : 0 < p := hpq.pos
  have mF := measurable_pairPhase κ
  have bF := norm_pairPhase_le κ hκ1
  have mH := measurable_averagedPhase κ ω
  have Dκ0 : 0 ≤ Dκ := (gaussEnergy_nonneg v _).trans (hκ (0 : E))
  have bφ : ∀ u ξ, ‖charFun (κ u) ξ‖ ≤ 1 := fun u ξ => norm_charFun_le_of_le_one (hκ1 u) ξ
  -- the inner integral over pairs
  let G (θ : E) (ξ : ℝ) : ℂ := ∫ w, pairPhase κ θ ξ w ∂S
  have mG : StronglyMeasurable (fun x : E × ℝ => G x.1 x.2) := by
    have : StronglyMeasurable (fun y : (E × ℝ) × (E × E) => pairPhase κ y.1.1 y.1.2 y.2) :=
      (mF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable
    exact this.integral_prod_right'
  have bG : ∀ θ ξ, ‖G θ ξ‖ ≤ S.real univ := fun θ ξ =>
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun w => bF θ ξ w)).trans_eq (one_mul _)
  have iG : Integrable (fun x : E × ℝ => G x.1 x.2) (ω.prod N) :=
    integrable_of_norm_le mG.aestronglyMeasurable _ fun x => bG x.1 x.2
  have iGθ : ∀ θ, Integrable (G θ) N := fun θ =>
    integrable_of_norm_le (mG.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      _ fun ξ => bG θ ξ
  have mGθ : StronglyMeasurable (fun θ => ∫ ξ, G θ ξ ∂N) := mG.integral_prod_right'
  have iGθ' : Integrable (fun θ => ∫ ξ, G θ ξ ∂N) ω :=
    integrable_of_norm_le mGθ.aestronglyMeasurable (S.real univ) fun θ =>
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun ξ => bG θ ξ)).trans_eq (by simp)
  -- Step 1: rewrite the energy through the pair integral and move the real part out
  have step1 : ∫ θ, gaussEnergy v ((σ ⊗ₘ κ).map (slopeProj θ)) ∂ω = (∫ θ, ∫ ξ, G θ ξ ∂N ∂ω).re := by
    have e1 : ∀ θ, gaussEnergy v ((σ ⊗ₘ κ).map (slopeProj θ)) = (∫ ξ, G θ ξ ∂N).re := by
      intro θ
      unfold gaussEnergy
      have hre := integral_re (iGθ θ)
      simp only [RCLike.re_to_complex] at hre
      rw [← hre]
      congr 1; funext ξ
      have h := norm_sq_charFun_map_slopeProj σ κ θ ξ
      change _ = (∫ w, pairPhase κ θ ξ w ∂(σ.prod σ)).re
      rw [← h, ofReal_re]
    simp_rw [e1]
    have hre := integral_re iGθ'
    simpa only [RCLike.re_to_complex] using hre
  -- Step 2: integrate the direction first
  have step2 : ∫ θ, ∫ ξ, G θ ξ ∂N ∂ω = ∫ ξ, ∫ w, averagedPhase κ ω ξ w ∂S ∂N := by
    rw [integral_integral_swap iG]
    congr 1; funext ξ
    have iξ : Integrable (Function.uncurry fun θ w => pairPhase κ θ ξ w) (ω.prod S) :=
      integrable_of_norm_le (mF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
        1 fun x => bF _ _ _
    change ∫ θ, ∫ w, pairPhase κ θ ξ w ∂S ∂ω = _
    rw [integral_integral_swap iξ]
    congr 1; funext w
    exact integral_pairPhase κ ω ξ w
  -- Step 3: pass to norms and swap the remaining integrals
  let K (ξ : ℝ) (w : E × E) : ℝ :=
    ‖charFun ω (ξ • (w.1 - w.2))‖ * (‖charFun (κ w.1) ξ‖ * ‖charFun (κ w.2) ξ‖)
  have mK : Measurable (fun x : ℝ × (E × E) => K x.1 x.2) := by
    have m := measurable_charFun_kernel κ
    exact ((measurable_charFun (μ := ω)).comp (Continuous.measurable (by fun_prop))).norm.mul
      ((m.comp (measurable_snd.fst.prodMk measurable_fst)).norm.mul
        (m.comp (measurable_snd.snd.prodMk measurable_fst)).norm)
  have bK : ∀ ξ w, 0 ≤ K ξ w ∧ K ξ w ≤ 1 := fun ξ w =>
    ⟨by positivity, mul_le_one₀ (norm_charFun_le_one _) (by positivity)
      (mul_le_one₀ (bφ _ _) (norm_nonneg _) (bφ _ _))⟩
  have nH : ∀ ξ w, ‖averagedPhase κ ω ξ w‖ = K ξ w := fun ξ w => by
    simp only [averagedPhase, K, norm_mul, RCLike.norm_conj]
  have iK : Integrable (Function.uncurry K) (N.prod S) :=
    integrable_of_norm_le mK.aestronglyMeasurable 1 fun x => by
      show ‖K x.1 x.2‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (bK _ _).1]; exact (bK _ _).2
  have swap : ∫ ξ, ∫ w, K ξ w ∂S ∂N = ∫ w, ∫ ξ, K ξ w ∂N ∂S := integral_integral_swap iK
  have step3 : (∫ ξ, ∫ w, averagedPhase κ ω ξ w ∂S ∂N).re ≤ ∫ w, ∫ ξ, K ξ w ∂N ∂S := by
    rw [← swap]
    refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    apply integral_mono_of_nonneg (ae_of_all _ fun ξ => norm_nonneg _)
      (Integrable.congr iK.integral_prod_left (ae_of_all _ fun ξ => rfl))
    exact ae_of_all _ fun ξ => (norm_integral_le_integral_norm _).trans_eq (by simp_rw [nH]; rfl)
  -- Step 4: the per-pair bound away from the diagonal
  have pair : ∀ w : E × E, w.1 ≠ w.2 →
      ∫ ξ, K ξ w ∂N ≤ Cω ^ (1/p) * Dκ ^ (1/q) * ((v:ℝ) ^ (-a / 2) * ‖w.1 - w.2‖ ^ (-a)) := by
    intro w hw
    have hold := pair_holder (N := N) hpq
      (A := fun ξ => ‖charFun ω (ξ • (w.1 - w.2))‖) (B1 := fun ξ => ‖charFun (κ w.1) ξ‖)
      (B2 := fun ξ => ‖charFun (κ w.2) ξ‖)
      ((measurable_charFun (μ := ω)).comp (measurable_id.smul_const _)).norm
      ((measurable_charFun_kernel κ).comp ((measurable_const (a := w.1)).prodMk measurable_id)).norm
      ((measurable_charFun_kernel κ).comp ((measurable_const (a := w.2)).prodMk measurable_id)).norm
      (fun ξ => ⟨norm_nonneg _, norm_charFun_le_one _⟩) (fun ξ => ⟨norm_nonneg _, bφ _ _⟩)
      (fun ξ => ⟨norm_nonneg _, bφ _ _⟩)
    refine hold.trans ?_
    have df := direction_factor_le ω hp hρ hC hω v hv (sub_ne_zero.2 hw)
    have sf : ((∫ ξ, ‖charFun (κ w.1) ξ‖ ^ 2 ∂N + ∫ ξ, ‖charFun (κ w.2) ξ‖ ^ 2 ∂N) / 2) ^ (1/q) ≤
        Dκ ^ (1/q) := by
      apply Real.rpow_le_rpow (by positivity) _ (by have := hpq.symm.pos; positivity)
      have h1 := hκ w.1; have h2 := hκ w.2
      unfold gaussEnergy at h1 h2
      linarith
    calc _ ≤ (Cω ^ (1/p) * ((v:ℝ) ^ (-a / 2) * ‖w.1 - w.2‖ ^ (-a))) * Dκ ^ (1/q) :=
          mul_le_mul df sf (by positivity) (by positivity)
      _ = _ := by ring
  have step4 : ∫ w, ∫ ξ, K ξ w ∂N ∂S ≤
      ∫ w, Cω ^ (1/p) * Dκ ^ (1/q) * ((v:ℝ) ^ (-a / 2) * ‖w.1 - w.2‖ ^ (-a)) ∂S := by
    apply integral_mono_ae (Integrable.congr iK.integral_prod_right (ae_of_all _ fun w => rfl))
      ((hint.const_mul _).const_mul _)
    have off : ∀ᵐ w ∂S, w.1 ≠ w.2 := by
      rw [ae_iff]; simpa only [not_not] using hdiag
    filter_upwards [off] with w hw using pair w hw
  have tail : ∫ w, Cω ^ (1/p) * Dκ ^ (1/q) * ((v:ℝ) ^ (-a / 2) * ‖w.1 - w.2‖ ^ (-a)) ∂S ≤
      Cω ^ (1/p) * Dκ ^ (1/q) * ((v:ℝ) ^ (-a / 2) * Dσ) := by
    rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ (by positivity)) (by positivity)
  calc _ = (∫ θ, ∫ ξ, G θ ξ ∂N ∂ω).re := step1
    _ = (∫ ξ, ∫ w, averagedPhase κ ω ξ w ∂S ∂N).re := by rw [step2]
    _ ≤ _ := step3.trans (step4.trans tail)


/-! ### The physical side of the Gaussian energy -/

/-- Physical form of the Gaussian energy. -/
theorem gaussEnergy_eq (v : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    gaussEnergy v ν = ∫ w, Real.exp (-((v:ℝ) * (w.1 - w.2) ^ 2) / 2) ∂(ν.prod ν) := by
  set N := gaussianReal 0 v
  let F (ξ : ℝ) (w : ℝ × ℝ) : ℂ := cexp (((w.1 - w.2) * ξ : ℝ) * I)
  have mF : Measurable (Function.uncurry F) := Continuous.measurable (by fun_prop)
  have bF : ∀ x, ‖Function.uncurry F x‖ ≤ 1 := fun x => by
    simp only [Function.uncurry, F, norm_exp_ofReal_mul_I]; rfl
  have iF : Integrable (Function.uncurry F) (N.prod (ν.prod ν)) :=
    integrable_of_norm_le mF.aestronglyMeasurable 1 bF
  have pt : ∀ ξ, ((‖charFun ν ξ‖ ^ 2 : ℝ) : ℂ) = ∫ w, F ξ w ∂(ν.prod ν) := fun ξ => by
    rw [ofReal_pow, ← Complex.mul_conj', charFun_apply_real, ← integral_conj, ← integral_prod_mul]
    congr 1; funext w
    simp only [F, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  have iξ : Integrable (fun ξ => ∫ w, F ξ w ∂(ν.prod ν)) N := iF.integral_prod_left
  have lhs : gaussEnergy v ν = (∫ ξ, ∫ w, F ξ w ∂(ν.prod ν) ∂N).re := by
    unfold gaussEnergy
    have hre := integral_re iξ
    simp only [RCLike.re_to_complex] at hre
    rw [← hre]; congr 1; funext ξ; rw [← pt ξ, ofReal_re]
  have inner : ∀ w : ℝ × ℝ, ∫ ξ, F ξ w ∂N = ((Real.exp (-((v:ℝ) * (w.1 - w.2) ^ 2) / 2) : ℝ) : ℂ) := by
    intro w
    have h := charFun_gaussianReal (μ := 0) (v := v) (w.1 - w.2)
    rw [charFun_apply_real] at h
    simp only [F]
    rw [show (fun ξ : ℝ => cexp (((w.1 - w.2) * ξ : ℝ) * I)) =
      fun ξ : ℝ => cexp (((w.1 - w.2 : ℝ) : ℂ) * ξ * I) by funext ξ; push_cast; ring_nf, h]
    rw [ofReal_exp]; congr 1; push_cast; ring
  rw [lhs, integral_integral_swap iF]
  simp_rw [inner]
  rw [integral_complex_ofReal, ofReal_re]

/-- Collision mass at scale δ is controlled by the Gaussian energy at variance δ⁻². -/
theorem collision_le_gaussEnergy (ν : Measure ℝ) [IsFiniteMeasure ν] {δ : ℝ} (hδ : 0 < δ) :
    (ν.prod ν).real {w | |w.1 - w.2| < δ} ≤
      Real.exp (1/2) * gaussEnergy ⟨δ⁻¹ ^ 2, by positivity⟩ ν := by
  rw [gaussEnergy_eq, ← integral_const_mul, ← integral_indicator_one
    (measurableSet_lt (by fun_prop) measurable_const)]
  apply integral_mono (by
      exact (integrable_const (1:ℝ)).indicator (measurableSet_lt (by fun_prop) measurable_const))
    (integrable_of_norm_le (Continuous.aestronglyMeasurable (by fun_prop)) (Real.exp (1/2))
      fun w => by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
          have : 0 ≤ (δ⁻¹ ^ 2 : ℝ) * (w.1 - w.2) ^ 2 := by positivity
          simp only [NNReal.coe_mk]; linarith)))
  intro w
  by_cases h : |w.1 - w.2| < δ
  · rw [indicator_of_mem (show w ∈ {w : ℝ × ℝ | |w.1 - w.2| < δ} from h), Pi.one_apply]
    dsimp only
    rw [← Real.exp_add]
    apply Real.one_le_exp_iff.2
    simp only [NNReal.coe_mk]
    have h2 : (w.1 - w.2) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
    have : δ⁻¹ ^ 2 * (w.1 - w.2) ^ 2 ≤ 1 := by
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]; linarith
    linarith
  · rw [indicator_of_not_mem (show w ∉ {w : ℝ × ℝ | |w.1 - w.2| < δ} from h)]
    positivity


/-! ### Energies of measures with power bounds on balls -/

/-- A majorant by a series of indicators bounds the integral by the series. -/
theorem lintegral_le_tsum_indicator {X : Type*} [MeasurableSpace X] (m : Measure X)
    {f : X → ℝ≥0∞} (c : ℕ → ℝ≥0∞) (A : ℕ → Set X) (hA : ∀ k, MeasurableSet (A k))
    (h : ∀ x, f x ≤ ∑' k, (A k).indicator (fun _ => c k) x) :
    ∫⁻ x, f x ∂m ≤ ∑' k, c k * m (A k) := by
  calc ∫⁻ x, f x ∂m ≤ ∫⁻ x, ∑' k, (A k).indicator (fun _ => c k) x ∂m := lintegral_mono h
    _ = ∑' k, ∫⁻ x, (A k).indicator (fun _ => c k) x ∂m :=
        lintegral_tsum fun k => (measurable_const.indicator (hA k)).aemeasurable
    _ = _ := by congr 1; funext k; rw [lintegral_indicator_const (hA k)]

theorem exp_neg_le_inv {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y / 2) ≤ y⁻¹ ∨ y = 0 := by
  rcases hy.eq_or_lt with h | h
  · exact Or.inr h.symm
  left
  rw [neg_div, Real.exp_neg]
  apply inv_anti₀ h
  have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ y / 2)
  nlinarith [sq_nonneg (y / 2 - 1)]

/-- Gaussian weights are dominated by a geometric series of ball indicators. -/
theorem gauss_le_tsum_balls {X : Type*} [PseudoMetricSpace X] (z : X) {s : ℝ} (hs : 0 < s) (x : X) :
    ENNReal.ofReal (Real.exp (-(s * dist x z) ^ 2 / 2)) ≤
      ∑' k : ℕ, (Metric.ball z ((2:ℝ) ^ k / s)).indicator
        (fun _ => ENNReal.ofReal (4 * (1/4 : ℝ) ^ k)) x := by
  set d := s * dist x z
  have d0 : 0 ≤ d := by positivity
  by_cases small : d < 1
  · refine le_trans ?_ (ENNReal.le_tsum 0)
    rw [indicator_of_mem (by
      simp only [Metric.mem_ball, pow_zero]; rw [lt_div_iff₀ hs, mul_comm]; exact small)]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_zero, mul_one]
    exact (Real.exp_le_one_iff.2 (by nlinarith)).trans (by norm_num)
  · push_neg at small
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near small (by norm_num : (1:ℝ) < 2)
    refine le_trans ?_ (ENNReal.le_tsum (n + 1))
    rw [indicator_of_mem (by
      simp only [Metric.mem_ball]; rw [lt_div_iff₀ hs, mul_comm]; exact hn2)]
    apply ENNReal.ofReal_le_ofReal
    have y1 : (1:ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have dy : (4:ℝ) ^ n ≤ d ^ 2 := by
      rw [show (4:ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) hn1 2
    calc Real.exp (-d ^ 2 / 2) ≤ Real.exp (-(4:ℝ) ^ n / 2) := Real.exp_le_exp.2 (by linarith)
      _ ≤ ((4:ℝ) ^ n)⁻¹ := (exp_neg_le_inv (by positivity)).resolve_right (by positivity)
      _ = 4 * (1/4 : ℝ) ^ (n + 1) := by rw [pow_succ, one_div_pow, ← inv_pow]; field_simp

/-- Gaussian weight around a point with a power bound on balls. -/
theorem lintegral_gauss_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (m : Measure X) (z : X) {D α s : ℝ} (hD : 0 ≤ D)
    (hα1 : α ≤ 1) (hs : 0 < s)
    (hball : ∀ r : ℝ, 0 < r → m (Metric.ball z r) ≤ ENNReal.ofReal (D * r ^ α)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * dist x z) ^ 2 / 2)) ∂m ≤
      ENNReal.ofReal (8 * D * s ^ (-α)) := by
  refine (lintegral_le_tsum_indicator m _ _ (fun k => Metric.isOpen_ball.measurableSet)
    (gauss_le_tsum_balls z hs)).trans ?_
  have term : ∀ k : ℕ, ENNReal.ofReal (4 * (1/4 : ℝ) ^ k) * m (Metric.ball z ((2:ℝ) ^ k / s)) ≤
      ENNReal.ofReal (4 * D * s ^ (-α) * (1/2 : ℝ) ^ k) := by
    intro k
    refine (mul_le_mul_left' (hball _ (by positivity)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : ((2:ℝ) ^ k) ^ α ≤ (2:ℝ) ^ k := by
      calc ((2:ℝ) ^ k) ^ α ≤ ((2:ℝ) ^ k) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hα1
        _ = _ := Real.rpow_one _
    rw [Real.div_rpow (by positivity) hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
    have e : (4:ℝ) * (1/4) ^ k * (2:ℝ) ^ k = 4 * (1/2) ^ k := by
      rw [mul_assoc, ← mul_pow]; norm_num
    have hs' : 0 ≤ (s ^ α)⁻¹ := by positivity
    calc 4 * (1/4 : ℝ) ^ k * (D * (((2:ℝ) ^ k) ^ α * (s ^ α)⁻¹))
        ≤ 4 * (1/4 : ℝ) ^ k * (D * ((2:ℝ) ^ k * (s ^ α)⁻¹)) := by gcongr
      _ = 4 * D * (s ^ α)⁻¹ * (1/2 : ℝ) ^ k := by linear_combination (D * (s ^ α)⁻¹) * e
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
  apply ENNReal.ofReal_le_ofReal
  rw [tsum_mul_left, tsum_geometric_two]
  linarith


/-- Gaussian energy of a measure with a power bound on balls at almost every center. -/
theorem gaussEnergy_le_of_ball (ν : Measure ℝ) [IsFiniteMeasure ν] {D α : ℝ} (hD : 0 ≤ D)
    (hα1 : α ≤ 1)
    (hball : ∀ᵐ z ∂ν, ∀ r : ℝ, 0 < r → ν (Metric.ball z r) ≤ ENNReal.ofReal (D * r ^ α))
    (v : ℝ≥0) (hv : 0 < (v:ℝ)) :
    gaussEnergy v ν ≤ 8 * D * (v:ℝ) ^ (-α / 2) * ν.real univ := by
  set s := Real.sqrt v
  have sp : 0 < s := Real.sqrt_pos.2 hv
  have ss : s ^ 2 = v := Real.sq_sqrt hv.le
  have spow : s ^ (-α) = (v:ℝ) ^ (-α / 2) := by
    rw [← ss, ← Real.rpow_natCast, ← Real.rpow_mul sp.le]; congr 1; push_cast; ring
  have mf : Measurable (fun w : ℝ × ℝ => Real.exp (-((v:ℝ) * (w.1 - w.2) ^ 2) / 2)) :=
    Continuous.measurable (by fun_prop)
  have bf : ∀ w : ℝ × ℝ, ‖Real.exp (-((v:ℝ) * (w.1 - w.2) ^ 2) / 2)‖ ≤ 1 := fun w => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
      (by norm_num))
  rw [gaussEnergy_eq, integral_prod _ (integrable_of_norm_le mf.aestronglyMeasurable 1 bf)]
  have inner : ∀ᵐ z ∂ν, ∫ z', Real.exp (-((v:ℝ) * (z - z') ^ 2) / 2) ∂ν ≤ 8 * D * (v:ℝ) ^ (-α / 2) := by
    filter_upwards [hball] with z hz
    have L := lintegral_gauss_le ν z hD hα1 sp hz
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (Continuous.aestronglyMeasurable (by fun_prop))]
    rw [← spow]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine le_trans (le_of_eq ?_) L
    congr 1; funext z'
    congr 2
    rw [Real.dist_eq, mul_pow, sq_abs, ss]; ring
  calc ∫ z, ∫ z', Real.exp (-((v:ℝ) * ((z, z').1 - (z, z').2) ^ 2) / 2) ∂ν ∂ν
      ≤ ∫ z, 8 * D * (v:ℝ) ^ (-α / 2) ∂ν :=
        integral_mono_ae (integrable_of_norm_le mf.aestronglyMeasurable 1 bf).integral_prod_left
          (integrable_const _) inner
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Riesz weights are dominated by a geometric series of ball indicators. -/
theorem riesz_le_tsum_balls {X : Type*} [PseudoMetricSpace X] (z : X) {a : ℝ} (ha : 0 < a) (x : X) :
    ENNReal.ofReal (dist x z ^ (-a)) ≤
      1 + ∑' k : ℕ, (Metric.ball z (2 * (1/2 : ℝ) ^ k)).indicator
        (fun _ => ENNReal.ofReal ((2:ℝ) ^ a * ((2:ℝ) ^ a) ^ k)) x := by
  rcases (dist_nonneg : 0 ≤ dist x z).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]; exact zero_le _
  by_cases big : 1 ≤ dist x z
  · refine le_trans ?_ le_self_add
    rw [ENNReal.ofReal_le_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos big (by linarith)
  push_neg at big
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (one_le_one_div hpos big.le) (by norm_num : (1:ℝ) < 2)
  refine le_trans ?_ (le_add_left (ENNReal.le_tsum n))
  have dn : dist x z ≤ (1/2 : ℝ) ^ n := by
    rw [one_div_pow, le_one_div hpos (by positivity)]; exact hn1
  rw [indicator_of_mem (by
    simp only [Metric.mem_ball]
    have : (0:ℝ) < (1/2) ^ n := by positivity
    linarith)]
  apply ENNReal.ofReal_le_ofReal
  have hd : dist x z ^ (-a) = (1 / dist x z) ^ a := by
    rw [Real.rpow_neg hpos.le, one_div, Real.inv_rpow hpos.le]
  rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  have : (1 / dist x z) ^ a ≤ ((2:ℝ) ^ (n + 1)) ^ a := Real.rpow_le_rpow (by positivity) hn2.le ha.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
  refine this.trans (le_of_eq ?_)
  congr 1; push_cast; ring


/-- Riesz potential at a point with a power bound on balls of a larger exponent. -/
theorem lintegral_riesz_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (σ : Measure X) (z : X) {D a h : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hah : a < h) (hball : ∀ r : ℝ, 0 < r → σ (Metric.ball z r) ≤ ENNReal.ofReal (D * r ^ h)) :
    ∫⁻ x, ENNReal.ofReal (dist x z ^ (-a)) ∂σ ≤
      σ univ + ENNReal.ofReal ((2:ℝ) ^ (a + h) * D / (1 - (2:ℝ) ^ (a - h))) := by
  have r1 : (2:ℝ) ^ (a - h) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have r0 : 0 ≤ (2:ℝ) ^ (a - h) := by positivity
  calc ∫⁻ x, ENNReal.ofReal (dist x z ^ (-a)) ∂σ
      ≤ ∫⁻ x, (1 + ∑' k : ℕ, (Metric.ball z (2 * (1/2 : ℝ) ^ k)).indicator
          (fun _ => ENNReal.ofReal ((2:ℝ) ^ a * ((2:ℝ) ^ a) ^ k)) x) ∂σ :=
        lintegral_mono (riesz_le_tsum_balls z ha)
    _ = σ univ + ∫⁻ x, ∑' k : ℕ, (Metric.ball z (2 * (1/2 : ℝ) ^ k)).indicator
          (fun _ => ENNReal.ofReal ((2:ℝ) ^ a * ((2:ℝ) ^ a) ^ k)) x ∂σ := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
    _ ≤ _ := by
        gcongr
        refine (lintegral_le_tsum_indicator σ _ _ (fun k => Metric.isOpen_ball.measurableSet)
          (fun x => le_rfl)).trans ?_
        have term : ∀ k : ℕ, ENNReal.ofReal ((2:ℝ) ^ a * ((2:ℝ) ^ a) ^ k) *
            σ (Metric.ball z (2 * (1/2 : ℝ) ^ k)) ≤
            ENNReal.ofReal ((2:ℝ) ^ (a + h) * D * ((2:ℝ) ^ (a - h)) ^ k) := by
          intro k
          refine (mul_le_mul_left' (hball _ (by positivity)) _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq; congr 1
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (1/2 : ℝ),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2:ℝ) ^ a),
            ← Real.rpow_natCast ((2:ℝ) ^ (a - h)), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), Real.rpow_add (by norm_num),
            show (1/2:ℝ) ^ ((k:ℝ) * h) = 2 ^ (-((k:ℝ) * h)) by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)],
            show (a - h) * (k:ℝ) = a * k + -((k:ℝ) * h) by ring, Real.rpow_add (by norm_num)]
          ring
        refine (ENNReal.tsum_le_tsum term).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one r0 r1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one r0 r1, div_eq_mul_inv]


/-- Riesz energy of a measure with a power bound on balls at almost every center. -/
theorem riesz_energy (σ : Measure E) [IsFiniteMeasure σ] {D a h : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hah : a < h)
    (hball : ∀ᵐ u ∂σ, ∀ r : ℝ, 0 < r → σ (Metric.ball u r) ≤ ENNReal.ofReal (D * r ^ h)) :
    Integrable (fun w : E × E => ‖w.1 - w.2‖ ^ (-a)) (σ.prod σ) ∧
    ∫ w, ‖w.1 - w.2‖ ^ (-a) ∂(σ.prod σ) ≤
      σ.real univ * (σ.real univ + (2:ℝ) ^ (a + h) * D / (1 - (2:ℝ) ^ (a - h))) ∧
    (σ.prod σ) {w | w.1 = w.2} = 0 := by
  set K := (2:ℝ) ^ (a + h) * D / (1 - (2:ℝ) ^ (a - h))
  have K0 : 0 ≤ K := div_nonneg (by positivity)
    (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
  have mf : Measurable (fun w : E × E => ‖w.1 - w.2‖ ^ (-a)) :=
    (measurable_fst.sub measurable_snd).norm.pow_const _
  have pointwise : ∀ᵐ u ∂σ, ∫⁻ u', ENNReal.ofReal (‖u - u'‖ ^ (-a)) ∂σ ≤ σ univ + ENNReal.ofReal K := by
    filter_upwards [hball] with u hu
    refine le_trans (le_of_eq ?_) (lintegral_riesz_le σ u hD ha hah hu)
    congr 1; funext u'; rw [dist_eq_norm, norm_sub_rev]
  have L : ∫⁻ w, ENNReal.ofReal (‖w.1 - w.2‖ ^ (-a)) ∂(σ.prod σ) ≤
      σ univ * (σ univ + ENNReal.ofReal K) := by
    rw [lintegral_prod (fun w : E × E => ENNReal.ofReal (‖w.1 - w.2‖ ^ (-a)))
      (ENNReal.measurable_ofReal.comp mf).aemeasurable]
    calc ∫⁻ u, ∫⁻ u', ENNReal.ofReal (‖(u, u').1 - (u, u').2‖ ^ (-a)) ∂σ ∂σ
        ≤ ∫⁻ u, (σ univ + ENNReal.ofReal K) ∂σ := lintegral_mono_ae pointwise
      _ = _ := by rw [lintegral_const, mul_comm]
  have fin : σ univ * (σ univ + ENNReal.ofReal K) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
  have nn : ∀ w : E × E, 0 ≤ ‖w.1 - w.2‖ ^ (-a) := fun w => Real.rpow_nonneg (norm_nonneg _) _
  have int : Integrable (fun w : E × E => ‖w.1 - w.2‖ ^ (-a)) (σ.prod σ) := by
    refine ⟨mf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ nn)]
    exact L.trans_lt (lt_top_iff_ne_top.2 fin)
  refine ⟨int, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nn) mf.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (L.trans (le_of_eq ?_))
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_add ENNReal.toReal_nonneg K0, ENNReal.ofReal_toReal (measure_ne_top σ univ)]
  · have md : MeasurableSet {w : E × E | w.1 = w.2} := isClosed_diagonal.measurableSet
    rw [Measure.prod_apply md]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    · filter_upwards [hball] with u hu
      have pre : Prod.mk u ⁻¹' {w : E × E | w.1 = w.2} = {u} := by
        ext u'; simp [eq_comm]
      rw [pre]
      apply le_antisymm _ (zero_le _)
      apply ENNReal.le_of_forall_pos_le_add
      intro ε εp _
      have hlim : Filter.Tendsto (fun r : ℝ => D * r ^ h) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 h (Or.inr (by linarith))).tendsto.const_mul D
        simp only [Real.zero_rpow (by linarith : h ≠ 0), mul_zero] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), D * r ^ h < (ε : ℝ) :=
        hlim.eventually_lt_const (by exact_mod_cast εp)
      obtain ⟨r, hr, hr0⟩ := (ev.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
      have r0 : (0:ℝ) < r := hr0
      calc σ {u} ≤ σ (Metric.ball u r) := measure_mono (by simpa using r0)
        _ ≤ ENNReal.ofReal (D * r ^ h) := hu r r0
        _ ≤ 0 + ε := by
          rw [zero_add]; exact (ENNReal.ofReal_le_ofReal hr.le).trans (by simp)


/-! ### Lemma B.1, collision form -/

/-- Collision mass of a finite measure on `ℝ` at scale `δ`. -/
def collision (ν : Measure ℝ) (δ : ℝ) : ℝ := (ν.prod ν).real {w | |w.1 - w.2| < δ}

theorem measurable_gaussEnergy_slopeProj (σ : Measure E) [IsFiniteMeasure σ] (κ : Kernel E ℝ)
    [IsFiniteKernel κ] (v : ℝ≥0) :
    Measurable (fun θ : E => gaussEnergy v ((σ ⊗ₘ κ).map (slopeProj θ))) := by
  have e : ∀ θ, gaussEnergy v ((σ ⊗ₘ κ).map (slopeProj θ)) =
      ∫ ξ, (∫ w, pairPhase κ θ ξ w ∂(σ.prod σ)).re ∂(gaussianReal 0 v) := by
    intro θ; unfold gaussEnergy; congr 1; funext ξ
    rw [← norm_sq_charFun_map_slopeProj σ κ θ ξ, ofReal_re]
  simp_rw [e]
  have m : StronglyMeasurable (fun x : E × ℝ => ∫ w, pairPhase κ x.1 x.2 w ∂(σ.prod σ)) :=
    ((measurable_pairPhase κ).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'
  exact (Complex.continuous_re.measurable.comp m.measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem gaussEnergy_le_mass_sq (v : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    gaussEnergy v ν ≤ ν.real univ ^ 2 := by
  unfold gaussEnergy
  calc ∫ ξ, ‖charFun ν ξ‖ ^ 2 ∂gaussianReal 0 v ≤ ∫ _ξ, ν.real univ ^ 2 ∂gaussianReal 0 v :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (integrable_const _)
          (ae_of_all _ fun ξ => pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2)
    _ = _ := by simp

/-- **Lemma B.1, energy form.** With power bounds on balls for the horizontal law
and for the slices, the direction-averaged Gaussian energy of the projections
decays with exponent `t'/q + (1-ρ)/p`. -/
theorem slice_gain_energy (σ : Measure E) [IsFiniteMeasure σ] (κ : Kernel E ℝ)
    [IsFiniteKernel κ] (hκ1 : ∀ u, κ u univ ≤ 1) (ω : Measure E) [IsProbabilityMeasure ω]
    {p q ρ Cω Dσ Dκ h t' : ℝ} (hpq : p.HolderConjugate q) (hρ : ρ ≤ 1) (hC : 1 ≤ Cω)
    (hω : ∀ e : E, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
      ∫ ξ, ‖charFun ω (ξ • e)‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2))
    (ha : 0 < (1 - ρ) / p) (hah : (1 - ρ) / p < h) (ht' : t' ≤ 1) (hDσ : 0 ≤ Dσ) (hDκ : 0 ≤ Dκ)
    (hσ : ∀ᵐ u ∂σ, ∀ r : ℝ, 0 < r → σ (Metric.ball u r) ≤ ENNReal.ofReal (Dσ * r ^ h))
    (hκ : ∀ u, ∀ᵐ y ∂(κ u), ∀ r : ℝ, 0 < r → κ u (Metric.ball y r) ≤ ENNReal.ofReal (Dκ * r ^ t'))
    (v : ℝ≥0) (hv : 0 < (v:ℝ)) :
    ∫ θ, gaussEnergy v ((σ ⊗ₘ κ).map (slopeProj θ)) ∂ω ≤
      Cω ^ (1/p) * (8 * Dκ) ^ (1/q) *
        (σ.real univ * (σ.real univ + (2:ℝ) ^ ((1 - ρ) / p + h) * Dσ / (1 - (2:ℝ) ^ ((1 - ρ) / p - h)))) *
        (v:ℝ) ^ (-(t' / q + (1 - ρ) / p) / 2) := by
  set a := (1 - ρ) / p
  obtain ⟨int, bnd, diag⟩ := riesz_energy σ hDσ ha hah hσ
  have hq : 0 < q := hpq.symm.pos
  have slice : ∀ u, gaussEnergy v (κ u) ≤ 8 * Dκ * (v:ℝ) ^ (-t' / 2) := fun u => by
    refine (gaussEnergy_le_of_ball (κ u) hDκ ht' (hκ u) v hv).trans ?_
    have : (κ u).real univ ≤ 1 := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hκ1 u)
    exact mul_le_of_le_one_right (by positivity) this
  have core := averaged_gaussEnergy_le σ κ hκ1 ω hpq hρ hC hω v hv slice diag int bnd
  refine core.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (NNReal.coe_nonneg v)]
  have e : (v:ℝ) ^ (-t' / 2 * (1 / q)) * (v:ℝ) ^ (-a / 2) = (v:ℝ) ^ (-(t' / q + a) / 2) := by
    rw [← Real.rpow_add hv]; congr 1; ring
  rw [← e]; ring

theorem half_pow_rpow (l : ℕ) (c : ℝ) : ((1/2 : ℝ) ^ l) ^ c = ((2:ℝ) ^ (-c)) ^ l := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

theorem four_pow_rpow (l : ℕ) (c : ℝ) : ((4:ℝ) ^ l) ^ (-c / 2) = ((2:ℝ) ^ (-c)) ^ l := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast, show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  congr 2; ring

/-- **Lemma B.1, collision form.** For almost every direction the collision mass
of the projection at the dyadic scales eventually decays with any exponent
below `t'/q + (1-ρ)/p`. -/
theorem slice_gain_collision (σ : Measure E) [IsFiniteMeasure σ] (κ : Kernel E ℝ)
    [IsFiniteKernel κ] (hκ1 : ∀ u, κ u univ ≤ 1) (ω : Measure E) [IsProbabilityMeasure ω]
    {p q ρ Cω Dσ Dκ h t' s : ℝ} (hpq : p.HolderConjugate q) (hρ : ρ ≤ 1) (hC : 1 ≤ Cω)
    (hω : ∀ e : E, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
      ∫ ξ, ‖charFun ω (ξ • e)‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2))
    (ha : 0 < (1 - ρ) / p) (hah : (1 - ρ) / p < h) (ht' : t' ≤ 1) (hDσ : 0 ≤ Dσ) (hDκ : 0 ≤ Dκ)
    (hσ : ∀ᵐ u ∂σ, ∀ r : ℝ, 0 < r → σ (Metric.ball u r) ≤ ENNReal.ofReal (Dσ * r ^ h))
    (hκ : ∀ u, ∀ᵐ y ∂(κ u), ∀ r : ℝ, 0 < r → κ u (Metric.ball y r) ≤ ENNReal.ofReal (Dκ * r ^ t'))
    (hs : s < t' / q + (1 - ρ) / p) :
    ∀ᵐ θ ∂ω, ∀ᶠ l : ℕ in atTop,
      collision ((σ ⊗ₘ κ).map (slopeProj θ)) ((1/2 : ℝ) ^ l) ≤ ((1/2 : ℝ) ^ l) ^ s := by
  set s0 := t' / q + (1 - ρ) / p
  set K := Cω ^ (1/p) * (8 * Dκ) ^ (1/q) *
        (σ.real univ * (σ.real univ + (2:ℝ) ^ ((1 - ρ) / p + h) * Dσ / (1 - (2:ℝ) ^ ((1 - ρ) / p - h))))
  have hq : 0 < q := hpq.symm.pos
  have K0 : 0 ≤ K := by
    have : (2:ℝ) ^ ((1 - ρ) / p - h) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have : 0 ≤ 1 - (2:ℝ) ^ ((1 - ρ) / p - h) := by linarith
    positivity
  let f (θ : E) := gaussEnergy ⟨4 ^ 0, by positivity⟩ ((σ ⊗ₘ κ).map (slopeProj θ))
  let v (l : ℕ) : ℝ≥0 := ⟨((1/2 : ℝ) ^ l)⁻¹ ^ 2, by positivity⟩
  let F (l : ℕ) (θ : E) := gaussEnergy (v l) ((σ ⊗ₘ κ).map (slopeProj θ))
  let ε (l : ℕ) : ℝ := Real.exp (-(1/2)) * ((1/2 : ℝ) ^ l) ^ s
  let A (l : ℕ) := {θ : E | ε l ≤ F l θ}
  have vl : ∀ l, ((v l : ℝ≥0) : ℝ) = 4 ^ l := fun l => by
    simp only [v, NNReal.coe_mk, one_div, inv_pow, inv_inv]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have Fint : ∀ l, Integrable (F l) ω := fun l =>
    integrable_of_norm_le (measurable_gaussEnergy_slopeProj σ κ (v l)).aestronglyMeasurable
      (((σ ⊗ₘ κ).map (slopeProj (0:E))).real univ ^ 2) fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussEnergy_nonneg _ _)]
        refine (gaussEnergy_le_mass_sq _ _).trans (le_of_eq ?_)
        rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_slopeProj' _) MeasurableSet.univ,
          Measure.map_apply (measurable_slopeProj' _) MeasurableSet.univ, preimage_univ, preimage_univ]
  have mass : ∀ l, ω (A l) ≤ ENNReal.ofReal (Real.exp (1/2) * K * ((2:ℝ) ^ (s - s0)) ^ l) := by
    intro l
    have markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun θ => gaussEnergy_nonneg _ _)
      (Fint l) (ε l)
    have E := slice_gain_energy σ κ hκ1 ω hpq hρ hC hω ha hah ht' hDσ hDκ hσ hκ (v l)
      (by rw [vl]; positivity)
    have εp : 0 < ε l := by positivity
    have hreal : ω.real (A l) ≤ Real.exp (1/2) * K * ((2:ℝ) ^ (s - s0)) ^ l := by
      rw [← le_div_iff₀' εp] at markov
      refine (markov.trans (div_le_div_of_nonneg_right E εp.le)).trans (le_of_eq ?_)
      simp only [ε, vl]
      rw [half_pow_rpow, four_pow_rpow, Real.exp_neg,
        show (2:ℝ) ^ (s - s0) = 2 ^ (-s0) / 2 ^ (-s) by rw [← Real.rpow_sub (by norm_num)]; ring_nf,
        div_pow]
      have h1 : (0:ℝ) < ((2:ℝ) ^ (-s)) ^ l := by positivity
      have h2 : (0:ℝ) < Real.exp (1/2) := Real.exp_pos _
      simp only [K, s0]
      field_simp
      ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top ω (A l))]
    exact ENNReal.ofReal_le_ofReal hreal
  have r1 : (2:ℝ) ^ (s - s0) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have sum : ∑' l, ω (A l) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum mass)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity)
      ((summable_geometric_of_lt_one (by positivity) r1).mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_not_mem sum] with θ hθ
  filter_upwards [hθ] with l hl
  simp only [A, mem_setOf_eq, not_le] at hl
  have col := collision_le_gaussEnergy ((σ ⊗ₘ κ).map (slopeProj θ)) (by positivity : (0:ℝ) < (1/2) ^ l)
  have : (⟨((1/2 : ℝ) ^ l)⁻¹ ^ 2, by positivity⟩ : ℝ≥0) = v l := rfl
  rw [this] at col
  unfold collision
  calc _ ≤ Real.exp (1/2) * F l θ := col
    _ ≤ Real.exp (1/2) * ε l := mul_le_mul_of_nonneg_left hl.le (by positivity)
    _ = _ := by simp only [ε]; rw [← mul_assoc, ← Real.exp_add]; norm_num

end Takagi
