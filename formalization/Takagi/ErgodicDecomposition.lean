import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Ergodic decomposition

For a measure-preserving map of a compact metric space, the regular
conditional law given the σ-algebra of strictly invariant Borel sets is an
ergodic decomposition.

* `condExpKernel_ae_map_eq`: almost every conditional law is invariant.
* `birkhoffAverage_tendsto_condExp`: the mean ergodic theorem, with limit
  the conditional expectation on the invariant σ-algebra, in `L¹`.
* `ae_ergodic_condExpKernel`: almost every conditional law is ergodic.
* `exists_ergodic_decomposition`: the packaged decomposition.

Only Mathlib is used. The file has no project imports. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology InnerProductSpace

/-! ### Disintegration along the diagonal -/

section Diagonal
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Integrating a function of the conditioning point and the sampled point
against the conditional kernel recovers the diagonal integral. -/
theorem condExpKernel_lintegral_diag (hm : m ≤ mΩ) {G : Ω × Ω → ℝ≥0∞}
    (hG : Measurable[m.prod mΩ] G) :
    ∫⁻ e, ∫⁻ x, G (e,x) ∂condExpKernel μ m e ∂μ = ∫⁻ x, G (x,x) ∂μ := by
  have inner : Measurable[m] (fun e => ∫⁻ x, G (e,x) ∂condExpKernel μ m e) :=
    hG.lintegral_kernel_prod_right' (κ := condExpKernel μ m)
  have hg : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) (fun ω => (id ω, id ω)) :=
    (measurable_id'' hm).prodMk measurable_id
  rw [← lintegral_trim hm inner, ← Measure.lintegral_compProd hG, compProd_trim_condExpKernel hm,
    @lintegral_map Ω (Ω × Ω) mΩ (m.prod mΩ) μ G (fun ω => (id ω, id ω)) hG hg]
  try rfl

end Diagonal

/-! ### Invariant σ-algebra -/

section Invariants
variable {X : Type*} [mX : MeasurableSpace X] {T : X → X} {P : Measure X}

/-- An invariant function under the invariant σ-algebra is pointwise invariant. -/
theorem comp_eq_of_measurable_invariants {h : X → ℝ}
    (hh : Measurable[MeasurableSpace.invariants T] h) : h ∘ T = h := by
  funext x
  have := (hh (measurableSet_singleton (h x))).2
  have hx : x ∈ T ⁻¹' (h ⁻¹' {h x}) := by rw [this]; rfl
  exact hx

/-- An almost everywhere invariant real function agrees almost everywhere
with a function measurable for the invariant σ-algebra. -/
theorem aestronglyMeasurable_invariants_of_comp_ae_eq (mT : Measurable T)
    (hP : MeasurePreserving T P P) {f : X → ℝ} (mf : Measurable f) (inv : f ∘ T =ᵐ[P] f) :
    AEStronglyMeasurable[MeasurableSpace.invariants T] f P := by
  have iter : ∀ n : ℕ, f ∘ T^[n] =ᵐ[P] f := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun x => rfl
    | succ n ih =>
      have h1 : (f ∘ T) ∘ T^[n] =ᵐ[P] f ∘ T^[n] := (hP.iterate n).quasiMeasurePreserving.ae_eq_comp inv
      have e : f ∘ T^[n+1] = (f ∘ T) ∘ T^[n] := by
        funext x; simp only [Function.comp_apply, Function.iterate_succ_apply']
      rw [e]; exact h1.trans ih
  let g : X → ℝ := fun x => limsup (fun n => f (T^[n] x)) atTop
  have mg : Measurable g := Measurable.limsup fun n => mf.comp (mT.iterate n)
  have ginv : g ∘ T = g := by
    funext x
    have shift : (fun n => f (T^[n] (T x))) = fun n => f (T^[n+1] x) := by
      funext n; rw [Function.iterate_succ_apply]
    change limsup (fun n => f (T^[n] (T x))) atTop = limsup (fun n => f (T^[n] x)) atTop
    rw [shift]
    exact limsup_nat_add (fun n => f (T^[n] x)) 1
  have mgI : Measurable[MeasurableSpace.invariants T] g :=
    MeasurableSpace.measurable_invariants_dom.2 ⟨mg, fun s _ => by rw [ginv]⟩
  refine ⟨g, mgI.stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.2 iter] with x hx
  have const : (fun n => f (T^[n] x)) = fun _ => f x := funext fun n => hx n
  change f x = limsup (fun n => f (T^[n] x)) atTop
  rw [const, limsup_const]

end Invariants

/-! ### Invariance of the conditional laws -/

section KernelInvariance
variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {T : X → X}
  {P : Measure X} [IsProbabilityMeasure P]

private theorem compProd_rectangle (hI : MeasurableSpace.invariants T ≤ mX)
    {A B : Set X} (hA : MeasurableSet[MeasurableSpace.invariants T] A) (hB : MeasurableSet B) :
    ((P.trim hI) ⊗ₘ condExpKernel P (MeasurableSpace.invariants T)) (A ×ˢ B) = P (A ∩ B) := by
  rw [compProd_trim_condExpKernel hI,
    Measure.map_apply ((measurable_id'' hI).prodMk measurable_id) (hA.prod hB)]
  try rfl

/-- Almost every conditional law given the invariant σ-algebra is invariant. -/
theorem condExpKernel_ae_map_eq (mT : Measurable T) (hP : MeasurePreserving T P P) :
    ∀ᵐ e ∂P, (condExpKernel P (MeasurableSpace.invariants T) e).map T =
      condExpKernel P (MeasurableSpace.invariants T) e := by
  have hI : MeasurableSpace.invariants T ≤ mX := MeasurableSpace.invariants_le T
  let κ := condExpKernel P (MeasurableSpace.invariants T)
  haveI : IsMarkovKernel κ :=
    inferInstanceAs (IsMarkovKernel (condExpKernel P (MeasurableSpace.invariants T)))
  haveI : IsMarkovKernel (κ.map T) := Kernel.IsMarkovKernel.map κ mT
  have eq : (P.trim hI) ⊗ₘ κ = (P.trim hI) ⊗ₘ (κ.map T) := by
    apply MeasureTheory.ext_of_generate_finite _
      (@generateFrom_prod X X (MeasurableSpace.invariants T) mX).symm
      (@isPiSystem_prod X X (MeasurableSpace.invariants T) mX)
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      change MeasurableSet[MeasurableSpace.invariants T] A at hA
      change MeasurableSet B at hB
      rw [compProd_rectangle hI hA hB, Measure.compProd_apply_prod hA hB]
      have hTB : MeasurableSet (T ⁻¹' B) := mT hB
      have step : ∫⁻ a in A, (κ.map T) a B ∂(P.trim hI) = ∫⁻ a in A, κ a (T ⁻¹' B) ∂(P.trim hI) := by
        apply setLIntegral_congr_fun hA
        exact Eventually.of_forall fun a _ => Kernel.map_apply' κ mT a hB
      rw [step, ← Measure.compProd_apply_prod hA hTB, compProd_rectangle hI hA hTB]
      have : A ∩ T ⁻¹' B = T ⁻¹' (A ∩ B) := by rw [preimage_inter, hA.2]
      rw [this, hP.measure_preimage ((hI _ hA).inter hB).nullMeasurableSet]
    · rw [Measure.compProd_apply_univ, Measure.compProd_apply_univ]
  have ae := Kernel.ae_eq_of_compProd_eq eq
  refine ae_of_ae_trim hI (ae.mono fun e he => ?_)
  rw [← Kernel.map_apply κ mT e]
  exact he.symm

end KernelInvariance

/-! ### The mean ergodic theorem on the invariant σ-algebra -/

section MeanErgodic
variable {X : Type*} [mX : MeasurableSpace X] {T : X → X} {P : Measure X} [IsProbabilityMeasure P]

/-- The Koopman operator on square integrable functions. -/
noncomputable def koopman (hP : MeasurePreserving T P P) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (Lp.compMeasurePreservingₗᵢ ℝ T hP).toContinuousLinearMap

theorem koopman_norm_le (hP : MeasurePreserving T P P) : ‖koopman hP‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

theorem koopman_coeFn (hP : MeasurePreserving T P P) (g : Lp ℝ 2 P) :
    (koopman hP g : X → ℝ) =ᵐ[P] (g : X → ℝ) ∘ T :=
  Lp.coeFn_compMeasurePreserving g hP

theorem koopman_iterate_coeFn (hP : MeasurePreserving T P P) (g : Lp ℝ 2 P) (k : ℕ) :
    (((koopman hP)^[k] g : Lp ℝ 2 P) : X → ℝ) =ᵐ[P] (g : X → ℝ) ∘ T^[k] := by
  induction k with
  | zero => exact Eventually.of_forall fun x => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (koopman_coeFn hP _).trans ?_
    refine (hP.quasiMeasurePreserving.ae_eq_comp ih).trans (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, Function.iterate_succ_apply]

theorem birkhoffAverage_congr_ae (hP : MeasurePreserving T P P) {f g : X → ℝ} (h : f =ᵐ[P] g)
    (n : ℕ) : birkhoffAverage ℝ T f n =ᵐ[P] birkhoffAverage ℝ T g n := by
  filter_upwards [ae_all_iff.2 fun k => (hP.iterate k).quasiMeasurePreserving.ae_eq_comp h] with x hx
  simp only [birkhoffAverage, birkhoffSum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hx k

theorem koopman_birkhoffAverage_coeFn (hP : MeasurePreserving T P P) (g : Lp ℝ 2 P) (n : ℕ) :
    ((birkhoffAverage ℝ (koopman hP) id n g : Lp ℝ 2 P) : X → ℝ) =ᵐ[P]
      birkhoffAverage ℝ T (g : X → ℝ) n := by
  have sum : ∀ N : ℕ, ((∑ k ∈ Finset.range N, (koopman hP)^[k] g : Lp ℝ 2 P) : X → ℝ) =ᵐ[P]
      fun x => ∑ k ∈ Finset.range N, (g : X → ℝ) (T^[k] x) := by
    intro N
    induction N with
    | zero => simpa using (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P))
    | succ N ih =>
      rw [Finset.sum_range_succ]
      refine (Lp.coeFn_add _ _).trans ?_
      filter_upwards [ih, koopman_iterate_coeFn hP g N] with x h1 h2
      simp only [Pi.add_apply, h1, h2, Function.comp_apply, Finset.sum_range_succ]
  simp only [birkhoffAverage, birkhoffSum, id]
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [sum n] with x hx
  simp only [Pi.smul_apply, hx, birkhoffAverage, birkhoffSum]

theorem mem_eqLocus_of_mem_lpMeas (hP : MeasurePreserving T P P) {v : Lp ℝ 2 P}
    (hv : v ∈ lpMeas ℝ ℝ (MeasurableSpace.invariants T) 2 P) :
    v ∈ LinearMap.eqLocus (koopman hP) 1 := by
  rw [LinearMap.mem_eqLocus, ContinuousLinearMap.one_apply]
  obtain ⟨h, hsm, hvh⟩ := mem_lpMeas_iff_aestronglyMeasurable.1 hv
  have hinv : h ∘ T = h := comp_eq_of_measurable_invariants hsm.measurable
  apply Lp.ext
  refine (koopman_coeFn hP v).trans ?_
  refine (hP.quasiMeasurePreserving.ae_eq_comp hvh).trans ?_
  rw [hinv]; exact hvh.symm

theorem mem_lpMeas_of_mem_eqLocus (mT : Measurable T) (hP : MeasurePreserving T P P)
    {w : Lp ℝ 2 P} (hw : w ∈ LinearMap.eqLocus (koopman hP) 1) :
    w ∈ lpMeas ℝ ℝ (MeasurableSpace.invariants T) 2 P := by
  rw [LinearMap.mem_eqLocus, ContinuousLinearMap.one_apply] at hw
  apply mem_lpMeas_iff_aestronglyMeasurable.2
  apply aestronglyMeasurable_invariants_of_comp_ae_eq mT hP (Lp.stronglyMeasurable w).measurable
  have := koopman_coeFn hP w
  rw [hw] at this
  exact this.symm

/-- The projection onto the fixed vectors of the Koopman operator is the
conditional expectation on the invariant σ-algebra. -/
theorem koopman_projection_eq_condExpL2 (mT : Measurable T) (hP : MeasurePreserving T P P)
    (g : Lp ℝ 2 P) :
    ((LinearMap.eqLocus (koopman hP) 1).orthogonalProjection g : Lp ℝ 2 P) =
      (condExpL2 ℝ ℝ (MeasurableSpace.invariants_le T) g : Lp ℝ 2 P) := by
  have hI : MeasurableSpace.invariants T ≤ mX := MeasurableSpace.invariants_le T
  haveI : Fact (MeasurableSpace.invariants T ≤ mX) := ⟨hI⟩
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · exact mem_eqLocus_of_mem_lpMeas hP (condExpL2 ℝ ℝ hI g).2
  · intro w hw
    have hw' := mem_lpMeas_of_mem_eqLocus mT hP hw
    exact Submodule.orthogonalProjection_inner_eq_zero (K := lpMeas ℝ ℝ (MeasurableSpace.invariants T) 2 P) g w hw'

/-- The mean ergodic theorem: Birkhoff averages converge in `L¹` to the
conditional expectation on the invariant σ-algebra. -/
theorem birkhoffAverage_tendsto_condExp (mT : Measurable T) (hP : MeasurePreserving T P P)
    {f : X → ℝ} (hf : MemLp f 2 P) :
    Tendsto (fun n => eLpNorm (fun x => birkhoffAverage ℝ T f n x -
      (P[f|MeasurableSpace.invariants T]) x) 1 P) atTop (𝓝 0) := by
  have hI : MeasurableSpace.invariants T ≤ mX := MeasurableSpace.invariants_le T
  have met := (koopman hP).tendsto_birkhoffAverage_orthogonalProjection (koopman_norm_le hP)
    (hf.toLp f)
  rw [koopman_projection_eq_condExpL2 mT hP (hf.toLp f)] at met
  set v : Lp ℝ 2 P := (condExpL2 ℝ ℝ hI (hf.toLp f) : Lp ℝ 2 P) with hv
  have lim0 : Tendsto (fun n => birkhoffAverage ℝ (koopman hP) id n (hf.toLp f) - v) atTop (𝓝 0) := by
    have := met.sub_const v
    rwa [sub_self] at this
  have enorm : Tendsto (fun n => ‖birkhoffAverage ℝ (koopman hP) id n (hf.toLp f) - v‖ₑ)
      atTop (𝓝 0) := by
    have := (continuous_enorm.tendsto (0 : Lp ℝ 2 P)).comp lim0
    rwa [enorm_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds enorm (fun n => zero_le _)
    (fun n => ?_)
  rw [Lp.enorm_def]
  have ae : (fun x => birkhoffAverage ℝ T f n x - (P[f|MeasurableSpace.invariants T]) x) =ᵐ[P]
      ((birkhoffAverage ℝ (koopman hP) id n (hf.toLp f) - v : Lp ℝ 2 P) : X → ℝ) := by
    filter_upwards [Lp.coeFn_sub (birkhoffAverage ℝ (koopman hP) id n (hf.toLp f)) v,
      koopman_birkhoffAverage_coeFn hP (hf.toLp f) n, birkhoffAverage_congr_ae hP hf.coeFn_toLp n,
      hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) hI] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, hv, h4]
  rw [eLpNorm_congr_ae ae]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable _)

end MeanErgodic

/-! ### Ergodicity of the conditional laws -/

section Components
variable {X : Type*} [MetricSpace X] [CompactSpace X] [mX : MeasurableSpace X] [BorelSpace X]
  {T : X → X} {P : Measure X} [IsProbabilityMeasure P]

theorem cm_bound (f : C(X,ℝ)) (x : X) : f x ∈ Icc (-‖f‖) ‖f‖ :=
  abs_le.1 (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)

theorem cm_integrable (f : C(X,ℝ)) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x => f x) μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integration against a finite measure is continuous on continuous functions. -/
theorem continuous_integral_cm (ν : Measure X) [IsFiniteMeasure ν] :
    Continuous fun f : C(X,ℝ) => ∫ x, f x ∂ν := by
  apply LipschitzWith.continuous (K := (ν.real univ).toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, ← integral_sub (cm_integrable f ν) (cm_integrable g ν),
    Real.coe_toNNReal _ measureReal_nonneg, mul_comm]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun x => by
    rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist x

private theorem continuous_setIntegral_sub (ν : Measure X) [IsFiniteMeasure ν] (A : Set X) :
    Continuous fun f : C(X,ℝ) => ∫ x in A, f x ∂ν - (ν.real A) * ∫ x, f x ∂ν :=
  (continuous_integral_cm (ν.restrict A)).sub (continuous_const.mul (continuous_integral_cm ν))

/-- On a strictly invariant set, set integrals of Birkhoff averages are unchanged. -/
private theorem setIntegral_birkhoffAverage {ν : Measure X} [IsFiniteMeasure ν]
    (mp : MeasurePreserving T ν ν) {A : Set X} (hA : MeasurableSet A) (hTA : T ⁻¹' A = A)
    (f : C(X,ℝ)) {n : ℕ} (hn : 0 < n) :
    ∫ x in A, birkhoffAverage ℝ T f n x ∂ν = ∫ x in A, f x ∂ν := by
  have each (k : ℕ) : ∫ x in A, f (T^[k] x) ∂ν = ∫ x in A, f x ∂ν := by
    have hk : T^[k] ⁻¹' A = A := Function.IsFixedPt.preimage_iterate hTA k
    rw [← integral_indicator hA, ← integral_indicator hA]
    have ind : A.indicator (fun x => f (T^[k] x)) =
        fun x => A.indicator (fun y => f y) (T^[k] x) := by
      funext x
      have := Set.indicator_comp_right (s := A) (T^[k]) (g := fun y => f y) (x := x)
      rw [hk] at this
      exact this
    have sm : StronglyMeasurable (A.indicator fun y => f y) :=
      f.continuous.stronglyMeasurable.indicator hA
    rw [ind, ← integral_map (mp.iterate k).aemeasurable sm.aestronglyMeasurable,
      (mp.iterate k).map_eq]
  have intk (k : ℕ) : Integrable (fun x => f (T^[k] x)) (ν.restrict A) :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp (mp.iterate k).measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => f.norm_coe_le_norm _)
  simp only [birkhoffAverage, birkhoffSum]
  rw [integral_smul, integral_finset_sum _ (fun k _ => intk k)]
  simp_rw [each]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

/-- Almost every conditional law given the invariant σ-algebra is ergodic. -/
theorem ae_ergodic_condExpKernel (mT : Measurable T) (hP : MeasurePreserving T P P) :
    ∀ᵐ e ∂P, Ergodic T (condExpKernel P (MeasurableSpace.invariants T) e) := by
  have hI : MeasurableSpace.invariants T ≤ mX := MeasurableSpace.invariants_le T
  let κ := condExpKernel P (MeasurableSpace.invariants T)
  haveI : IsMarkovKernel κ :=
    inferInstanceAs (IsMarkovKernel (condExpKernel P (MeasurableSpace.invariants T)))
  obtain ⟨tests, dense⟩ := exists_dense_seq C(X, ℝ)
  let c (j : ℕ) (e : X) : ℝ := ∫ x, tests j x ∂κ e
  have mc (j : ℕ) : StronglyMeasurable[MeasurableSpace.invariants T] (c j) :=
    (tests j).continuous.stronglyMeasurable.integral_condExpKernel
  let avg (j n : ℕ) : X → ℝ := birkhoffAverage ℝ T (tests j) n
  have mavg (j n : ℕ) : Measurable (avg j n) := by
    simp only [avg, birkhoffAverage, birkhoffSum]
    exact (Finset.measurable_sum _ fun k _ =>
      (tests j).continuous.measurable.comp (mT.iterate k)).const_smul ((n:ℝ)⁻¹)
  let D (j n : ℕ) (e : X) : ℝ≥0∞ := ∫⁻ x, ‖avg j n x - c j e‖ₑ ∂κ e
  have mG (j n : ℕ) : Measurable[(MeasurableSpace.invariants T).prod mX]
      (fun p : X × X => ‖avg j n p.2 - c j p.1‖ₑ) :=
    measurable_enorm.comp' (((mavg j n).comp (@measurable_snd X X (MeasurableSpace.invariants T) mX)).sub
      ((mc j).measurable.comp (@measurable_fst X X (MeasurableSpace.invariants T) mX)))
  have mDI (j n : ℕ) : Measurable[MeasurableSpace.invariants T] (D j n) :=
    (mG j n).lintegral_kernel_prod_right' (κ := κ)
  have mD (j n : ℕ) : Measurable (D j n) := (mDI j n).mono hI le_rfl
  have small (j : ℕ) : ∀ᵐ e ∂P, liminf (fun n => D j n e) atTop = 0 := by
    have total (n : ℕ) : ∫⁻ e, D j n e ∂P =
        eLpNorm (fun x => avg j n x - (P[tests j|MeasurableSpace.invariants T]) x) 1 P := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      have diag := condExpKernel_lintegral_diag (μ := P) hI (mG j n)
      change ∫⁻ e, ∫⁻ x, ‖avg j n x - c j e‖ₑ ∂κ e ∂P = _
      rw [diag]
      apply lintegral_congr_ae
      have ce := condExp_ae_eq_integral_condExpKernel (μ := P) hI (cm_integrable (tests j) P)
      filter_upwards [ce] with x hx
      rw [hx]
    have lim : Tendsto (fun n => ∫⁻ e, D j n e ∂P) atTop (𝓝 0) := by
      simp_rw [total]
      exact birkhoffAverage_tendsto_condExp mT hP
        (memLp_of_bounded (Eventually.of_forall (cm_bound (tests j)))
          (tests j).continuous.aestronglyMeasurable 2)
    have fatou := lintegral_liminf_le (μ := P) (mD j)
    rw [lim.liminf_eq] at fatou
    have zero : ∫⁻ e, liminf (fun n => D j n e) atTop ∂P = 0 := le_antisymm fatou (zero_le _)
    exact (lintegral_eq_zero_iff (Measurable.liminf (mD j))).1 zero
  filter_upwards [condExpKernel_ae_map_eq mT hP, ae_all_iff.2 small] with e hinv hsmall
  let ν := κ e
  haveI : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (condExpKernel P (MeasurableSpace.invariants T) e))
  have mp : MeasurePreserving T ν ν := ⟨mT, hinv⟩
  refine ⟨mp, ⟨fun A hA hTA => ?_⟩⟩
  have factor (j : ℕ) : ∫ x in A, tests j x ∂ν = ν.real A * c j e := by
    have bound : ∀ᶠ n in atTop,
        ‖∫ x in A, tests j x ∂ν - ν.real A * c j e‖ₑ ≤ D j n e := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have eq : ∫ x in A, tests j x ∂ν - ν.real A * c j e =
          ∫ x in A, (avg j n x - c j e) ∂ν := by
        rw [integral_sub, setIntegral_const, smul_eq_mul,
          setIntegral_birkhoffAverage mp hA hTA (tests j) hn]
        · exact (integrable_const ‖tests j‖).mono' (mavg j n).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              simp only [avg, birkhoffAverage, birkhoffSum, smul_eq_mul, norm_mul, norm_inv,
                Real.norm_natCast]
              rcases Nat.eq_zero_or_pos n with h | h
              · simp [h]
              · rw [inv_mul_le_iff₀ (by exact_mod_cast h)]
                calc ‖∑ k ∈ Finset.range n, tests j (T^[k] x)‖
                    ≤ ∑ k ∈ Finset.range n, ‖tests j (T^[k] x)‖ := norm_sum_le _ _
                  _ ≤ ∑ k ∈ Finset.range n, ‖tests j‖ :=
                      Finset.sum_le_sum fun k _ => (tests j).norm_coe_le_norm _
                  _ = n * ‖tests j‖ := by simp)
        · exact integrable_const _
      rw [eq]
      exact (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_le_lintegral _ _)
    have le0 := le_liminf_of_le (by isBoundedDefault) bound
    rw [hsmall j, nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at le0
    exact le0
  have all (f : C(X,ℝ)) : ∫ x in A, f x ∂ν - ν.real A * ∫ x, f x ∂ν = 0 := by
    apply dense.induction_on (p := fun f : C(X,ℝ) => ∫ x in A, f x ∂ν - ν.real A * ∫ x, f x ∂ν = 0) f
      (isClosed_eq (continuous_setIntegral_sub ν A) continuous_const)
    intro j
    exact sub_eq_zero.2 (factor j)
  have meas : ν.restrict A = (ν A).toNNReal • ν := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal,
      ← measureReal_def]
    exact sub_eq_zero.1 (all f.toContinuousMap)
  have sq : ν A = ν A * ν A := by
    have := congrArg (fun μ : Measure X => μ A) meas
    simp only [Measure.restrict_apply hA, inter_self, Measure.smul_apply, ENNReal.smul_def,
      smul_eq_mul, ENNReal.coe_toNNReal (measure_ne_top ν A)] at this
    exact this
  apply eventuallyConst_set.2
  rcases eq_or_ne (ν A) 0 with h0 | h0
  · exact Or.inr (measure_zero_iff_ae_nmem.1 h0)
  · have h1 : ν A = 1 := by
      have : ν A * 1 = ν A * ν A := by rw [mul_one]; exact sq
      exact ((ENNReal.mul_right_inj h0 (measure_ne_top ν A)).1 this).symm
    left
    exact mem_ae_iff.2 ((prob_compl_eq_zero_iff hA).2 h1)

/-- The conditional law given the invariant σ-algebra, as a Borel kernel. -/
noncomputable def ergodicKernel (T : X → X) (P : Measure X) [IsProbabilityMeasure P] : Kernel X X :=
  Kernel.comap (condExpKernel P (MeasurableSpace.invariants T)) id
    (measurable_id'' (MeasurableSpace.invariants_le T))

instance (T : X → X) (P : Measure X) [IsProbabilityMeasure P] :
    IsMarkovKernel (ergodicKernel T P) := by
  unfold ergodicKernel; infer_instance

theorem ergodicKernel_apply (e : X) :
    ergodicKernel T P e = condExpKernel P (MeasurableSpace.invariants T) e := rfl

/-- The mixture of the conditional laws is the original law. -/
theorem ergodicKernel_comp : ergodicKernel T P ∘ₘ P = P := by
  have hI : MeasurableSpace.invariants T ≤ mX := MeasurableSpace.invariants_le T
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  have mG : Measurable[(MeasurableSpace.invariants T).prod mX]
      (fun p : X × X => s.indicator (fun _ => (1 : ℝ≥0∞)) p.2) :=
    (measurable_const.indicator hs).comp (@measurable_snd X X (MeasurableSpace.invariants T) mX)
  have diag := condExpKernel_lintegral_diag (μ := P) hI mG
  simp only [lintegral_indicator_const hs, one_mul] at diag
  exact diag

/-- Integrals against the conditional laws are conditional expectations. -/
theorem ergodicKernel_integral_ae_eq {f : X → ℝ} (hf : Integrable f P) :
    (fun e => ∫ x, f x ∂ergodicKernel T P e) =ᵐ[P] P[f|MeasurableSpace.invariants T] :=
  (condExp_ae_eq_integral_condExpKernel (MeasurableSpace.invariants_le T) hf).symm

/-- **Ergodic decomposition.** For a measure-preserving map of a compact
metric space, the conditional laws given the invariant σ-algebra are almost
surely ergodic and average to the original law. -/
theorem exists_ergodic_decomposition (mT : Measurable T) (hP : MeasurePreserving T P P) :
    ∃ C : Kernel X X, IsMarkovKernel C ∧ C ∘ₘ P = P ∧ (∀ᵐ e ∂P, Ergodic T (C e)) ∧
      ∀ f : X → ℝ, Integrable f P →
        (fun e => ∫ x, f x ∂C e) =ᵐ[P] P[f|MeasurableSpace.invariants T] :=
  ⟨ergodicKernel T P, inferInstance, ergodicKernel_comp, ae_ergodic_condExpKernel mT hP,
    fun _ hf => ergodicKernel_integral_ae_eq hf⟩

end Components

end Takagi
