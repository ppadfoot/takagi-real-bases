import Takagi.StationaryWindows
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Probability.ConditionalProbability

/-! Ergodicity of physical Haar at every base greater than one. The
window law for every starting point of the physical group gives pointwise
time averages at Haar-typical phases by translation and Fubini. Applying the
same averages on a strictly invariant set gives the Haar zero-one law. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction

local instance (b : ℝ) : MeasurableSpace (orbitGroup b) := borel _
local instance (b : ℝ) : BorelSpace (orbitGroup b) := ⟨rfl⟩

private def testWindow (k : ℕ) := Finset.Ico (windowStart 2 k) (windowStop 1 k)

/-- Average over the physical window with A = 2 and B = 1. -/
def orbitAverage (f : PhaseSpace →ᵇ ℝ) (k : ℕ) (V : PhaseSpace) :=
  ((testWindow k).card : ℝ)⁻¹ * ∑ j ∈ testWindow k, f (phaseShift^[j] V)

theorem orbitAverage_cont (f : PhaseSpace →ᵇ ℝ) (k : ℕ) : Continuous (orbitAverage f k) :=
  continuous_const.mul (continuous_finset_sum _ (fun j _ => f.continuous.comp (phaseShift.continuous.iterate j)))

theorem iterate_physical {b : ℝ} (hb : b≠0) (V : PhaseSpace) (x : ℝ) (j : ℕ) :
    phaseShift^[j] (V+translationOrbit b x) = physicalPhase b V x j := by
  induction j with
  | zero =>
    ext k
    simp [physicalPhase]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    funext k
    change V (k+1+j)+((b^(k+1)*(b^j*x):ℝ):PhaseCircle) =
      V (k+((j+1:ℕ):ℤ))+((b^k*(b^(j+1)*x):ℝ):PhaseCircle)
    rw [zpow_add_one₀ hb,pow_succ]
    push_cast; ring_nf

private lemma orbitAverage_bdd (f : PhaseSpace →ᵇ ℝ) (k : ℕ) (V : PhaseSpace) :
    ‖orbitAverage f k V‖ ≤ ‖f‖ := by
  let S := testWindow k
  change ‖(S.card:ℝ)⁻¹ * _‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤(S.card:ℝ)⁻¹)]
  have sumBound : ‖∑ j ∈ S, f (phaseShift^[j] V)‖ ≤ S.card*‖f‖ := by
    apply (norm_sum_le _ _).trans
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := S) (fun j _ => f.norm_coe_le_norm (phaseShift^[j] V))
  by_cases h : S.card=0
  · simp [h]
  · have nz : (S.card:ℝ)≠0 := by exact_mod_cast h
    simpa [←mul_assoc,nz] using mul_le_mul_of_nonneg_left sumBound (inv_nonneg.mpr (Nat.cast_nonneg S.card))

private lemma orbitAverage_integral (ν : Measure PhaseSpace) [IsProbabilityMeasure ν]
    (inv : MeasurePreserving phaseShift ν ν) (f : PhaseSpace →ᵇ ℝ) {k : ℕ} (h : (testWindow k).Nonempty) :
    (∫ V, orbitAverage f k V ∂ν) = ∫ V, f V ∂ν := by
  let S := testWindow k
  have intg (j : ℕ) : Integrable (fun V => f (phaseShift^[j] V)) ν :=
    (f.continuous.comp (phaseShift.continuous.iterate j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have same (j : ℕ) : (∫ V, f (phaseShift^[j] V) ∂ν) = ∫ V, f V ∂ν := by
    rw [←integral_map (inv.iterate j).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      (inv.iterate j).map_eq]
  unfold orbitAverage
  rw [integral_const_mul,integral_finset_sum _ (fun j _ => intg j)]
  simp_rw [same]
  simp [Finset.card_ne_zero.mpr h,nsmul_eq_mul,←mul_assoc]

/-- A measurable property holding for almost every horizontal translate of
almost every phase has full mass for the original translation-invariant law. -/
theorem ae_of_physical_translates {b : ℝ} (μ : Measure PhaseSpace) [IsFiniteMeasure μ]
    (invariant : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) μ μ)
    {G : Set PhaseSpace} (mg : MeasurableSet G)
    (mixed : ∀ᵐ V ∂μ, ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) (0+1)), V + translationOrbit b x ∈ G) :
    ∀ᵐ V ∂μ, V ∈ G := by
  have ct : Continuous (translationOrbit b) := continuous_pi fun j =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  have comm := (Measure.ae_ae_comm (p := fun (V : PhaseSpace) (x : ℝ) => V + translationOrbit b x ∈ G)
    (mg.preimage (continuous_fst.add (ct.comp continuous_snd)).measurable)).1 mixed
  obtain ⟨x,_,H⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioc (0:ℝ) (0+1))≠0 by simp [Real.volume_Ioc]) comm
  have trans := invariant ⟨translationOrbit b x,
    (translationOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩
  have mapFull := (ae_map_iff trans.measurable.aemeasurable mg).2 H
  rwa [trans.map_eq] at mapFull

/-- Every bounded continuous observable has its Haar mean as its orbit
average along the true windows at Haar-almost every initial phase. -/
theorem physicalHaar_orbit_average {b : ℝ} (hb : 1<b) (f : PhaseSpace →ᵇ ℝ) :
    ∀ᵐ V ∂(physicalHaar b : Measure PhaseSpace),
      Tendsto (fun k => orbitAverage f k V) atTop (𝓝 (∫ z, f z ∂(physicalHaar b : Measure PhaseSpace))) := by
  let μ : Measure PhaseSpace := physicalHaar b
  let G := {V : PhaseSpace | Tendsto (fun k => orbitAverage f k V) atTop (𝓝 (∫ z, f z ∂μ))}
  have mg : MeasurableSet G := measurableSet_tendsto _ (fun k => (orbitAverage_cont f k).measurable)
  have inside : ∀ᵐ V ∂μ, V ∈ orbitGroup b := by
    change ∀ᵐ V ∂(orbitHaar b).map Subtype.val, V ∈ orbitGroup b
    rw [ae_map_iff continuous_subtype_val.measurable.aemeasurable
      (show MeasurableSet {z : PhaseSpace | z ∈ orbitGroup b} from
        (translationOrbit b).range.isClosed_topologicalClosure.measurableSet)]
    exact Eventually.of_forall Subtype.property
  have order := (physical_window_rates (B := 1) (A := 2) zero_lt_one (by norm_num)).2.2.1
  let ρ := volume.restrict (Ioc (0:ℝ) (0+1))
  have mixed : ∀ᵐ V ∂μ, ∀ᵐ x ∂ρ, V + translationOrbit b x ∈ G := by
    filter_upwards [inside] with V hV
    filter_upwards [physical_window_tendsto_haar hb (B := 1) (A := 2) zero_lt_one (by norm_num) hV 0] with x lim
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lim f).congr'
    filter_upwards [order] with k hk
    let S := testWindow k
    change (∫ z, f z ∂(samplePhase S (physicalPhase b V x) : Measure PhaseSpace)) = _
    rw [integral_samplePhase S (Finset.nonempty_Ico.mpr hk)]; unfold orbitAverage
    simp only [iterate_physical (zero_lt_one.trans hb).ne']
    rfl
  exact ae_of_physical_translates μ (physicalHaar_stationary hb).2 mg mixed

/-- Integrating an almost sure constant window limit against a shift-invariant
law recovers its mean. -/
theorem integral_of_orbitAverage_limit (ν : Measure PhaseSpace) [IsProbabilityMeasure ν]
    (inv : MeasurePreserving phaseShift ν ν) (f : PhaseSpace →ᵇ ℝ) (m : ℝ)
    (hlim : ∀ᵐ V ∂ν, Tendsto (fun k => orbitAverage f k V) atTop (𝓝 m)) :
    (∫ V, f V ∂ν) = m := by
  have lim : Tendsto (fun k => ∫ V, orbitAverage f k V ∂ν) atTop (𝓝 (∫ _ : PhaseSpace, m ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (orbitAverage_cont f k).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall (orbitAverage_bdd f k)) hlim
  have order := (physical_window_rates (B := 1) (A := 2) zero_lt_one (by norm_num)).2.2.1
  have same : Tendsto (fun k => ∫ V, orbitAverage f k V ∂ν) atTop (𝓝 (∫ V, f V ∂ν)) :=
    tendsto_const_nhds.congr' (order.mono (fun k hk =>
      (orbitAverage_integral ν inv f (k := k) (Finset.nonempty_Ico.mpr hk)).symm))
  simpa using tendsto_nhds_unique same lim

/-- A shift-invariant probability absolutely continuous with respect to
physical Haar must coincide with Haar. -/
theorem physicalHaar_invariant_density_unique {b : ℝ} (hb : 1<b) (ν : Measure PhaseSpace)
    [IsProbabilityMeasure ν] (inv : MeasurePreserving phaseShift ν ν)
    (ac : ν ≪ (physicalHaar b : Measure PhaseSpace)) : ν = (physicalHaar b : Measure PhaseSpace) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let m := ∫ z, f z ∂(physicalHaar b : Measure PhaseSpace)
  exact integral_of_orbitAverage_limit ν inv f m (ac.ae_le (physicalHaar_orbit_average hb f))

/-- The shift is ergodic for the physical Haar law at every real base b>1. -/
theorem physicalHaar_ergodic {b : ℝ} (hb : 1<b) : Ergodic phaseShift (physicalHaar b : Measure PhaseSpace) := by
  let μ : Measure PhaseSpace := physicalHaar b
  have inv := (physicalHaar_stationary hb).1
  refine ⟨inv,⟨?_⟩⟩
  intro s hs hfs
  by_contra fail
  obtain ⟨hpos,hcomp⟩ : μ s ≠ 0 ∧ μ sᶜ ≠ 0 := by
    simpa [eventuallyConst_set,ae_iff,and_comm] using fail
  letI : IsProbabilityMeasure μ[|s] := cond_isProbabilityMeasure hpos
  have pres : MeasurePreserving phaseShift μ[|s] μ[|s] := by
    apply MeasurePreserving.smul_measure
    convert inv.restrict_preimage hs using 1
    rw [hfs]
  have eq := physicalHaar_invariant_density_unique hb μ[|s] pres cond_absolutelyContinuous
  change μ[|s] = μ at eq
  rw [←eq] at hcomp
  simp [cond_apply,hs] at hcomp

end Takagi
