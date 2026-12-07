import Takagi.MarkedSlopeRate
import Takagi.MarkedDeficit

/-! Applying Wu at a single mark. The nonatomic measure on supported slopes
need not be selected measurably as a function of the mark. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem supported_mean_rate (P : Measure PlanarPair) [IsProbabilityMeasure P]
    (ω : Measure ℝ) [IsProbabilityMeasure ω] {t : ℝ} (t0 : 0≤t)
    (bound : ∀ᵐ a ∂ω, ∃ K : ℝ, ∀ n, markProjectionScore n a P ≤ t*depthCost n+K) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      (∫ a, ∫ p, projectedInformation n a p.1 ∂P ∂ω) ≤ t+ε := by
  let f n a := ∫ p : PlanarPair, projectedInformation n a p.1 ∂P
  have mf n : Measurable (f n) := (((measurable_projectedInformation n).comp
    (measurable_fst.prodMk measurable_snd.fst)).stronglyMeasurable.integral_prod_right').measurable
  have fb n a : 0≤f n a ∧ f n a≤1 := by
    refine ⟨integral_nonneg (fun _ => (projectedInformation_bounds ..).1),?_⟩
    have H := norm_integral_le_of_norm_le_const (μ := P) (C := (1:ℝ))
      (f := fun p : PlanarPair => projectedInformation n a p.1) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (projectedInformation_bounds ..).1]; exact (projectedInformation_bounds ..).2)
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using H)
  have cost n : depthCost n=((n:ℝ)+1)*Real.log 2 := by simp [depthCost,Real.log_pow,Real.log_inv]
  have lp n : 0<depthCost n := by rw [cost]; positivity
  have infL : Tendsto depthCost atTop atTop := by
    simp_rw [funext cost]
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1:ℝ)))).atTop_mul_const (by positivity)
  let err n a := max 0 (f n a-t)
  have eb n a : ‖err n a‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left .. : 0≤err n a)]
    exact max_le zero_le_one (by linarith [(fb n a).2])
  have cv : ∀ᵐ a ∂ω, Tendsto (fun n => err n a) atTop (𝓝 0) := by
    filter_upwards [bound] with a h
    obtain ⟨K,hK⟩ := h
    apply squeeze_zero (fun _ => le_max_left ..) _ (infL.const_div_atTop (max 0 K))
    intro n; apply max_le (div_nonneg (le_max_left ..) (lp n).le)
    apply (le_div_iff₀ (lp n)).2
    have H := hK n
    simp only [markProjectionScore,integral_mul_const] at H
    change f n a * depthCost n ≤ _ at H
    linarith only [H,le_max_right 0 K,sub_mul (f n a) t (depthCost n)]
  have me n : Measurable (err n) := measurable_const.max ((mf n).sub_const t)
  have lim := tendsto_integral_of_dominated_convergence (μ := ω) (fun _ => (1:ℝ))
    (fun n => (me n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (eb n)) cv
  simp only [integral_zero] at lim
  intro ε ep
  filter_upwards [lim.eventually_lt_const ep] with n hn
  have fi : Integrable (f n) ω := (integrable_const (1:ℝ)).mono' (mf n).aestronglyMeasurable
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs,abs_of_nonneg (fb n a).1]; exact (fb n a).2)
  have ei : Integrable (err n) ω := (integrable_const (1:ℝ)).mono' (me n).aestronglyMeasurable (ae_of_all _ (eb n))
  have H := integral_mono fi ((integrable_const t).add ei) (fun a => by
    change f n a≤t+max 0 (f n a-t); linarith only [le_max_right 0 (f n a-t)])
  simp only [Pi.add_apply,integral_add (integrable_const t) ei,integral_const,measureReal_univ_eq_one,one_smul] at H
  exact H.trans (add_le_add_left hn.le _)

private theorem constant_direction_average {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C]
    (P : Measure PlanarPair) [IsProbabilityMeasure P] (same : (ν ⊗ₘ C).snd=P)
    (ω : Measure ℝ) [IsProbabilityMeasure ω] (n : ℕ) :
    (∫ e, componentProjectionTest C (Kernel.const E ω) n e ∂ν) =
      ∫ a, ∫ p, projectedInformation n a p.1 ∂P ∂ω := by
  let m := Measure.dirac ()
  let Q := Kernel.const Unit P
  have eq : (ν ⊗ₘ C).map (fun p => ((),p.2))=m ⊗ₘ Q := by
    rw [Measure.dirac_unit_compProd_const,←same]
    change _=Measure.map (Prod.mk ()) (Measure.map Prod.snd _)
    rw [Measure.map_map measurable_prodMk_left measurable_snd]; rfl
  have J := marked_projection_average (U := ℝ) ν C m Q ω (base := fun _ => ()) measurable_const
    (A := fun p => p.2) measurable_snd eq n
  have sameW (e : E) : observableKernel (Kernel.const E ω)
      (fun p : E × ℝ => p.2) measurable_snd e=ω := by
    change Measure.map id ω=ω; simp
  have ce (e : E) : componentProjectionTest C (observableKernel (Kernel.const E ω)
      (fun p : E × ℝ => p.2) measurable_snd) n e=componentProjectionTest C (Kernel.const E ω) n e := by
    unfold componentProjectionTest; rw [sameW,Kernel.const_apply]
  simp only [ce,Measure.dirac_unit_compProd_const] at J
  apply J.trans; apply integral_congr_ae; apply ae_of_all; intro a
  change (∫ p : Unit × PlanarPair, projectedInformation n a p.2.1 ∂m ⊗ₘ Q) = _
  rw [Measure.dirac_unit_compProd_const P]
  exact integral_map (μ := P) (φ := Prod.mk ()) measurable_prodMk_left.aemeasurable
    (f := fun p : Unit × PlanarPair => projectedInformation n a p.2.1)
    (((measurable_projectedInformation n).comp (measurable_const.prodMk measurable_snd.fst)).aestronglyMeasurable)

/-- Once a single CP law has the one-bit mean and zero deficit, any supported
nonatomic direction law with the indicated pointwise score bound forces t=1. -/
theorem height_one_at_supported_mark (wu : MengWuPlanarProjection) (dec : PlanarCPErgodicDecomposition)
    (P : Measure PlanarPair) (cp : DyadicCP P)
    (faces : ∀ᵐ p ∂P, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0)
    {t : ℝ} (t0 : 0≤t) (t1 : t≤1)
    (deficit : Tendsto (fun n => ∫ p, blockDeficit t n p ∂P) atTop (𝓝 0))
    (mean : Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.1 ∂P)
    (ω : Measure ℝ) [IsProbabilityMeasure ω] [NoAtoms ω]
    (bound : ∀ᵐ a ∂ω, ∃ K : ℝ, ∀ n, markProjectionScore n a P ≤ t*depthCost n+K) : t=1 := by
  letI := cp.1
  obtain ⟨ν,C,mC,same,erg⟩ := dec P cp
  letI := mC
  let G (p : PlanarPair) := p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0
  have fc : MeasurableSet (rationalCubeFaces 2) := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun q =>
    measurableSet_eq_fun (measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const
  have mG : MeasurableSet {p | G p} := (measurable_snd fc).compl.inter
    (((resampleLaw.measurable_coe fc).comp measurable_fst) (measurableSet_singleton 0))
  have good : ∀ᵐ e ∂(ν : Measure PlanarPair), ∀ᵐ p ∂C e, G p := by
    have H : ∀ᵐ p ∂((ν : Measure PlanarPair) ⊗ₘ C).snd, G p := same ▸ faces
    exact Measure.ae_ae_of_ae_compProd (p := fun v => G v.2) (ae_of_ae_map measurable_snd.aemeasurable H)
  apply height_one_of_same_law_projection_bound wu (ν : Measure PlanarPair) C (Kernel.const _ ω)
    (by filter_upwards [erg,good] with e h g; exact ⟨h.1,h.2,by simpa only [Kernel.const_apply] using (inferInstance : NoAtoms ω),g⟩) t0 t1
    (same ▸ deficit) (same ▸ mean)
  intro ε ep
  simpa only [constant_direction_average (ν : Measure PlanarPair) C P same ω] using supported_mean_rate P ω t0 bound ε ep

end Takagi
