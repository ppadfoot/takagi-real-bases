import Takagi.ConjugateGraphCells
import Takagi.ConjugateFullDerivative

/-! Averaging the golden tangent comparison at a fixed relative output
resolution. The depth, the prefix and its conditional measure may all vary
with the sample. No integrability of a random radius threshold is required. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

/-- External and tangent tests on the whole horizontal input cell. -/
def conjugateComparisonCells (b lam c w : ℝ) (A : PhaseSpace × ℝ → ℝ)
    (p : PhaseSpace × ℝ) (r ε : ℝ) : Set ℝ × Set ℝ :=
  let V := p.1
  let x := p.2
  let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
  let a := A (V+translationOrbit b x,w)
  ({h | |h|≤r ∧
        |torusHeight b lam (V+T) (x+h)-torusHeight b lam (V+T) x|≤ε*r},
   {h | |h|≤r ∧
        |torusHeight b lam V (x+h)-torusHeight b lam V x+a*h|≤2*(ε*r)})

private theorem measurable_comparison_masses {Ω : Type*} [MeasurableSpace Ω]
    {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (c w ε : ℝ)
    {A : PhaseSpace × ℝ → ℝ} (mA : Measurable A) {graph : Ω → PhaseSpace × ℝ}
    (mg : Measurable graph) {r : Ω → ℝ} (mr : Measurable r) (K : Kernel Ω ℝ) [IsMarkovKernel K] :
    let cells (p : Ω) := conjugateComparisonCells b lam c w A (graph p) (r p) ε
    Measurable (fun p => (K p).real (cells p).1) ∧ Measurable (fun p => (K p).real (cells p).2) := by
  intro cells
  let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
  let V (p : Ω × ℝ) := (graph p.1).1
  let x (p : Ω × ℝ) := (graph p.1).2
  let a (p : Ω × ℝ) := A (V p+translationOrbit b (x p),w)
  have mv : Measurable V := mg.fst.comp measurable_fst
  have mx : Measurable x := mg.snd.comp measurable_fst
  have ct : Continuous (translationOrbit b) := continuous_pi fun j =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  have ma : Measurable a := mA.comp ((mv.add (ct.measurable.comp mx)).prodMk measurable_const)
  have mh := measurable_torusHeight hb hs h1
  let y (p : Ω × ℝ) := x p+p.2
  have my : Measurable y := mx.add measurable_snd
  have small : MeasurableSet {p : Ω × ℝ | |p.2|≤r p.1} := measurableSet_le (continuous_abs.measurable.comp measurable_snd) (mr.comp measurable_fst)
  have mW : Measurable (fun p => V p+T) := mv.add_const T
  have rad : Measurable (fun p : Ω × ℝ => ε*r p.1) := measurable_const.mul (mr.comp measurable_fst)
  have left := measurableSet_le (continuous_abs.measurable.comp ((mh.comp (mW.prodMk my)).sub (mh.comp (mW.prodMk mx)))) rad
  have right := measurableSet_le (continuous_abs.measurable.comp (((mh.comp (mv.prodMk my)).sub (mh.comp (mv.prodMk mx))).add
    (ma.mul measurable_snd))) ((measurable_const (a := (2:ℝ))).mul rad)
  have ev₁ : MeasurableSet {p : Ω × ℝ | p.2 ∈ (cells p.1).1} := small.inter left
  have ev₂ : MeasurableSet {p : Ω × ℝ | p.2 ∈ (cells p.1).2} := small.inter right
  exact ⟨(Kernel.measurable_kernel_prodMk_left (κ := K) ev₁).ennreal_toReal,
    (Kernel.measurable_kernel_prodMk_left (κ := K) ev₂).ennreal_toReal⟩

/-- The two tests compare on the entire input cell for every source
measure, including at a sampled point distinct from the origin. -/
theorem golden_unrestricted_graph_comparison {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let c := goldenConj
    let μ := (physicalHaar b : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∀ᵐ p ∂μ.prod ν,
        ∀ ε : ℝ, 0<ε → ∃ d : ℝ, 0<d ∧ ∀ r : ℝ, 0<r → r<d → ∀ ξ : Measure ℝ,
          let C := conjugateComparisonCells b lam c w A p r ε
          ξ C.1 ≤ ξ C.2) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) := by
  intro b c μ
  obtain ⟨A,mA,der,support⟩ := golden_external_height_derivative hs h1
  refine ⟨A,mA,?_,support⟩
  intro w hw ν prob
  have tr := translated_phase_sampling b (physicalHaar b) (physicalHaar_stationary one_lt_gold) ν
  filter_upwards [tr.quasiMeasurePreserving.ae (der w hw)] with p H
  rcases p with ⟨V,x⟩
  let W := V+translationOrbit b x
  let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
  let a := A (W,w)
  let f h := torusHeight b lam (W+T) h-torusHeight b lam W h
  change HasDerivAt f a 0 at H
  have f0 : f 0=0 := by simp [f,torusHeight]
  have limit : Tendsto (fun h => h⁻¹*f h) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    simpa only [smul_eq_mul,zero_add,f0,sub_zero] using H.tendsto_slope_zero
  intro ε ep
  obtain ⟨d,hd,near⟩ := Metric.tendsto_nhdsWithin_nhds.1 limit ε ep
  refine ⟨d,hd,?_⟩
  intro r rp small ξ C
  apply measure_mono; intro h hh
  obtain ⟨hr,ext⟩ := hh
  refine ⟨hr,?_⟩
  have err : |f h-a*h| ≤ ε*r := by
    by_cases zero : h=0
    · simp [zero,f0,(mul_pos ep rp).le]
    have lt := near (show h ∈ ({0}ᶜ : Set ℝ) from zero) (by simpa [Real.dist_eq] using hr.trans_lt small)
    rw [Real.dist_eq,show h⁻¹*f h-a=(f h-a*h)/h by field_simp; ring,abs_div,div_lt_iff₀ (abs_pos.mpr zero)] at lt
    exact lt.le.trans (mul_le_mul_of_nonneg_left hr ep.le)
  have ex : torusHeight b lam (W+T) h=torusHeight b lam (V+T) (x+h)-torusHeight b lam (V+T) x := by
    dsimp only [W]; rw [add_right_comm V (translationOrbit b x) T]
    exact torus_recenter one_lt_gold hs h1 _ _ _
  have un := torus_recenter one_lt_gold hs h1 V x h
  change |torusHeight b lam (V+T) (x+h)-torusHeight b lam (V+T) x| ≤ ε*r at ext
  change |torusHeight b lam V (x+h)-torusHeight b lam V x+a*h| ≤ 2*(ε*r)
  rw [←ex] at ext
  rw [←un,show torusHeight b lam W h+a*h=torusHeight b lam (W+T) h-(f h-a*h) by dsimp [f]; ring]
  exact (abs_sub _ _).trans (by linarith only [ext,err])

/-- The expected positive excess of the clipped tangent information over
the clipped external-height information vanishes on every mark event,
for any sequence of conditional source kernels and a.e. shrinking radii.
The tests include all displacements in the input cell. -/
theorem golden_window_information_comparison {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let c := goldenConj
    let μ := (physicalHaar b : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) ∧
      ∀ (w ε : ℝ), |w|≤1 → 0<ε → ε≤1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ν : Measure ℝ) [IsProbabilityMeasure ν] (graph : Ω → PhaseSpace × ℝ),
        MeasurePreserving graph P (μ.prod ν) →
      ∀ (K : ℕ → Kernel Ω ℝ) [∀ n, IsMarkovKernel (K n)] (r : ℕ → Ω → ℝ),
        (∀ n, Measurable (r n)) → (∀ᵐ p ∂P, ∀ n, 0<r n p) →
        (∀ᵐ p ∂P, Tendsto (fun n => r n p) atTop (𝓝 0)) → ∀ E : Set Ω,
        let cells n p := conjugateComparisonCells b lam c w A (graph p) (r n p) ε
        let info (m : ℝ) := -Real.log (max ε m)
        Tendsto (fun n => ∫ p in E, max 0
          (info ((K n p).real (cells n p).2)-info ((K n p).real (cells n p).1)) ∂P)
          atTop (𝓝 0) := by
  intro b c μ
  obtain ⟨A,mA,bound,support⟩ := golden_unrestricted_graph_comparison hs h1
  refine ⟨A,mA,support,?_⟩
  intro w ε hw ep e1 Ω mΩ P prob ν nup graph gp K markov r mr rp limit E cells info
  let err n p := max 0 (info ((K n p).real (cells n p).2)-info ((K n p).real (cells n p).1))
  have mg (n : ℕ) := measurable_comparison_masses one_lt_gold hs h1 c w ε mA gp.measurable (mr n) (K n)
  have mi : Measurable info := (Real.measurable_log.comp (measurable_const.max measurable_id)).neg
  have me (n : ℕ) : Measurable (err n) :=
    measurable_const.max ((mi.comp (mg n).2).sub (mi.comp (mg n).1))
  have ib {m : ℝ} (hm : m≤1) : 0 ≤ info m ∧ info m ≤ -Real.log ε :=
    ⟨neg_nonneg.2 (Real.log_nonpos (ep.le.trans (le_max_left ..)) (max_le e1 hm)),
      neg_le_neg (Real.log_le_log ep (le_max_left ..))⟩
  have size (n : ℕ) (p : Ω) : ‖err n p‖ ≤ -Real.log ε := by
    have H (F : Set ℝ) : (K n p).real F ≤ 1 := (measureReal_mono (subset_univ F)).trans_eq measureReal_univ_eq_one
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left .. : 0≤err n p)]
    apply max_le (neg_nonneg.mpr (Real.log_nonpos ep.le e1))
    linarith [(ib (H (cells n p).2)).2,(ib (H (cells n p).1)).1]
  have conv : ∀ᵐ p ∂P, Tendsto (fun n => err n p) atTop (𝓝 0) := by
    filter_upwards [gp.quasiMeasurePreserving.ae (bound w hw ν),rp,limit] with p H hp lim
    obtain ⟨d,hd,cmp⟩ := H ε ep
    apply tendsto_const_nhds.congr'
    filter_upwards [lim.eventually_lt_const hd] with n small
    have le : (K n p) (cells n p).1 ≤ (K n p) (cells n p).2 := cmp _ (hp n) small _
    have realLe := ENNReal.toReal_mono (measure_ne_top _ _) le
    have ant : info ((K n p).real (cells n p).2) ≤ info ((K n p).real (cells n p).1) :=
      neg_le_neg (Real.log_le_log (ep.trans_le (le_max_left ..)) (max_le_max_left _ realLe))
    exact (max_eq_left (sub_nonpos.2 ant)).symm
  have dom := tendsto_integral_of_dominated_convergence (μ := P.restrict E)
    (fun _ => -Real.log ε) (fun n => (me n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (size n)) (ae_restrict_of_ae conv)
  simpa only [integral_zero] using dom

end Takagi
