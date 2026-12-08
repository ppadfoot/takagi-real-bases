import Takagi.Prof.PLBasic
import Takagi.PlanarCP
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindow
import Takagi.Prof.PastWindowMass
import Takagi.Prof.FiniteStateLaw
import Takagi.Prof.FullPastLaw
import Takagi.Prof.PastEndpoints
import Takagi.Prof.ParentSampling
import Takagi.Prof.LabelledSampling
import Takagi.Prof.HeightEntropy
import Takagi.Prof.StationaryCoding
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.StripMass
import Takagi.Prof.WitnessGrid
import Takagi.Prof.DyadicTransfer
import Takagi.Prof.WindowSquare
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.Prof.TransferDensity
import Takagi.Prof.SharpTransfer
import Takagi.Prof.HeightPower
import Takagi.Prof.IntervalHeightBound
import Takagi.Prof.TrajectoryEntropy
import Takagi.Prof.PrefixGraphLaw
import Takagi.Prof.HeightWindowSampling
import Takagi.Prof.PhaseHeightDimension
import Takagi.Prof.HeightGridEntropy
import Takagi.Prof.HorizontalGridEntropy
import Takagi.Prof.PlanarEntropyWindow
import Takagi.Prof.PrefixEntropyWindow
import Takagi.Prof.LongPlanarWindow
import Takagi.Prof.RandomPrefixInformation

/-! A marked dyadic CP limit of the stationary planar Takagi graph whose
mean one-step entropy is at least one bit. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- For the planar Takagi graph there is one marked CP limit of the actual
stationary prefix windows whose mean one-step entropy is at least one bit.
The initial parent state, sampled graph point and independent translation
are all retained as marks. No assumption on projections is used. -/
theorem takagi_planar_cp_entropy_ge_one_bit {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let len (n : ℕ) := n*n-1
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let M := (windowDepthLaw len).prod P
    let s (p : IntervalSource × (Fin 2 → PhaseCircle)) := parentObservation b 0 p.1
    let a (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarGridOrigin p.2
    let u (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarSample b lam p.1
    let w (n : ℕ) (p : IntervalSource × (Fin 2 → PhaseCircle)) := prefixGraphState b (N n) p.1
    let Z (p : (ℕ → ℕ) × (IntervalSource × (Fin 2 → PhaseCircle))) := ((s p.2,a p.2),u p.2)
    let Y n := sampledWindowPair P len s a u (w n) n
    ∃ (k : ℕ → ℕ) (Q : Kernel _ (ProbabilityMeasure (ObservationCube 2) × ObservationCube 2)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
      (∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) ∧
      Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q) := by
  classical
  intro N len P₀ P M s a u w Z Y
  have grow : Tendsto len atTop atTop := by
    apply (tendsto_sub_atTop_nat 1).comp
    apply tendsto_atTop_mono _ tendsto_id; intro n
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    · simpa using Nat.mul_le_mul_left n (show 1≤n from h)
  have mw (n : ℕ) : Measurable (w n) :=
    (((measurable_parentObservation b (N n)).prodMk ((prefixInputOrigin_wholePast b (N n)).mono (wholePast_le b (N n)) le_rfl))).comp measurable_fst
  have good : MeasurableSet {p : ℝ × ℝ | 0≤p.1 ∧ p.1<p.2 ∧ p.2≤1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  letI : StandardBorelSpace PositiveInterval := good.standardBorel
  letI : StandardBorelSpace ParentObservation :=
    @StandardBorelSpace.prod (PhaseSpace × ℝ) _ PositiveInterval _
      (@StandardBorelSpace.prod PhaseSpace _ ℝ _ inferInstance inferInstance) inferInstance
  obtain ⟨k,Q,mk,mQ,lim,prop,conv⟩ := conditional_cp_endpoint_entropy P₀
    (measurable_parentObservation b 0) (measurable_planarSample hb hs h1) len grow mw
  refine ⟨k,Q,mk,mQ,lim,prop,?_⟩
  let I (n j : ℕ) := prefixCellInformation P (planarPrefixRecord b (N n)) 0 (fun p => u p-a p) j
  let H (n j : ℕ) (g : Fin 2 → PhaseCircle) :=
    prefixGridEntropy b lam μ (N n) (planarGridOrigin g 0) (planarGridOrigin g 1) (((2:ℝ)⁻¹)^j)
  let E (n : ℕ) := ((len n+1:ℕ):ℝ)⁻¹ * ∫ p, I n (n+(len n+1)) p - I n n p ∂P
  change Tendsto (E ∘ k) atTop (𝓝 (∫ p, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q))) at conv
  have mean n j : Integrable (I n j) P ∧ Integrable (H n j) (gridShiftLaw 2) ∧
      (∫ p, I n j p ∂P)= ∫ g, H n j g ∂gridShiftLaw 2 :=
    random_grid_prefix_information hb hs h1 μ hμ (N n) j
  have pos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have lower (q : ℝ) (hq : q<Real.log 2) : ∀ᶠ n in atTop, q≤E n := by
    let ε := (Real.log 2-q)/Real.log 2
    have ep : 0<ε := div_pos (sub_pos.2 hq) pos
    have prodEq : (1-ε)*Real.log 2 = q := by dsimp [ε]; field_simp [pos.ne']
    filter_upwards [takagi_long_planar_window_uniform hb hs h1 μ hμ erg ε ep,eventually_ge_atTop (1:ℕ)] with n bound hn
    have wide : 1≤n*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_zero_of_lt hn) (Nat.ne_zero_of_lt hn))
    have nw : len n+1=n*n := Nat.sub_add_cancel wide
    have np : 0<(n:ℝ)^2 := pow_pos (by exact_mod_cast (show 0<n from hn)) 2
    have each (g : Fin 2 → PhaseCircle) : q*(n:ℝ)^2 ≤ H n (n+n*n) g - H n n g := by
      have v := (le_div_iff₀ (mul_pos np pos)).1 (bound (planarGridOrigin g 0,planarGridOrigin g 1))
      change (1-ε)*((n:ℝ)^2*Real.log 2) ≤ _ at v
      calc
        q*(n:ℝ)^2 = (1-ε)*((n:ℝ)^2*Real.log 2) := by rw [←prodEq]; ring
        _ ≤ _ := v
    have fine := mean n (n+n*n)
    have coarse := mean n n
    have avg := integral_mono (μ := gridShiftLaw 2) (integrable_const (q*(n:ℝ)^2)) (fine.2.1.sub coarse.2.1) each
    simp only [Pi.sub_apply] at avg
    rw [integral_const,measureReal_univ_eq_one,one_smul,integral_sub fine.2.1 coarse.2.1] at avg
    change q ≤ ((len n+1:ℕ):ℝ)⁻¹ * ∫ p, I n (n+(len n+1)) p-I n n p ∂P
    rw [nw,integral_sub fine.1 coarse.1,fine.2.2,coarse.2.2,Nat.cast_mul,←pow_two]
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ np).2 avg
  apply le_of_not_gt
  intro lt
  obtain ⟨q,hq₁,hq₂⟩ := exists_between lt
  exact (not_le_of_gt hq₁) (ge_of_tendsto conv (mk.tendsto_atTop.eventually (lower q hq₂)))

end Takagi.Prof