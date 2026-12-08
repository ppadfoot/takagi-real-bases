import Takagi.Prof.PLBasic
import Takagi.ColumnLimit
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
import Takagi.Prof.RandomPrefixInformation
import Takagi.Prof.LongPlanarWindow
import Takagi.Prof.PlanarCP
import Takagi.Prof.VerticalRefinement
import Takagi.Prof.ComponentDeficit
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.MarkedFlip
import Takagi.Prof.ExponentialPieceModel
import Takagi.Prof.ColumnHeightWindows
import Takagi.Prof.PlanarCPLower

/-! # Column deficits pass to the marked CP limit

The column-conditioned row deficit is continuous at adapted boundary-free
pairs, so its window averages converge to its mean under the marked limit.
Together with the window estimate this gives the column deficit hypothesis
of the planar conclusion. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- The marked CP limit of the Takagi windows has vanishing column deficits
relative to its stationary height rate, in addition to the conclusions of
`takagi_planar_cp_lower`. -/
theorem takagi_planar_cp_column {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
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
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real
        (Metric.ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∃ (k : ℕ → ℕ) (Q : Kernel _ (ProbabilityMeasure (ObservationCube 2) × ObservationCube 2)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
      (∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) ∧
      Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, (∫ p, columnSliceDeficit t m l p.2 ∂(M.map Z ⊗ₘ Q)) ≤ ε := by
  intro N len P₀ P M s a u w Z Y
  obtain ⟨t,tp,t1,hr,k,Q,mk,mQ,lim,prop,mean,_,_⟩ := takagi_planar_cp_lower hb hs h1 μ hμ erg
  obtain ⟨t',_,_,hr',col⟩ := planar_column_deficit hb hs h1 μ hμ erg
  have tt : t = t' := by
    obtain ⟨z,hz⟩ := (hr.and hr').exists
    exact tendsto_nhds_unique hz.1 hz.2
  subst tt
  letI := mQ
  refine ⟨t,tp,t1,hr,k,Q,mk,mQ,lim,prop,mean,?_⟩
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable a := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample hb hs h1).comp measurable_fst
  have mw (n : ℕ) : Measurable (w n) :=
    (((measurable_parentObservation b (N n)).prodMk ((prefixInputOrigin_wholePast b (N n)).mono (wholePast_le b (N n)) le_rfl))).comp measurable_fst
  have mz : Measurable Z := ((ms.prodMk ma).prodMk mu).comp measurable_snd
  have my n : Measurable (Y n) := (selected_cell_pair P len ms ma mu (mw n) n).1
  have cmp (n j : ℕ) : N n ≤ heightPrefixDepth lam (n+j) := by
    have lp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
    have li := (one_lt_inv₀ lp).2 h1
    have ib : lam⁻¹≤b := by simpa using (inv_le_inv₀ lp (inv_pos.mpr (zero_lt_one.trans hb))).2 hs.le
    apply Nat.floor_mono
    apply mul_le_mul (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (Real.log_pos li)
      (Real.log_le_log (inv_pos.mpr lp) ib)) (by exact_mod_cast Nat.le_add_right n j) (Nat.cast_nonneg _)
      (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos li).le)
  intro ε hp
  filter_upwards [col (ε/2) (half_pos hp)] with l hl
  intro m
  have conv := lim.column_deficit M mz my prop tp.le m l
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hl m)
  have far : ∀ᶠ i in atTop, K0 ≤ k i := mk.tendsto_atTop.eventually_ge_atTop K0
  have ev : ∀ᶠ i in atTop, (∫ x, columnSliceDeficit t m l (Y (k i) x) ∂M) ≤ ε/2 := by
    filter_upwards [far] with i hi
    let n := k i
    have bound p : ‖columnSliceDeficit t m l p‖≤t := by
      have z := columnSliceDeficit_bounds tp.le m l p
      simpa only [Real.norm_eq_abs,abs_of_nonneg z.1] using z.2
    have avg := sampled_window_mean_test P len ms ma mu (mw n) n _ (measurable_columnSliceDeficit t m l) t bound
    change (∫ x, columnSliceDeficit t m l (Y n x) ∂M) ≤ _
    rw [avg]
    let data x := ((s x,a x),w n x)
    have each (j : ℕ) : (∫ x, columnSliceDeficit t m l (cellWindowPair P data a u (n+j) x) ∂P) ≤ ε/2 := by
      have cell (x : ShiftedPlanarSource) : translatedCell (a x) (u x) (n+j)=translatedCell 0 (shiftedPlanarPoint b lam x) (n+j) := by
        funext i; simp [translatedCell,shiftedPlanarPoint,u,a]
      have point (x : ShiftedPlanarSource) : translatedCellPoint (a x) (u x) (n+j)=translatedCellPoint 0 (shiftedPlanarPoint b lam x) (n+j) := by
        funext i; apply Subtype.ext; simp [translatedCellPoint,shiftedPlanarPoint,u,a]
      unfold cellWindowPair; simp_rw [cell,point]
      exact hK0 (n+j) (hi.trans (Nat.le_add_right _ _)) (N n) (cmp n j)
    have avgb := Finset.sum_le_sum (s := Finset.range (len n+1)) (fun j _ => each j)
    have size : 0<((len n+1:ℕ):ℝ) := by positivity
    rw [←div_eq_inv_mul]; apply (div_le_iff₀ size).2
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm (ε/2)] using avgb
  exact (le_of_tendsto conv ev).trans (half_le_self hp.le)

end Takagi.Prof