import Takagi.Prof.PLBasic
import Takagi.HorizontalGridEntropy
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
import Takagi.Prof.HeightWindowSampling
import Takagi.Prof.PhaseHeightDimension
import Takagi.Prof.HeightGridEntropy

/-! Entropy rate of the horizontal coordinate of the terminal graph.
The stationary parent interval may be arbitrarily short. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

private theorem parent_input_rate {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) :
    ∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace),
    Tendsto (fun r : ℝ => Real.log ((parentKernel (parentObservation b 0 z)) (ball (timeInput 0 z) r)).toReal/Real.log r)
      (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [pastInterval_noncollapse hb μ hμ 0,pastEndpoints_positive hb μ hμ 0] with z interior positive
  obtain ⟨r₀,rp,inside⟩ := interior
  let L := pastLeft b 0 z
  let R := pastRight b 0 z
  have geo := pastEndpoints_geometry (zero_lt_one.trans hb) 0 z
  have good : 0≤L ∧ L<R ∧ R≤1 := ⟨geo.1,positive,geo.2.1⟩
  have ball_in : ball (timeInput 0 z) r₀ ⊆ Icc L R := inside.trans geo.2.2.2
  have len : 0<R-L := sub_pos.2 positive
  have lim := ((tendsto_const_nhds (x := Real.log (2/(R-L)))).div_atBot Real.tendsto_log_nhdsGT_zero).add_const 1
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [Ioo_mem_nhdsGT (lt_min rp zero_lt_one)] with r hr
  have pr : 0<r := hr.1
  have hsmall : r<r₀ := hr.2.trans_le (min_le_left ..)
  have cut : ball (timeInput 0 z) r ∩ Icc L R = ball (timeInput 0 z) r :=
    inter_eq_left.2 ((ball_subset_ball hsmall.le).trans ball_in)
  have mass : (parentKernel (parentObservation b 0 z) (ball (timeInput 0 z) r)).toReal=(2/(R-L))*r := by
    change ((ENNReal.ofReal ((makeInterval (L,R)).val.2-(makeInterval (L,R)).val.1))⁻¹ *
      (volume.restrict (Icc (makeInterval (L,R)).val.1 (makeInterval (L,R)).val.2)) (ball (timeInput 0 z) r)).toReal = _
    simp only [makeInterval,dif_pos good,Measure.restrict_apply measurableSet_ball,
      cut,Real.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal len.le,ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ)≤2) pr.le)]; ring
  rw [mass,Real.log_mul (div_pos (by norm_num) len).ne' pr.ne',add_div]
  rw [div_self (Real.log_neg pr (hr.2.trans_le (min_le_right ..))).ne]


/-- Expected horizontal grid entropy has slope one, uniformly with
respect to the choice of terminal times and measurable translations. -/
theorem terminal_input_entropy_rate {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b)
    (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) (N : ℕ → ℕ) (a : ℕ → IntervalSource → ℝ)
    (ma : ∀ n, Measurable (a n)) (r : ℕ → ℝ) (hr : ∀ n, 0<r n ∧ r n≤1) (tiny : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∫ x, scalarGridEntropy (parentKernel (parentObservation b (N n) x)) (a n x) (r n)
      ∂intervalSourceLaw (μ : Measure PhaseSpace))/(-Real.log (r n))) atTop (𝓝 1) := by
  let P := intervalSourceLaw (μ : Measure PhaseSpace)
  have ms := measurable_parentObservation b 0
  have mean := mean_clipped_rate P parentKernel ms (timeInput_measurable 0) (parentObservation_joint hb μ hμ 0)
    hr tiny le_rfl (parent_input_rate hb μ hμ)
  have supp (s : ParentObservation) : ∀ᵐ x ∂parentKernel s, x∈Icc (-(1:ℝ)) 1 :=
    (parent_input_unit s).mono fun _ h => ⟨(by norm_num : -(1:ℝ)≤0).trans h.1,h.2⟩
  have pres := (intervalShift_ergodic erg).toMeasurePreserving
  have ans := moving_grid_rate P parentKernel ms zero_le_one supp hr tiny mean (fun n => intervalShift^[N n])
    (fun n => pres.iterate _) a ma
  simpa only [parent_at_iterate,zero_add,P] using ans

end Takagi.Prof