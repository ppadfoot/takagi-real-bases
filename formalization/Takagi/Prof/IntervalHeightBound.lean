import Takagi.IntervalHeightBound
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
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
import Takagi.Prof.ZeroPhaseLaw
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.Prof.TransferDensity
import Takagi.Prof.SharpTransfer
import Takagi.Prof.HeightBranch
import Takagi.Prof.HeightPower

/-! The unconditional strip bound applies to each conditional interval.
The dimension gain survives normalization by its individual length. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ProbabilityTheory Topology

set_option maxHeartbeats 800000 in
/-- A fixed power bound on strip mass gives the same lower dimension at
all positive-mass centers where a local dimension exists. The positive
exponent is independent of the interval, of its length and of the phase. -/
theorem conditional_height_dimension_lower {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam] :
    ∃ e : ℝ, 0<e ∧ ∀ (V : PhaseSpace) (a c z t : ℝ), 0≤a → a<c → c≤1 →
      let η := ((ENNReal.ofReal (c-a))⁻¹ • (volume.restrict (Icc a c) : Measure ℝ)).map (torusHeight b lam V)
      (∀ r>0, 0<η (ball z r)) →
      Tendsto (fun r : ℝ => Real.log (η (ball z r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t) → e≤t := by
  obtain ⟨e,he,strip⟩ := torusHeight_strip_power hb hs h1
  refine ⟨e,he,?_⟩
  intro V a c z t ha hac hc η hp lim
  let L := c-a
  have lp : 0<L := sub_pos.2 hac
  have mg : Measurable (Prod.mk V : ℝ → PhaseSpace × ℝ) := measurable_prodMk_left
  have mf := (measurable_torusHeight hb hs h1).comp mg
  change Measurable (torusHeight b lam V) at mf
  have ratio : Tendsto (fun r : ℝ => -Real.log L/Real.log r+e) (𝓝[>] 0) (𝓝 e) := by
    simpa using (tendsto_const_nhds (x := -Real.log L)).div_atBot Real.tendsto_log_nhdsGT_zero |>.add_const e
  apply le_of_tendsto_of_tendsto ratio lim
  filter_upwards [strip,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r small hr
  let D := (torusHeight b lam V) ⁻¹' ball z r
  have inc : D ∩ Icc a c ⊆ {y : ℝ | y∈Icc (-1) 2 ∧ |torusHeight b lam V y-z|≤r} := by
    rintro y ⟨h,lo,hi⟩
    exact ⟨⟨by linarith,by linarith⟩,(show |torusHeight b lam V y-z|<r from h).le⟩
  have mass : η (ball z r) ≤ ENNReal.ofReal (L⁻¹*r^e) := by
    change (Measure.map _ (_ • _)) _ ≤ _
    rw [Measure.map_apply mf measurableSet_ball,Measure.smul_apply,Measure.restrict_apply (mf measurableSet_ball),
      smul_eq_mul,ENNReal.ofReal_mul (inv_nonneg.2 lp.le),ENNReal.ofReal_inv_of_pos lp]
    exact mul_le_mul_left' ((measure_mono inc).trans (small V z)) _
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top mass
  have real := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (inv_nonneg.2 lp.le) (Real.rpow_nonneg hr.1.le e)) mass
  have H := Real.log_le_log (ENNReal.toReal_pos (hp r hr.1).ne' fin) real
  rw [Real.log_mul (inv_ne_zero lp.ne') (Real.rpow_pos_of_pos hr.1 e).ne',Real.log_inv,Real.log_rpow hr.1] at H
  apply (le_div_iff_of_neg (Real.log_neg hr.1 hr.2)).2
  rw [add_mul,div_mul_cancel₀ _ (Real.log_neg hr.1 hr.2).ne]
  linarith

end Takagi.Prof