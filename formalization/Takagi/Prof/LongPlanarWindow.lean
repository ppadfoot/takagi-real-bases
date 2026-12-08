import Takagi.Prof.PLBasic
import Takagi.LongPlanarWindow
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

/-! A planar window with a quadratic number of dyadic refinements.
Its horizontal marginal alone gives normalized mean entropy growth
at least one. No dimension of a conditional horizontal slice enters. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- The grid origin may change arbitrarily between windows. The same
origin and the same prefix are used at the two endpoints of any window. -/
theorem takagi_long_planar_window_moving {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace))
    (a c : ℕ → ℝ) :
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let H (j n : ℕ) := prefixGridEntropy b lam μ (N n) (a n) (c n) (((2:ℝ)⁻¹)^j)
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      1-ε ≤ (H (n+n*n) n - H n n)/((n:ℝ)^2*Real.log 2) := by
  intro N H
  let L (n : ℕ) := n+n*n
  let W (n : ℕ) := (n:ℝ)^2*Real.log 2
  let r (j n : ℕ) := ((2:ℝ)⁻¹)^j*b^(N n)
  let h (j n : ℕ) := ((2:ℝ)⁻¹)^j/lam^(N n)
  let A (n : ℕ) z := (a n-prefixInputOrigin b (N n) z)/(b⁻¹)^(N n)
  let C (n : ℕ) z := (c n-prefixHeightOrigin b lam (N n) (timePhase b (N n) z) (prefixInputOrigin b (N n) z))/lam^(N n)
  let V (n : ℕ) := terminalHeightGridEntropy hb hs h1 μ (N n) (C n) (h n n)
  let X (n : ℕ) := ∫ z, scalarGridEntropy (parentKernel (parentObservation b (N n) z)) (A n z) (r (L n) n)
    ∂intervalSourceLaw (μ : Measure PhaseSpace)
  have mA n : Measurable (A n) := (measurable_prefix_grid_origins hb hs h1 (N n) (a n) (c n)).1
  have mC n : Measurable (C n) := (measurable_prefix_grid_origins hb hs h1 (N n) (a n) (c n)).2
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  have lnpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have rp j n : 0<r j n := mul_pos (pow_pos (by norm_num) _) (pow_pos bp _)
  have hp j n : 0<h j n := div_pos (pow_pos (by norm_num) _) (pow_pos lp _)
  have matched n := matched_grid_meshes hb hs n
  let shrink (n : ℕ) := ((2:ℝ)⁻¹)^(n*n)
  have sp n : 0<shrink n := pow_pos (by norm_num) _
  have s1 n : shrink n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have rsmall n : r (L n) n ≤ shrink n := by
    calc
      _ = shrink n*r n n := by dsimp [r,L,shrink]; rw [pow_add]; ring
      _ ≤ shrink n := mul_le_of_le_one_right (sp n).le (matched n).2.2
  have hsmall n : h (L n) n ≤ 1 :=
    (div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n (n*n)))
      (pow_pos lp _).le).trans (matched n).2.1
  have square : Tendsto (fun n : ℕ => n*n) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id; intro n
    rcases Nat.eq_zero_or_pos n with e|p
    · simp [e]
    · simpa using Nat.mul_le_mul_left n (show 1≤n from p)
  have tiny : Tendsto (fun n => r (L n) n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (rp ..).le) rsmall
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp square
  have rate : Tendsto (fun n => X n/(-Real.log (r (L n) n))) atTop (𝓝 1) :=
    terminal_input_entropy_rate hb μ hμ erg N A mA _ (fun n => ⟨rp ..,(rsmall n).trans (s1 n)⟩) tiny
  have depth n : W n ≤ -Real.log (r (L n) n) := by
    have e := Real.log_le_log (rp ..) (rsmall n)
    dsimp [shrink] at e; rw [Real.log_pow,Real.log_inv] at e
    dsimp [W]; push_cast at e; nlinarith
  obtain ⟨B,hB⟩ := terminal_height_entropy_bound hb hs h1
  let cost := B+(b+2)
  have coarse n : H n n ≤ (n:ℝ)*Real.log 2+cost := by
    have eq := prefix_grid_entropy_recenter hb hs h1 μ (N n) (a n) (c n) (pow_pos (by norm_num : (0:ℝ)<2⁻¹) n)
    change H n n = terminalGraphGridEntropy b lam μ (N n) (A n) (C n) (r n n) (h n n) at eq
    have e := (terminal_graph_entropy_cost hb hs h1 μ (N n) (mA n) (mC n) (rp n n) (hp n n) (matched n).2.1).2
    have upper := hB μ (N n) (mC n) (hp n n) (matched n).2.1
    have cap : -Real.log (h n n) ≤ (n:ℝ)*Real.log 2 := by
      have small : ((2:ℝ)⁻¹)^n ≤ h n n := le_div_self (pow_pos (by norm_num) _).le (pow_pos lp _) (pow_le_one₀ lp.le h1.le)
      have e := Real.log_le_log (pow_pos (by norm_num) _) small
      rw [Real.log_pow,Real.log_inv] at e; linarith
    have matchX : (r n n)⁻¹ ≤ b := (matched n).1
    rw [eq]; dsimp [cost]; linarith
  have fine n : X n ≤ H (L n) n := by
    have eq := prefix_grid_entropy_recenter hb hs h1 μ (N n) (a n) (c n) (pow_pos (by norm_num : (0:ℝ)<2⁻¹) (L n))
    change H (L n) n = terminalGraphGridEntropy b lam μ (N n) (A n) (C n) (r (L n) n) (h (L n) n) at eq
    rw [eq]; exact (terminal_graph_entropy_bounds hb hs h1 μ (N n) (mA n) (mC n) (rp ..) (hp ..) (hsmall n)).2
  have castBig := tendsto_natCast_atTop_atTop (R := ℝ)
  have wide : Tendsto W atTop atTop := by
    have q := (castBig.comp square).atTop_mul_const lnpos
    simpa [W,Function.comp_def,pow_two] using q
  have early : Tendsto (fun n : ℕ => ((n:ℝ)*Real.log 2+cost)/W n) atTop (𝓝 0) := by
    have e := (castBig.const_div_atTop (1:ℝ)).add (wide.const_div_atTop cost)
    rw [add_zero] at e
    apply e.congr; intro n
    change 1/(n:ℝ)+cost/((n:ℝ)^2*Real.log 2) = ((n:ℝ)*Real.log 2+cost)/((n:ℝ)^2*Real.log 2)
    rw [add_div ((n:ℝ)*Real.log 2) cost]
    apply congrArg (· + cost/((n:ℝ)^2*Real.log 2))
    by_cases h : (n:ℝ)=0
    · simp [h]
    · field_simp [h,lnpos.ne']; ring
  intro ε hε
  let δ := min (ε/3) (1/2)
  have dp : 0<δ := lt_min (by positivity) (by norm_num)
  have d1 : δ≤1/2 := min_le_right ..
  have dε : δ≤ε/3 := min_le_left ..
  filter_upwards [rate.eventually_const_lt (show 1-δ<1 by linarith),
    early.eventually_lt_const dp,wide.eventually_gt_atTop 0] with n hx he hw
  change 1-ε ≤ (H (L n) n-H n n)/W n
  have ld := (depth n)
  have xf := (lt_div_iff₀ (hw.trans_le ld)).1 hx
  have ef := (div_lt_iff₀ hw).1 he
  apply (le_div_iff₀ hw).2
  have mult := mul_le_mul_of_nonneg_left ld (show 0≤1-δ by linarith)
  have slack := mul_nonneg (show 0≤ε-2*δ by linarith) hw.le
  nlinarith only [xf,ef,mult,slack,fine n,coarse n]

/-- For sufficiently deep windows the bound holds simultaneously for
all translations. Thus it can be integrated against the random grid. -/
theorem takagi_long_planar_window_uniform {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let H (j n : ℕ) (g : ℝ × ℝ) := prefixGridEntropy b lam μ (N n) g.1 g.2 (((2:ℝ)⁻¹)^j)
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ g,
      1-ε ≤ (H (n+n*n) n g - H n n g)/((n:ℝ)^2*Real.log 2) := by
  classical
  intro N H ε hp
  let ok (n : ℕ) (g : ℝ × ℝ) := 1-ε ≤ (H (n+n*n) n g-H n n g)/((n:ℝ)^2*Real.log 2)
  let pick (n : ℕ) : ℝ × ℝ := if h : ∃ g, ¬ok n g then h.choose else (0,0)
  have e := takagi_long_planar_window_moving hb hs h1 μ hμ erg (fun n => (pick n).1) (fun n => (pick n).2) ε hp
  filter_upwards [e] with n hn
  change ok n (pick n) at hn
  intro g
  by_contra bad
  have hex : ∃ x, ¬ok n x := ⟨g,bad⟩
  have hbad : ¬ok n (pick n) := by simpa only [pick,dif_pos hex] using hex.choose_spec
  exact hbad hn

end Takagi.Prof