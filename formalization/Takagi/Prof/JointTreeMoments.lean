import Takagi.Prof.PLBasic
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
import Takagi.Prof.PlanarCPLower
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.MarkedFlip
import Takagi.Prof.ExponentialPieceModel
import Takagi.Prof.ConjugateLocalHeight
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ConjugateDirectionLaw
import Takagi.Prof.ConjugateSampling
import Takagi.Prof.ConjugateFullDerivative
import Takagi.Prof.ExternalEventHeight
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.ComplexPlacement
import Takagi.Prof.ComplexRescaling
import Takagi.Prof.ComplexChildren
import Takagi.Prof.ComplexCantorCoding
import Takagi.Prof.ComplexCantorGeometry
import Takagi.VecMoments
import Takagi.ComplexCantorEscape

/-! # Vector Fourier moments of the joint direction law on the complex tree

The tree points carry a parameter `w` and the past slope at `w`. Along the
tree the parameter contracts by `|c|^n` and the slope by `q^n` per level. In
each direction the projection therefore has scales `max(α |c|^{nk}, β q^{nk})`
whose ratios lie between the two contractions, and the escape property of the
blocks gives one escaping child at every node. No relation between `|c|` and
`q` is needed. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology InnerProductSpace

theorem max_mul_ratio {α β r s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    min r s * max α β ≤ max (α * r) (β * s) ∧ max (α * r) (β * s) ≤ max r s * max α β := by
  constructor
  · rcases le_total α β with h | h
    · rw [max_eq_right h]
      exact le_max_of_le_right (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hβ)
    · rw [max_eq_left h]
      exact le_max_of_le_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hα)
  · apply max_le
    · rw [mul_comm]; exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hα (hr.trans (le_max_left _ _))
    · rw [mul_comm]; exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hβ (hr.trans (le_max_left _ _))

namespace ComplexSlopeBlocks
variable {c : ℂ} {q : ℝ} (D : ComplexSlopeBlocks c q)

/-- Coordinates `(A, Re w, -Im w)` of a tree point, with the slope affine in the
tail height and the parameter affine in the tail point. -/
def jointDirection (U : ℕ → ℝ) (a m : ℂ) (b H : ℝ) (v : FourAddress) : HSpace 3 :=
  toH ![b + H * D.tailHeight U v 0, (a + m * D.tailPoint U v 0).re, -(a + m * D.tailPoint U v 0).im]

theorem inner_jointDirection (U : ℕ → ℝ) (a m : ℂ) (b H : ℝ) (v : FourAddress) (e : HSpace 3) :
    ⟪e, D.jointDirection U a m b H v⟫_ℝ =
      e 0 * (b + H * D.tailHeight U v 0) + ((⟨e 1, e 2⟩ : ℂ) * (a + m * D.tailPoint U v 0)).re := by
  simp only [jointDirection, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    toH_apply, Complex.mul_re]
  simp; ring

private lemma height_le (hq : 0 < q) (h1 : q < 1) (U) (v) (k) :
    |D.tailHeight U v k| ≤ 1/(1-q) := by
  let V := D.phaseAt U v k
  let x := D.tailPoint U v k
  simpa [tailHeight,complexSlopeSeries,realSlopeSeries,V,x] using
    realSlopeSeries_abs_le hq.le h1 1 (fun i => V i+(x/c^i).re) 0

theorem measurable_jointDirection (nz : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 < q) (h1 : q < 1)
    (U : ℕ → ℝ) (a m : ℂ) (b H : ℝ) : Measurable (D.jointDirection U a m b H) := by
  have cx := D.tailPoint_continuous nz hc hq.le h1 U
  have cy := D.tailHeight_continuous nz hc hq.le h1 U
  apply measurable_toH.comp
  apply measurable_pi_lambda; intro i
  fin_cases i
  · exact (measurable_const.add (measurable_const.mul cy.measurable))
  · exact Complex.continuous_re.measurable.comp (measurable_const.add (measurable_const.mul cx.measurable))
  · exact (Complex.continuous_im.measurable.comp (measurable_const.add (measurable_const.mul cx.measurable))).neg

/-- **Lemma D.2 for the joint direction law, at every ratio of contractions.** -/
theorem jointDirection_vecMoments (nz : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 < q) (h1 : q < 1)
    (U : ℕ → ℝ) (a m : ℂ) (b H : ℝ) (hm : m ≠ 0) (hH : 0 < H) :
    VecFourierMoments (fourLaw.map (D.jointDirection U a m b H)) := by
  classical
  set n := D.n
  set ρc := ‖c‖ ^ n
  set ρq := q ^ n
  have ρc0 : 0 < ρc := pow_pos (norm_pos_iff.2 nz) n
  have ρq0 : 0 < ρq := pow_pos hq n
  have ρc1 : ρc < 1 := pow_lt_one₀ (norm_nonneg c) hc D.depth_pos.ne'
  have ρq1 : ρq < 1 := pow_lt_one₀ hq.le h1 D.depth_pos.ne'
  have mpos : 0 < ‖m‖ := norm_pos_iff.2 hm
  set X := D.tailPoint U
  set Y := D.tailHeight U
  set G := D.jointDirection U a m b H
  have mG : Measurable G := D.measurable_jointDirection nz hc hq h1 U a m b H
  set Dd := 2 * D.κ + 2 / (1 - q)
  have Ddp : 0 < Dd := by have := D.radius_pos; have : 0 < 1 - q := by linarith
                          positivity
  change VecFourierMoments ((digitLaw 4).map G)
  refine vecFourierMoments_of_digits (by norm_num) G mG (D := Dd) (g := D.δ / 2)
    (r₁ := min ρc ρq) (r₂ := max ρc ρq) (c₀ := min ‖m‖ H / 2) Ddp (half_pos D.width_pos)
    (lt_min ρc0 ρq0) (min_le_max) (max_lt ρc1 ρq1) (half_pos (lt_min mpos hH)) ?_
  intro e he
  set ε : ℂ := ⟨e 1, e 2⟩
  set α := ‖ε‖ * ‖m‖
  set β := |e 0| * H
  have unit : e 0 ^ 2 + ‖ε‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_eq e
    rw [he] at h
    have s := congrArg (· ^ 2) h
    simp only [one_pow] at s
    rw [Real.sq_sqrt (by positivity), Fin.sum_univ_three] at s
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Real.norm_eq_abs, sq_abs] at s
    simp only [ε]; nlinarith [s]
  have α0 : 0 ≤ α := by positivity
  have β0 : 0 ≤ β := by positivity
  let σ (k : ℕ) := max (α * ρc ^ k) (β * ρq ^ k)
  have e0big : ‖ε‖ < 1/2 → 1/2 ≤ |e 0| := by
    intro h
    by_contra h'; push_neg at h'
    have : e 0 ^ 2 < 1/4 := by rw [← sq_abs]; nlinarith [abs_nonneg (e 0)]
    have : ‖ε‖ ^ 2 < 1/4 := by nlinarith [norm_nonneg ε]
    linarith
  have σpos : ∀ k, 0 < σ k := by
    intro k
    rcases lt_or_le ‖ε‖ (1/2) with h | h
    · exact lt_max_of_lt_right (mul_pos (mul_pos (by linarith [e0big h]) hH) (pow_pos ρq0 k))
    · exact lt_max_of_lt_left (mul_pos (mul_pos (by linarith) mpos) (pow_pos ρc0 k))
  refine ⟨σ, ⟨σpos, fun k => ?_, fun k => ?_, ?_⟩, ?_, ?_⟩
  · have r := (max_mul_ratio (mul_nonneg α0 (pow_nonneg ρc0.le k)) (mul_nonneg β0 (pow_nonneg ρq0.le k))
      ρc0.le ρq0.le).1
    simpa only [σ, pow_succ, mul_assoc] using r
  · have r := (max_mul_ratio (mul_nonneg α0 (pow_nonneg ρc0.le k)) (mul_nonneg β0 (pow_nonneg ρq0.le k))
      ρc0.le ρq0.le).2
    simpa only [σ, pow_succ, mul_assoc] using r
  · show min ‖m‖ H / 2 ≤ max (α * ρc ^ 0) (β * ρq ^ 0)
    simp only [pow_zero, mul_one]
    rcases lt_or_le ‖ε‖ (1/2) with h | h
    · have h0 := e0big h
      refine le_max_of_le_right ?_
      calc min ‖m‖ H / 2 ≤ H / 2 := by linarith [min_le_right ‖m‖ H]
        _ ≤ |e 0| * H := by nlinarith
    · refine le_max_of_le_left ?_
      calc min ‖m‖ H / 2 ≤ ‖m‖ / 2 := by linarith [min_le_left ‖m‖ H]
        _ ≤ ‖ε‖ * ‖m‖ := by nlinarith
  · -- diameters
    intro k v w agree
    have cyl : w ∈ PiNat.cylinder v k := fun i hi => (agree i hi).symm
    obtain ⟨dx, dy⟩ := D.prefix_differences nz hc hq.le h1 U v w k cyl
    rw [D.inner_jointDirection, D.inner_jointDirection]
    have eq : e 0 * (b + H * Y v 0) + (ε * (a + m * X v 0)).re -
        (e 0 * (b + H * Y w 0) + (ε * (a + m * X w 0)).re) =
        -(e 0 * H * ρq ^ k * (Y w k - Y v k) + (ε * m * (c ^ n) ^ k * (X w k - X v k)).re) := by
      have e1 : Y w 0 = Y v 0 + ρq ^ k * (Y w k - Y v k) := by rw [← dy]; ring
      have e2 : X w 0 = X v 0 + (c ^ n) ^ k * (X w k - X v k) := by rw [← dx]; ring
      rw [e1, e2]; simp only [mul_add, Complex.add_re]; ring_nf
    rw [eq, abs_neg]
    have bx : ‖X w k - X v k‖ ≤ 2 * D.κ :=
      (norm_sub_le _ _).trans ((add_le_add (D.tailPoint_bound hc U w k) (D.tailPoint_bound hc U v k)).trans_eq (by ring))
    have by' : |Y w k - Y v k| ≤ 2 / (1 - q) :=
      (abs_sub _ _).trans ((add_le_add (D.height_le hq h1 U w k) (D.height_le hq h1 U v k)).trans_eq (by ring))
    have t1 : |e 0 * H * ρq ^ k * (Y w k - Y v k)| ≤ σ k * (2 / (1 - q)) := by
      rw [abs_mul]
      apply mul_le_mul _ by' (abs_nonneg _) (σpos k).le
      rw [abs_mul, abs_mul, abs_of_pos hH, abs_of_pos (pow_pos ρq0 k)]
      exact le_max_right _ _
    have t2 : |(ε * m * (c ^ n) ^ k * (X w k - X v k)).re| ≤ σ k * (2 * D.κ) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      apply mul_le_mul _ bx (norm_nonneg _) (σpos k).le
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact le_max_left _ _
    calc _ ≤ |e 0 * H * ρq ^ k * (Y w k - Y v k)| + |(ε * m * (c ^ n) ^ k * (X w k - X v k)).re| :=
          abs_add _ _
      _ ≤ σ k * (2 / (1 - q)) + σ k * (2 * D.κ) := add_le_add t1 t2
      _ = Dd * σ k := by simp only [Dd]; ring
  · -- escaping children
    intro k u z
    let vs : FourAddress := fun i => if h : i < k then u ⟨i, h⟩ else 0
    let Vk := D.phaseAt U vs k
    let βc : ℂ := ε * m * (c ^ n) ^ k
    let γ : ℝ := e 0 * H * ρq ^ k
    let K0 := ⟪e, G vs⟫_ℝ - (βc * X vs k).re - γ * Y vs k
    let l : Fin 4 → ℝ := ![βc.re, -βc.im, γ, K0 - z]
    have lb : σ k ≤ 2 * ‖l‖ := by
      have n0 : |βc.re| ≤ ‖l‖ := by simpa [l] using norm_le_pi_norm l 0
      have n1 : |βc.im| ≤ ‖l‖ := by simpa [l] using norm_le_pi_norm l 1
      have n2 : |γ| ≤ ‖l‖ := by simpa [l] using norm_le_pi_norm l 2
      apply max_le
      · have : ‖βc‖ = α * ρc ^ k := by simp only [βc, norm_mul, norm_pow, α, ρc]
        rw [← this]
        exact (Complex.norm_le_abs_re_add_abs_im βc).trans (by linarith)
      · have : |γ| = β * ρq ^ k := by
          simp only [γ, abs_mul, abs_of_pos hH, abs_of_pos (pow_pos ρq0 k), β]
        rw [← this]; linarith [norm_nonneg l]
    have lpos : 0 < ‖l‖ := by linarith [σpos k]
    have nonzero : l ≠ 0 := fun h => by rw [h, norm_zero] at lpos; exact lt_irrefl _ lpos
    obtain ⟨j, esc⟩ := D.escape Vk l nonzero
    refine ⟨j, fun v hv => ?_⟩
    have agree : ∀ i < k, v i = vs i := by
      intro i hi
      have := hv ⟨i, by omega⟩
      simpa [vs, hi, Fin.snoc, hi] using this
    have digit : v k = j := by simpa using hv (Fin.last k)
    have cyl : v ∈ PiNat.cylinder vs k := fun i hi => agree i hi
    have ph : D.phaseAt U v k = Vk := D.phaseAt_eq U v vs k agree
    have mem := D.tailPoint_mem hc U v k
    change X v k ∈ closedBall (D.center (D.phaseAt U v k) (v k)) _ at mem
    rw [ph, digit] at mem
    have out := esc _ mem
    have hy : Y v k = complexSlopeSeries c q Vk (X v k) := by
      simp only [Y, X, tailHeight, ph]
    rw [← hy] at out
    obtain ⟨dx, dy⟩ := D.prefix_differences nz hc hq.le h1 U vs v k cyl
    have val : ⟪e, G v⟫_ℝ - z = complexPlaneValue l (X v k) (Y v k) := by
      have e1 : D.tailHeight U v 0 = D.tailHeight U vs 0 + ρq ^ k * (Y v k - Y vs k) := by
        rw [← dy]; ring
      have e2 : D.tailPoint U v 0 = D.tailPoint U vs 0 + (c ^ n) ^ k * (X v k - X vs k) := by
        rw [← dx]; ring
      simp only [G, K0, l, complexPlaneValue, D.inner_jointDirection, γ, βc]
      rw [e1, e2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.cons_val_three, mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [val]
    calc D.δ / 2 * σ k ≤ D.δ * ‖l‖ := by nlinarith [D.width_pos]
      _ ≤ _ := out.le

end ComplexSlopeBlocks

end Takagi.Prof