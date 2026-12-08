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
import Takagi.Prof.ComplexDirectionMeasure
import Takagi.Prof.ErgodicHeightTransfer
import Takagi.Prof.ColumnHeightWindows
import Takagi.Prof.ColumnLimit
import Takagi.Prof.SupportedPerturbation
import Takagi.Prof.ComplexHeightPieces
import Takagi.Prof.JointTreeMoments
import Takagi.Prof.ComplexPhysicalDirections
import Takagi.Prof.ComplexConjugateHeightOne

/-! # The joint direction law at a stationary centre, at every amplitude

At almost every centre phase there is a law on directions `(A, Re w, -Im w)`
with vector Fourier moments, carried by points at which every neighbourhood
has positive parameter area under `w ↦ (A(w), Re w, -Im w)`. Here `A` is the
centre slope of the perturbation by the physical translation of parameter
`w`. Unlike the scalar construction no relation between `|c|` and `(bλ)⁻¹` is
assumed. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- The tree of the past slope near a point, with the affine relations between
the tree points, the parameter and the slope. -/
theorem complex_past_tree {c : ℂ} {q : ℝ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (x₀ : ℂ) (r : ℝ) (hr : 0<r) :
    ∃ (D : ComplexSlopeBlocks c q) (W : ℕ → ℝ) (a : ℂ) (l : ℕ) (C : ℝ),
      (∀ v, c*(a+c^l*D.tailPoint W v 0) ∈ ball x₀ r) ∧
      (∀ v, ContinuousAt (complexPastSlope c q U) (c*(a+c^l*D.tailPoint W v 0))) ∧
      (∀ v, complexPastSlope c q U (c*(a+c^l*D.tailPoint W v 0)) = C + (q*q^l)*D.tailHeight W v 0) := by
  classical
  obtain ⟨D⟩ := exists_complexSlopeBlocks nz hc irr hq h1
  let V (i : ℕ) := U (i+1)
  obtain ⟨l,ok⟩ := (D.place (r/‖c‖) (div_pos hr (norm_pos_iff.mpr nz))).exists
  obtain ⟨a,inside,clear⟩ := ok V (x₀/c)
  let W := complexTailPhase c V l a
  let t (v : FourAddress) := D.tailPoint W v 0
  let p (v : FourAddress) := a+c^l*t v
  let x (v : FourAddress) := c*p v
  let P := complexPastSlope c q U
  let C := q*complexSlopePrefix c q V l a
  let H := q*q^l
  let J := Metric.closedBall a (D.κ*‖c‖^l)
  have ain : a ∈ J := Metric.mem_closedBall_self (mul_nonneg D.radius_pos.le (pow_nonneg (norm_nonneg c) _))
  have pin (v) : p v ∈ J := by
    change ‖(a+c^l*t v)-a‖ ≤ D.κ*‖c‖^l
    rw [add_sub_cancel_left,norm_mul,norm_pow,mul_comm D.κ]
    exact mul_le_mul_of_nonneg_left (D.tailPoint_bound hc W v 0) (by positivity)
  have coord (v) : P (x v) = C+H*D.tailHeight W v 0 := by
    change complexPastSlope c q U (c*p v) = _
    rw [complexPastSlope_shift c, mul_div_cancel_left₀ _ nz]
    have rec := complexSlopeSeries_rescale nz hq.le h1 V l (convex_closedBall a _).isPreconnected clear ain (pin v)
    change complexSlopeSeries c q V (p v) = _ at rec
    change q*complexSlopeSeries c q V (p v) = C+H*D.tailHeight W v 0
    rw [rec]; change q*(_+q^l*complexSlopeSeries c q W (t v)) = q*_+(q*q^l)*complexSlopeSeries c q W (t v); ring
  refine ⟨D, W, a, l, C, fun v => ?_, fun v => ?_, coord⟩
  · have h := inside (pin v)
    change ‖p v-x₀/c‖ < r/‖c‖ at h
    change ‖c*p v-x₀‖ < r
    rw [show c*p v-x₀=c*(p v-x₀/c) by field_simp; ring,norm_mul,mul_comm]
    exact (lt_div_iff₀ (norm_pos_iff.mpr nz)).mp h
  · have regular (i : ℕ) : p v ∉ complexKinkLevel c (V i) i := by
      by_cases small : i < l
      · exact Set.disjoint_left.mp (clear i small) (pin v)
      · let j := i-l
        have idx : j+l=i := Nat.sub_add_cancel (by omega)
        intro hit
        obtain ⟨a',m,hm⟩ := hit
        apply D.tailPoint_regular nz hc W v j 0
        refine ⟨a',m,?_⟩
        change complexTailPhase c V l a j+(t v/c^j).re = PLProfile.knot a' + m
        have rec : p v/c^i=a/c^i+t v/c^j := by
          dsimp [p]; rw [←idx,pow_add]; field_simp [nz]; ring
        rw [←hm,rec,Complex.add_re]; simp only [complexTailPhase,idx]; ring
    have cont : ContinuousAt (complexSlopeSeries c q V) (p v) :=
      complexSlopeSeries_continuousAt_family c hq.le h1 (fun _ => V) id (p v)
        (fun _ => continuousAt_const) continuousAt_id regular
    have eq : x v / c = p v := mul_div_cancel_left₀ _ nz
    rw [←eq] at cont
    change ContinuousAt (complexPastSlope c q U) (x v)
    simp_rw [show complexPastSlope c q U = (fun z => q*complexSlopeSeries c q V (z/c)) from
      funext (complexPastSlope_shift c q U)]
    exact continuousAt_const.mul (cont.comp (f := fun z : ℂ => z/c) (by fun_prop))

/-- Directions `(A, Re w, -Im w)` of the perturbation with parameter `w`. -/
def centerDirection (b lam : ℝ) (c : ℂ) (V : PhaseSpace) (N : ℕ) (w : ℂ) : HSpace 3 :=
  toH ![complexCenterSlope b lam c V N w, w.re, -w.im]

theorem measurable_centerDirection {b lam : ℝ} {c : ℂ} (q0 : 0 ≤ (b*lam)⁻¹) (q1 : (b*lam)⁻¹ < 1) (N : ℕ) :
    Measurable (fun p : PhaseSpace × ℂ => centerDirection b lam c p.1 N p.2) := by
  have mA := measurable_complexCenterSlope (c := c) q0 q1 (cut := fun _ => N) measurable_const
  apply measurable_toH.comp
  apply measurable_pi_lambda; intro i
  fin_cases i
  · exact mA
  · exact Complex.continuous_re.measurable.comp measurable_snd
  · exact (Complex.continuous_im.measurable.comp measurable_snd).neg

set_option maxHeartbeats 800000 in
/-- **The joint direction law at a stationary centre, at every amplitude.** -/
theorem complex_joint_direction_law {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n≠(r:ℂ)) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ ω : Measure (HSpace 3), IsProbabilityMeasure ω ∧ VecFourierMoments ω ∧
      ∀ N : ℕ, ∀ᵐ θ ∂ω, ∀ O ∈ 𝓝 θ,
        ((volume.restrict (ball (0:ℂ) 1)).map (centerDirection b lam c V N)) O ≠ 0 := by
  let q := (b*lam)⁻¹
  have bl := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bl).trans hs
  have bp := mul_pos bl lp
  have qp : 0<q := inv_pos.mpr bp
  have q1 : q<1 := (inv_lt_one₀ bp).2 ((inv_lt_iff_one_lt_mul₀' bl).1 hs)
  filter_upwards [stationary_scaled_avoids_knots bl.ne' (norm_nonneg c) hc μ inv
    (fun n => (n:ℤ)) (fun n => ‖c‖^n) (fun n => by rw [abs_of_nonneg (pow_nonneg (norm_nonneg c) _)])] with V h
  obtain ⟨d,hd,clear⟩ := h
  let R := min d 1
  have Rp : 0 < R := lt_min hd zero_lt_one
  let U (k : ℕ) := phaseLift (V (-(k:ℤ)))
  let P := complexPastSlope c q U
  obtain ⟨D, W, a, l, C, inside, cont, coord⟩ := complex_past_tree nz hc irr qp q1 U 0 R Rp
  let x (v : FourAddress) := c*(a+c^l*D.tailPoint W v 0)
  let G := D.jointDirection W (c*a) (c*c^l) (C - P 0) (q*q^l)
  have Gx (v : FourAddress) : G v = toH ![P (x v) - P 0, (x v).re, -(x v).im] := by
    have e1 : c*a + c*c^l*D.tailPoint W v 0 = x v := by simp only [x]; ring
    have e2 : C - P 0 + q*q^l*D.tailHeight W v 0 = P (x v) - P 0 := by
      have := coord v; simp only [P, x] at this ⊢; linarith
    simp only [G, ComplexSlopeBlocks.jointDirection, e1, e2]
  have mG := D.measurable_jointDirection nz hc qp q1 W (c*a) (c*c^l) (C - P 0) (q*q^l)
  refine ⟨fourLaw.map G, isProbabilityMeasure_map mG.aemeasurable,
    D.jointDirection_vecMoments nz hc qp q1 W (c*a) (c*c^l) (C - P 0) (q*q^l)
      (mul_ne_zero nz (pow_ne_zero _ nz)) (mul_pos qp (pow_pos qp _)), fun N => ?_⟩
  have agrees (w : ℂ) (hw : w ∈ ball 0 R) : complexCenterSlope b lam c V N w = P w - P 0 := by
    have wn : ‖w‖<d := (show ‖w‖<R by simpa [mem_ball,dist_zero_right] using hw).trans_le (min_le_left _ _)
    have each (j : ℕ) : tentSlope (phaseLift (V j)+(c^j*w).re)=tentSlope (phaseLift (V j)) := by
      let g := ‖c‖^j
      have gp : 0<g := pow_pos (norm_pos_iff.mpr nz) _
      have bound : |(c^j*w).re/g|<d := by
        rw [abs_div,abs_of_pos gp,div_lt_iff₀ gp]
        calc
          _ ≤ ‖c^j*w‖ := Complex.abs_re_le_norm _
          _ = g*‖w‖ := by simp [g,norm_mul,norm_pow]
          _ < _ := by simpa [mul_comm] using mul_lt_mul_of_pos_left wn gp
      have eq := clear ((c^j*w).re/g) bound j
      change pidx (phaseLift (V j)+g*((c^j*w).re/g))=_ at eq
      rw [mul_div_cancel₀ _ gp.ne'] at eq
      exact tentSlope_eq_of_half_index eq
    simp only [complexCenterSlope,each,sub_self,mul_zero,Finset.sum_const_zero,add_zero,P,U,q]
  have mFull : Measurable (centerDirection b lam c V N) := by
    have h := measurable_centerDirection (b := b) (lam := lam) (c := c) qp.le q1 N
    have e : centerDirection b lam c V N = (fun p : PhaseSpace × ℂ => centerDirection b lam c p.1 N p.2) ∘
        (fun w : ℂ => (V, w)) := rfl
    rw [e]; exact h.comp (measurable_prodMk_left)
  have cG : Continuous G := by
    have cx := D.tailPoint_continuous nz hc qp.le q1 W
    have cy := D.tailHeight_continuous nz hc qp.le q1 W
    apply (PiLp.continuous_equiv_symm 2 _).comp
    apply continuous_pi; intro i
    fin_cases i
    · exact continuous_const.add (continuous_const.mul cy)
    · exact Complex.continuous_re.comp (continuous_const.add (continuous_const.mul cx))
    · exact (Complex.continuous_im.comp (continuous_const.add (continuous_const.mul cx))).neg
  have range_ae : ∀ᵐ θ ∂fourLaw.map G, θ ∈ range G :=
    ae_map_mem_range G (isCompact_range cG).isClosed.measurableSet fourLaw
  filter_upwards [range_ae] with θ hθ
  obtain ⟨v, rfl⟩ := hθ
  intro O hO
  let F (w : ℂ) : HSpace 3 := toH ![P w - P 0, w.re, -w.im]
  have xin : x v ∈ ball (0:ℂ) R := inside v
  have localEq : centerDirection b lam c V N =ᶠ[𝓝 (x v)] F :=
    mem_of_superset (isOpen_ball.mem_nhds xin) fun w hw => by
      simp only [mem_setOf_eq, centerDirection, F, agrees w hw]
  have cF : ContinuousAt F (x v) := by
    apply (PiLp.continuous_equiv_symm 2 _).continuousAt.comp
    apply continuousAt_pi.2; intro i
    fin_cases i
    · exact (cont v).sub continuousAt_const
    · exact Complex.continuous_re.continuousAt
    · exact Complex.continuous_im.continuousAt.neg
  have cD : ContinuousAt (centerDirection b lam c V N) (x v) := cF.congr localEq.symm
  have val : centerDirection b lam c V N (x v) = G v := by
    rw [localEq.eq_of_nhds, Gx v]
  rw [← val] at hO
  have nb : centerDirection b lam c V N ⁻¹' O ∩ ball 0 1 ∈ 𝓝 (x v) :=
    inter_mem (cD hO) (isOpen_ball.mem_nhds (ball_subset_ball (min_le_right d 1) xin))
  have pos := Measure.measure_pos_of_mem_nhds volume nb
  refine (pos.trans_le ?_).ne'
  calc volume (centerDirection b lam c V N ⁻¹' O ∩ ball 0 1)
      = (volume.restrict (ball (0:ℂ) 1)) (centerDirection b lam c V N ⁻¹' O) :=
        (Measure.restrict_apply' measurableSet_ball).symm
    _ ≤ _ := Measure.le_map_apply mFull.aemeasurable O

end Takagi.Prof