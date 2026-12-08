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
import Takagi.Prof.ErgodicHeightTransfer
import Takagi.Prof.ColumnHeightWindows
import Takagi.Prof.ColumnLimit
import Takagi.Prof.SupportedPerturbation
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.ComplexPlacement
import Takagi.Prof.ComplexRescaling
import Takagi.Prof.ComplexChildren
import Takagi.Prof.ComplexCantorCoding
import Takagi.Prof.ComplexCantorGeometry
import Takagi.Prof.ComplexDirectionMeasure
import Takagi.NonunitHeightOne
import Takagi.ConjugateDirectionMoments
import Takagi.Prof.ComplexPhysicalDirections
import Takagi.Prof.ComplexHeightPieces

/-! # A nonreal contracting conjugate of moderate modulus

The conjugate argument for a nonreal contracting conjugate `c` of the base
with `b λ |c| < 1`. The parameter runs over the complex unit disc. The future
part of the height difference is differentiable, the past part is locally
affine, and the fair quaternary probability on the Cantor set of continuity
points of the complex past slope gives a direction law with Fourier moments
in the essential support of the physical slope coefficient. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

theorem fourLaw_eq_digitLaw : fourLaw = digitLaw 4 := rfl

theorem firstDiff_eq_of_agree' {α : Type*} {v w : ℕ → α} {k : ℕ} (agree : ∀ i < k, v i = w i)
    (ne : v k ≠ w k) : PiNat.firstDiff w v = k := by
  have hne : w ≠ v := fun h => ne (h ▸ rfl)
  rcases lt_trichotomy (PiNat.firstDiff w v) k with lt | eq | gt
  · exact absurd (agree _ lt).symm (PiNat.apply_firstDiff_ne hne)
  · exact eq
  · exact absurd (PiNat.apply_eq_of_lt_firstDiff gt).symm ne

theorem complexSlopeSeries_abs_le {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) (c : ℂ) (U : ℕ → ℝ) (w : ℂ) :
    |complexSlopeSeries c q U w| ≤ 1/(1-q) := by
  have S := summable_geometric_of_lt_one hq h1
  have bound (i : ℕ) : ‖q^i*tentSlope (U i+(w/c^i).re)‖ ≤ q^i := norm_mul_tentSlope_le hq i _
  calc |complexSlopeSeries c q U w| ≤ ∑' i, q^i := by
        rw [← Real.norm_eq_abs]; exact tsum_of_norm_bounded S.hasSum bound
    _ = 1/(1-q) := by rw [tsum_geometric_of_lt_one hq h1, one_div]

namespace ComplexSlopeBlocks
variable {c : ℂ} {q : ℝ} (D : ComplexSlopeBlocks c q)

/-- The heights of the complex Cantor branches form a law with Fourier moments. -/
theorem fourierMoments_tailHeight (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (hq : 0 < q) (h1 : q < 1)
    (W : ℕ → ℝ) {C H : ℝ} (hH : 0 < H) :
    FourierMoments (fourLaw.map (fun v => C + H * D.tailHeight W v 0)) := by
  rw [fourLaw_eq_digitLaw]
  have cont := D.tailHeight_continuous hc0 hc hq.le h1 W
  have mf : Measurable (fun v : ℕ → Fin 4 => C + H * D.tailHeight W v 0) :=
    (continuous_const.add (continuous_const.mul cont)).measurable
  have rn : 0 < q ^ D.n := pow_pos hq _
  have r1 : q ^ D.n < 1 := pow_lt_one₀ hq.le h1 D.depth_pos.ne'
  have B : 0 < 1 - q := by linarith
  apply fourierMoments_of_digits (by norm_num) _ mf (D := H * (2 / (1 - q))) (g := H * D.δ)
    (by positivity) (mul_pos hH D.width_pos) rn r1
  · intro k v w agree
    have cyl : w ∈ PiNat.cylinder v k := fun i hi => (agree i hi).symm
    obtain ⟨_, eq⟩ := D.prefix_differences hc0 hc hq.le h1 W v w k cyl
    have e : (C + H * D.tailHeight W v 0) - (C + H * D.tailHeight W w 0) =
        -(H * ((q ^ D.n) ^ k * (D.tailHeight W w k - D.tailHeight W v k))) := by
      rw [← eq]; ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos hH, abs_of_pos (pow_pos rn k),
      show H * ((q ^ D.n) ^ k * |D.tailHeight W w k - D.tailHeight W v k|) =
        H * |D.tailHeight W w k - D.tailHeight W v k| * (q ^ D.n) ^ k by ring]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg rn.le _)
    apply mul_le_mul_of_nonneg_left _ hH.le
    have a1 := complexSlopeSeries_abs_le hq.le h1 c (D.phaseAt W w k) (D.tailPoint W w k)
    have a2 := complexSlopeSeries_abs_le hq.le h1 c (D.phaseAt W v k) (D.tailPoint W v k)
    change |complexSlopeSeries c q _ _ - complexSlopeSeries c q _ _| ≤ _
    calc _ ≤ |complexSlopeSeries c q (D.phaseAt W w k) (D.tailPoint W w k)| +
          |complexSlopeSeries c q (D.phaseAt W v k) (D.tailPoint W v k)| := abs_sub _ _
      _ ≤ 1 / (1 - q) + 1 / (1 - q) := add_le_add a1 a2
      _ = 2 / (1 - q) := by ring
  · intro k v w agree ne
    have fd := firstDiff_eq_of_agree' agree ne
    have hne : w ≠ v := fun h => ne (h ▸ rfl)
    have sep := D.height_first_difference hc0 hc hq h1 W hne
    rw [fd] at sep
    have e : (C + H * D.tailHeight W v 0) - (C + H * D.tailHeight W w 0) =
        -(H * (D.tailHeight W w 0 - D.tailHeight W v 0)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos hH, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hH.le
    rw [mul_comm]; exact sep.le

end ComplexSlopeBlocks

/-- Complex directions from the kinks with Fourier moments. -/
theorem complex_past_direction_fourier {c : ℂ} {q : ℝ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (x₀ : ℂ) (r : ℝ) (hr : 0<r) :
    ∃ x : FourAddress → ℂ, range x ⊆ Metric.ball x₀ r ∧
      (∀ z ∈ range x, ContinuousAt (complexPastSlope c q U) z) ∧
      Continuous (fun v => complexPastSlope c q U (x v)) ∧
      ∀ a : ℝ, FourierMoments (fourLaw.map (fun v => complexPastSlope c q U (x v) + a)) := by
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
  have hH : 0 < H := mul_pos hq (pow_pos hq _)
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
  have yC : Continuous (fun v => P (x v)) := by
    simp only [coord]; exact continuous_const.add
      (continuous_const.mul (D.tailHeight_continuous nz hc hq.le h1 W))
  refine ⟨x,?_,?_,yC,?_⟩
  · rintro _ ⟨v,rfl⟩
    have h := inside (pin v)
    change ‖p v-x₀/c‖ < r/‖c‖ at h
    change ‖c*p v-x₀‖ < r
    rw [show c*p v-x₀=c*(p v-x₀/c) by field_simp; ring,norm_mul,mul_comm]
    exact (lt_div_iff₀ (norm_pos_iff.mpr nz)).mp h
  · rintro _ ⟨v,rfl⟩
    have regular (i : ℕ) : p v ∉ complexKinkLevel c (V i) i := by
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
  · intro b
    have e : (fun v => P (x v) + b) = (fun v => (C + b) + H * D.tailHeight W v 0) := by
      funext v; rw [coord]; ring
    change FourierMoments (fourLaw.map (fun v => P (x v) + b))
    rw [e]
    exact D.fourierMoments_tailHeight nz hc hq h1 W hH

/-- A direction law with Fourier moments in the essential support of a
coefficient on the complex unit disc that agrees with a translated complex
past slope near zero. -/
theorem complex_direction_law_fourier {c : ℂ} {q d : ℝ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (d0 : 0<d) (d1 : d≤1) (a : ℝ) {A : ℂ → ℝ}
    (mA : Measurable A) (agree : ∀ w ∈ ball 0 d, A w=complexPastSlope c q U w+a) :
    ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧
      ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℂ) 1)).map A) s ≠ 0 := by
  obtain ⟨x,inc,cont,yC,fm⟩ := complex_past_direction_fourier nz hc irr hq h1 U 0 d d0
  let P := complexPastSlope c q U
  let g (v : FourAddress) := P (x v) + a
  have gC : Continuous g := yC.add continuous_const
  let ω := fourLaw.map g
  have compact : IsCompact (range g) := isCompact_range gC
  have carry : ∀ᵐ t ∂ω, t ∈ range g :=
    (ae_map_iff gC.measurable.aemeasurable compact.isClosed.measurableSet).2
      (Eventually.of_forall fun v => mem_range_self v)
  refine ⟨ω,isProbabilityMeasure_map gC.measurable.aemeasurable,fm a,?_⟩
  filter_upwards [carry] with t ht
  obtain ⟨v,rfl⟩ := ht
  intro s hs
  obtain ⟨o,os,mo,uo⟩ := _root_.mem_nhds_iff.1 hs
  have uin := inc (mem_range_self v)
  have localEq : A =ᶠ[𝓝 (x v)] (fun w => P w+a) :=
    mem_of_superset (isOpen_ball.mem_nhds uin) (fun w hw => agree w hw)
  have ca : ContinuousAt A (x v) :=
    ((cont _ (mem_range_self v)).add continuousAt_const).congr_of_eventuallyEq localEq
  have own : A (x v) ∈ o := by simpa only [agree (x v) uin,g,P] using uo
  have pre := ca (mo.mem_nhds own)
  have ballmem : ball (0:ℂ) 1 ∈ 𝓝 (x v) := isOpen_ball.mem_nhds (ball_subset_ball d1 uin)
  have positive : 0 < volume ((A ⁻¹' o) ∩ ball (0:ℂ) 1) := Measure.measure_pos_of_mem_nhds volume (inter_mem pre ballmem)
  have cmp := measure_mono (μ := (volume.restrict (ball (0:ℂ) 1)).map A) os
  rw [Measure.map_apply mA mo.measurableSet,Measure.restrict_apply (mA mo.measurableSet)] at cmp
  exact (positive.trans_le cmp).ne'

/-- A measurable future cutoff valid on the whole complex unit disc. -/
theorem complex_crossing_cutoff (b : ℝ) (c : ℂ) :
    ∃ cut : PhaseSpace → ℕ, Measurable cut ∧ ∀ V : PhaseSpace,
    let U (n : ℕ) := phaseLift (V n)
    (∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖≤1 → pidx (U n+(c^n*w).re)=pidx (U n)) →
    ∀ j ≥ cut V, ∀ w : ℂ, ‖w‖≤1 → complexCrossingCode b c w U 0 j=Sum.inl () := by
  let B (N : ℕ) := {V : PhaseSpace | ∀ j ≥ N,
    pidx (phaseLift (V (j:ℤ))-‖c‖^j)=pidx (phaseLift (V (j:ℤ))) ∧
    pidx (phaseLift (V (j:ℤ))+‖c‖^j)=pidx (phaseLift (V (j:ℤ)))}
  have mB (N : ℕ) : MeasurableSet (B N) := by
    simp only [B,Set.setOf_forall]
    apply MeasurableSet.iInter; intro j
    apply MeasurableSet.iInter; intro _
    have m : Measurable (fun V : PhaseSpace => phaseLift (V (j:ℤ))) := measurePreserving_phaseLift.measurable.comp (measurable_pi_apply (j:ℤ))
    have me : Measurable (fun V : PhaseSpace => pidx (phaseLift (V (j:ℤ)))) := measurable_pidx.comp m
    exact (measurableSet_eq_fun (measurable_pidx.comp (m.sub_const _)) me).inter
      (measurableSet_eq_fun (measurable_pidx.comp (m.add_const _)) me)
  obtain ⟨cut,mc,ok⟩ := first_measurable_witness B mB
  refine ⟨cut,mc,?_⟩
  intro V U finite
  obtain ⟨N,H⟩ := eventually_atTop.1 finite
  have good : V ∈ B (cut V) := by
    apply ok; refine ⟨N,?_⟩
    intro j hj
    by_cases cz : c^j = 0
    · have : ‖c‖^j = 0 := by rw [← norm_pow, cz, norm_zero]
      simp [this]
    let u : ℂ := ((‖c‖^j : ℝ) : ℂ) / c^j
    have cz' : ‖c‖^j ≠ 0 := by rw [← norm_pow]; exact norm_ne_zero_iff.2 cz
    have un : ‖u‖ = 1 := by
      simp only [u, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        abs_of_nonneg (pow_nonneg (norm_nonneg c) _)]
      exact div_self cz'
    have re1 : (c^j*u).re = ‖c‖^j := by
      simp only [u]; rw [mul_div_cancel₀ _ cz, Complex.ofReal_re]
    have re2 : (c^j*(-u)).re = -‖c‖^j := by rw [mul_neg, Complex.neg_re, re1]
    have pos := H j hj u un.le
    have neg := H j hj (-u) (by rw [norm_neg, un])
    rw [re1] at pos; rw [re2] at neg
    exact ⟨by simpa [sub_eq_add_neg] using neg, pos⟩
  intro j hj w hw
  obtain ⟨low,high⟩ := good j hj
  have width : |(c^j*w).re| ≤ ‖c‖^j := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul,norm_pow]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg c) _) hw)
  have lb : U j-‖c‖^j ≤ U j+(c^j*w).re := by linarith [(abs_le.1 width).1]
  have ub : U j+(c^j*w).re ≤ U j+‖c‖^j := by linarith [(abs_le.1 width).2]
  have eq : pidx (U j+(c^j*w).re)=pidx (U j) := le_antisymm ((pidx_mono ub).trans_eq high)
    (low.symm.trans_le (pidx_mono lb))
  unfold complexCrossingCode; simp only [mul_zero, add_zero]; rw [if_pos eq.symm]

/-- For a fast physical complex conjugate the complete height difference has a
derivative given by the measured slope at any valid future cutoff. -/
theorem complex_height_difference_derivative {b lam : ℝ} {c : ℂ} (hb : 1<b)
    (hs : b⁻¹<lam) (h1 : lam<1) (fast : b*(lam*‖c‖)<1)
    (w : ℂ) (hw : ‖w‖≤1)
    (physical : (fun j : ℤ => ((c^j*w).re:PhaseCircle)) ∈ orbitGroup b)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    let T : PhaseSpace := fun j => ((c^j*w).re:PhaseCircle)
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ N : ℕ,
      (∀ j ≥ N, complexCrossingCode b c w (fun n => phaseLift (V n)) 0 j=Sum.inl ()) →
      HasDerivAt (fun h => torusHeight b lam (V+T) h-torusHeight b lam V h)
        (complexCenterSlope b lam c V N w) 0 := by
  intro T
  have b0 := zero_lt_one.trans hb
  have lp := (inv_pos.mpr b0).trans hs
  let a := lam*‖c‖
  have ap : 0 ≤ a := mul_nonneg lp.le (norm_nonneg c)
  obtain ⟨q,hq,q1⟩ := exists_between fast
  have qp := (mul_nonneg b0.le ap).trans_lt hq
  let k := b/q
  have kp : 0<k := div_pos b0 qp
  have ak : a*k<1 := by
    change a*(b/q)<1
    rw [←mul_div_assoc,div_lt_one qp,mul_comm]; exact hq
  have future := stationary_scaled_avoids_knots b0.ne' qp.le q1 μ inv (fun n => (n:ℤ))
    (fun n => q^n) (fun n => (abs_of_pos (pow_pos qp n)).le)
  have past := stationary_past_avoids_knots hb μ inv
  have shift := (inv ⟨T,physical⟩).quasiMeasurePreserving
  filter_upwards [future,shift.ae future,past,shift.ae past] with V fu fw pu pw
  intro N cut
  let U (j : ℤ) := phaseLift (V j)
  let W (j : ℤ) := phaseLift ((V+T) j)
  have circle (j : ℕ) : (W j:PhaseCircle)=((U j+(c^j*w).re:ℝ):PhaseCircle) := by
    rw [AddCircle.coe_add,(phaseLift_spec _).2,(phaseLift_spec _).2]; rfl
  have slopes (j : ℕ) := slope_of_circle_eq (circle j)
  obtain ⟨du,du0,hu⟩ := fu
  obtain ⟨dw,dw0,hw'⟩ := fw
  have clear (j : ℕ) (h : ℝ) (small : k^j*|h| < min du dw) :
      pidx (W j+b^j*h)=pidx (W j) ∧ pidx (U j+b^j*h)=pidx (U j) := by
    have e : q^j*(k^j*h)=b^j*h := by dsimp [k]; rw [←mul_assoc,←mul_pow,mul_div_cancel₀ _ qp.ne']
    have near : |k^j*h| < min du dw := by rwa [abs_mul,abs_of_pos (pow_pos kp _)]
    simpa only [e] using And.intro (hw' _ (lt_min_iff.mp near).2 j) (hu _ (lt_min_iff.mp near).1 j)
  have amp (h : ℝ) (j : ℕ) :
      |term b lam (fun n => W n) j h-term b lam (fun n => U n) j h| ≤ a^j := by
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 (circle j))
    have hi' : (i:ℝ)=W j-(U j+(c^j*w).re) := by simpa [zsmul_eq_mul, -Complex.mul_re] using hi
    let x := b^j*h+U j
    have eq : b^j*h+W j=(x+(c^j*w).re)+(i:ℝ) := by simp only [x]; linarith
    have lip := tent_lipschitz.dist_le_mul (x+(c^j*w).re) x
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,add_sub_cancel_left] at lip
    simp only [term,eq,tent_add_int,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg lp.le j)]
    change lam^j*|tent (x+(c^j*w).re)-tent x| ≤ (lam*‖c‖)^j
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg lp.le j)
    exact lip.trans ((Complex.abs_re_le_norm _).trans (by
      rw [norm_mul,norm_pow]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg c) _) hw))
  have tail (j : ℕ) (hj : N ≤ j) : tentSlope (W j)=tentSlope (U j) := by
    have C := cut j hj
    simp only [complexCrossingCode,mul_zero,add_zero] at C
    split_ifs at C with same
    rw [slopes]; dsimp only [U]; exact tentSlope_eq_of_half_index same.symm
  let S := ∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (W j)-tentSlope (U j))
  have der : HasDerivAt (fun h => series b lam (fun n => W n) h-series b lam (fun n => U n) h) S 0 :=
    series_difference_derivative lp.le h1 kp (lt_min du0 dw0) ap ak _ _ N amp clear tail
  let B := pastSlopeValue (b*lam)⁻¹ W-pastSlopeValue (b*lam)⁻¹ U
  have slope : complexCenterSlope b lam c V N w=S+B := by
    rw [complexCenterSlope_eq_height_coefficient]
    dsimp only [S,B]
    simp only [slopes]; dsimp only [W,U]; ring
  obtain ⟨u,up,uu⟩ := pu
  obtain ⟨v,vp,vv⟩ := pw
  have localEq : ∀ᶠ h : ℝ in 𝓝 0,
      torusHeight b lam (V+T) h-torusHeight b lam V h =
      ((series b lam (fun n => W n) h-series b lam (fun n => U n) h)-
      (series b lam (fun n => W n) 0-series b lam (fun n => U n) 0))+B*h := by
    have small : ∀ᶠ h : ℝ in 𝓝 0, |h|<min u v :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using lt_min up vp)
    filter_upwards [small] with h hh
    have liftW : (fun j => (W j : PhaseCircle))=V+T := funext fun _ => (phaseLift_spec _).2
    have liftU : (fun j => (U j : PhaseCircle))=V := funext fun _ => (phaseLift_spec _).2
    rw [←liftW,torusHeight_of_real,←liftU,torusHeight_of_real,
      height_on_clear_past hb hs h1 W h (vv h (lt_min_iff.mp hh).2),
      height_on_clear_past hb hs h1 U h (uu h (lt_min_iff.mp hh).1)]
    dsimp only [B]; ring
  rw [slope]
  have line : HasDerivAt (fun h : ℝ => B*h) B 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul B
  exact ((der.sub_const _).add line).congr_of_eventuallyEq localEq

theorem measurable_complex_past_slope_param (c : ℂ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    Measurable (fun p : (ℕ → ℝ) × ℂ => complexPastSlope c q p.1 p.2) := by
  let g (i : ℕ) (p : (ℕ → ℝ) × ℂ) := q^(i+1)*tentSlope (p.1 (i+1)+(p.2/c^(i+1)).re)
  have mg (i : ℕ) : Measurable (g i) := measurable_const.mul
    (measurable_tent_slope.comp (((measurable_pi_apply (i+1)).comp measurable_fst).add
      (Complex.continuous_re.measurable.comp (measurable_snd.div_const _))))
  apply measurable_of_tendsto_metrizable (f := fun n p => ∑ i ∈ Finset.range n, g i p)
    (fun n => Finset.measurable_sum _ fun i _ => mg i)
  apply tendsto_pi_nhds.2; intro p
  have sm : Summable (fun i => g i p) := ((summable_geometric_of_lt_one q0 q1).mul_right q).of_norm_bounded _
    (fun i => by
      have := norm_mul_tentSlope_le q0 (i+1) (p.1 (i+1)+(p.2/c^(i+1)).re)
      simpa [g, pow_succ, mul_comm] using this)
  exact sm.hasSum.tendsto_sum_nat

set_option maxHeartbeats 1000000 in
theorem measurable_complexCenterSlope {b lam : ℝ} {c : ℂ} (q0 : 0 ≤ (b*lam)⁻¹) (q1 : (b*lam)⁻¹<1)
    {cut : PhaseSpace → ℕ} (mcut : Measurable cut) :
    Measurable (fun p : PhaseSpace × ℂ => complexCenterSlope b lam c p.1 (cut p.1) p.2) := by
  let U (p : PhaseSpace × ℂ) (k : ℕ) := phaseLift (p.1 (-(k:ℤ)))
  have lift (j : ℤ) : Measurable (fun p : PhaseSpace × ℂ => phaseLift (p.1 j)) :=
    measurePreserving_phaseLift.measurable.comp ((measurable_pi_apply j).comp measurable_fst)
  have mU : Measurable U := measurable_pi_lambda _ fun k => lift _
  let f (N : ℕ) (p : PhaseSpace × ℂ) := ∑ j ∈ Finset.range N, (b*lam)^j*
    (tentSlope (phaseLift (p.1 j)+(c^j*p.2).re)-tentSlope (phaseLift (p.1 j)))
  have ms (N : ℕ) : Measurable (f N) := Finset.measurable_sum _ fun j _ => measurable_const.mul
    ((measurable_tent_slope.comp ((lift _).add (Complex.continuous_re.measurable.comp
      (measurable_const.mul measurable_snd)))).sub (measurable_tent_slope.comp (lift _)))
  have act := measurable_indexed_sum f ms (fun p : PhaseSpace × ℂ => cut p.1) (mcut.comp measurable_fst)
  let q := (b*lam)⁻¹
  have mp := measurable_complex_past_slope_param c q0 q1
  have m1 : Measurable (fun p : PhaseSpace × ℂ => complexPastSlope c q (U p) p.2) :=
    mp.comp (mU.prodMk measurable_snd)
  have m0 : Measurable (fun p : PhaseSpace × ℂ => complexPastSlope c q (U p) 0) :=
    mp.comp (mU.prodMk measurable_const)
  change Measurable (fun p : PhaseSpace × ℂ => (complexPastSlope c q (U p) p.2 -
    complexPastSlope c q (U p) 0) + f (cut p.1) p)
  exact (m1.sub m0).add act

/-- A nonreal (or real) contracting conjugate direction, fast at the amplitude. -/
structure ComplexConjugateDirection (b lam : ℝ) (c : ℂ) : Prop where
  one_lt : 1 < b
  ne_zero : c ≠ 0
  norm_lt : ‖c‖ < 1
  fast : b*(lam*‖c‖) < 1
  phases : ∀ z : ℂ, (fun j : ℤ => (((z*c^j).re:ℝ):PhaseCircle)) ∈ orbitGroup b
  irrational : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)

set_option maxHeartbeats 800000 in
/-- Every ergodic stationary law has height dimension one along a fast complex conjugate. -/
theorem complexConj_ergodic_height_one {b lam : ℝ} {c : ℂ} (D : ComplexConjugateDirection b lam c)
    (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw b lam η ∧
      ∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel D.one_lt hs h1 V) 1 := by
  have hb := D.one_lt
  have b0 := zero_lt_one.trans hb
  have lp := (inv_pos.mpr b0).trans hs
  have bp := mul_pos b0 lp
  have q0 : 0 ≤ (b*lam)⁻¹ := (inv_pos.mpr bp).le
  have q1 : (b*lam)⁻¹ < 1 := (inv_lt_one₀ bp).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  obtain ⟨cut,mc,good⟩ := complex_crossing_cutoff b c
  let A (p : PhaseSpace × ℂ) := complexCenterSlope b lam c p.1 (cut p.1) p.2
  have mA : Measurable A := measurable_complexCenterSlope q0 q1 mc
  -- the parameter law: normalized area on the unit disc
  let τ : Measure ℂ := volume.restrict (ball (0:ℂ) 1)
  have τ0 : τ univ ≠ 0 := by
    simp only [τ, Measure.restrict_apply_univ]
    exact (measure_ball_pos volume (0:ℂ) zero_lt_one).ne'
  have τt : τ univ ≠ ⊤ := by
    simp only [τ, Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne
  let ρ : Measure ℂ := (τ univ)⁻¹ • τ
  haveI : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel τ0 τt⟩
  let T (w : ℂ) : PhaseSpace := fun j => ((c^j*w).re:PhaseCircle)
  have phys (w : ℂ) : T w ∈ orbitGroup b := by
    have := D.phases w
    simpa only [T, mul_comm w] using this
  apply height_one_of_supported_perturbations hb hs h1 η stat erg ρ T phys mA
  · -- derivative for almost every parameter in the disc
    have inside : ∀ᵐ w ∂ρ, ‖w‖ ≤ 1 := by
      have : ∀ᵐ w ∂τ, w ∈ ball (0:ℂ) 1 := ae_restrict_mem measurableSet_ball
      have : ∀ᵐ w ∂ρ, w ∈ ball (0:ℂ) 1 := Measure.ae_smul_measure this _
      filter_upwards [this] with w hw
      rw [mem_ball, dist_zero_right] at hw; exact hw.le
    filter_upwards [inside] with w hw
    filter_upwards [complex_height_difference_derivative hb hs h1 D.fast w hw (phys w) η stat.2,
      complex_future_crossings_finite b0.ne' D.norm_lt _ stat.2] with V der ok
    exact der (cut V) (fun j hj => good V ok j hj w hw)
  · -- the direction law on the essential support
    filter_upwards [stationary_scaled_avoids_knots b0.ne' (norm_nonneg c) D.norm_lt η stat.2
      (fun n => (n:ℤ)) (fun n => ‖c‖^n) (fun n => by rw [abs_of_nonneg (pow_nonneg (norm_nonneg c) _)])] with V h
    obtain ⟨d,hd,clear⟩ := h
    let U (j : ℕ) := phaseLift (V (-(j:ℤ)))
    let P := complexPastSlope c (b*lam)⁻¹ U
    have mAV : Measurable (fun w => A (V,w)) := mA.comp (measurable_const.prodMk measurable_id)
    obtain ⟨ω,prob,fm,supp⟩ := complex_direction_law_fourier D.ne_zero D.norm_lt D.irrational
      (inv_pos.mpr bp) q1 U (lt_min hd zero_lt_one) (min_le_right d 1) (-(P 0)) mAV (by
        intro w hw
        have small : ‖w‖ < d := by
          rw [mem_ball, dist_zero_right] at hw; exact hw.trans_le (min_le_left _ _)
        have each (j : ℕ) : tentSlope (phaseLift (V j)+(c^j*w).re)=tentSlope (phaseLift (V j)) := by
          by_cases zero : ‖c‖^j = 0
          · have cz : c^j = 0 := by rw [← norm_eq_zero, norm_pow]; exact zero
            simp [cz]
          have pos := lt_of_le_of_ne (pow_nonneg (norm_nonneg c) j) (Ne.symm zero)
          have bound : |(c^j*w).re/‖c‖^j| < d := by
            rw [abs_div, abs_of_pos pos, div_lt_iff₀ pos]
            calc |(c^j*w).re| ≤ ‖c^j*w‖ := Complex.abs_re_le_norm _
              _ = ‖c‖^j*‖w‖ := by rw [norm_mul, norm_pow]
              _ < d * ‖c‖^j := by rw [mul_comm]; exact mul_lt_mul_of_pos_right small pos
          have H := clear _ bound j
          rw [mul_div_cancel₀ _ zero] at H
          exact tentSlope_eq_of_half_index H
        simp only [A, complexCenterSlope]
        rw [Finset.sum_eq_zero (fun j _ => by rw [each j, sub_self, mul_zero])]
        simp only [U, P]; ring)
    refine ⟨ω,prob,fm,?_⟩
    filter_upwards [supp] with t ht s hs
    have H := ht s hs
    intro zero
    apply H
    have e : ρ.map (fun w => A (V,w)) = (τ univ)⁻¹ • τ.map (fun w => A (V,w)) := Measure.map_smul _ _ _
    rw [e, Measure.smul_apply, smul_eq_mul] at zero
    exact (mul_eq_zero.1 zero).resolve_left (ENNReal.inv_ne_zero.2 τt)

end Takagi.Prof