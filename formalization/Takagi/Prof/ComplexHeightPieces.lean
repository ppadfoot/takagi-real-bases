import Takagi.Prof.PLBasic
import Takagi.ComplexHeightPieces
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ComplexPlacement
import Takagi.Prof.ComplexRescaling
import Takagi.Prof.ComplexChildren
import Takagi.Prof.ComplexCantorCoding
import Takagi.Prof.ComplexCantorGeometry
import Takagi.Prof.ComplexDirectionMeasure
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
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.Prof.TransferDensity
import Takagi.Prof.SharpTransfer
import Takagi.Prof.ComplexPhysicalDirections
import Takagi.Prof.ConjugateLocalHeight
import Takagi.Prof.ConjugateDirectionLaw

/-! Piece identities for both coordinates of a complex conjugate. On each
crossing-code fiber, subtracting Re(wD) leaves an affine height correction.
The mark D translates by one constant on the same fiber. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

def complexCoordinate (a : ℂ) (b : ℝ) (U : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' j : ℕ, a^j*(tentSlope (U j+b^j*x):ℂ)

theorem complex_coordinate_summable {a : ℂ} (ha : ‖a‖<1) (U : ℕ → ℝ) :
    Summable (fun j : ℕ => a^j*(tentSlope (U j):ℂ)) := by
  apply (summable_geometric_of_lt_one (norm_nonneg a) ha).of_norm_bounded
  intro j
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg a) _) (abs_tentSlope_le _)

/-- At fixed base phase and perturbation, encode each crossing by its time
and two lifted half-period indices. The zero code means no crossing. -/
def complexCrossingCode (b : ℝ) (c w : ℂ) (U : ℕ → ℝ) (x : ℝ) (j : ℕ) : Unit ⊕ (ℤ × ℤ) :=
  let z := U j + b^j*x
  let i := pidx (z)
  let k := pidx (z+(c^j*w).re)
  if i=k then Sum.inl () else Sum.inr (i,k)

/-- The digit code is measurable in the base phase, input and perturbation. -/
theorem measurable_complexCrossingCode (b : ℝ) (c : ℂ) :
    Measurable (fun p : (ℕ → ℝ) × ℝ × ℂ => complexCrossingCode b c p.2.2 p.1 p.2.1) := by
  apply measurable_pi_lambda; intro j
  let z (p : (ℕ → ℝ) × ℝ × ℂ) := p.1 j+b^j*p.2.1
  have mz : Measurable z := ((measurable_pi_apply j).comp measurable_fst).add
    (measurable_const.mul measurable_snd.fst)
  let i (p : (ℕ → ℝ) × ℝ × ℂ) := pidx (z p)
  let k (p : (ℕ → ℝ) × ℝ × ℂ) := pidx (z p+(c^j*p.2.2).re)
  have mi : Measurable i := measurable_pidx.comp mz
  have mk : Measurable k := measurable_pidx.comp
    (mz.add (Complex.continuous_re.measurable.comp (measurable_const.mul measurable_snd.snd)))
  exact Measurable.ite (measurableSet_eq_fun mi mk) measurable_const
    ((measurable_of_countable (f := @Sum.inr Unit (ℤ × ℤ))).comp (mi.prodMk mk))

/-- Both identities on one positive-time piece. The input need only have
the same crossing code as the center. The summation cutoff bounds the
crossings of the center; no bound for the other point is assumed. -/
theorem complex_future_piece_identities {b lam : ℝ} {c w : ℂ} (hl : 0 ≤ lam) (h1 : lam < 1)
    (hc : ‖(lam:ℂ)*c‖ < 1) (U : ℕ → ℝ) (x y : ℝ) (N : ℕ)
    (tail : ∀ j ≥ N, complexCrossingCode b c w U x j = Sum.inl ())
    (same : complexCrossingCode b c w U x = complexCrossingCode b c w U y) :
    let W := fun j : ℕ => U j+(c^j*w).re
    let D := complexCoordinate (lam*c) b
    let A := ∑ j ∈ Finset.range N, (b*lam)^j *
      (tentSlope (W j+b^j*x)-tentSlope (U j+b^j*x))
    (series b lam W y-series b lam U y) - (series b lam W x-series b lam U x) =
      A*(y-x)+(w*(D U y-D U x)).re ∧ D W y-D U y = D W x-D U x := by
  classical
  intro W D A
  let z (t : ℝ) (j : ℕ) := U j+b^j*t
  let v (t : ℝ) (j : ℕ) := z t j + (c^j*w).re
  let ds (t : ℝ) (j : ℕ) := tentSlope (v t j)-tentSlope (z t j)
  let inc (t : ℝ) (j : ℕ) := tent (v t j)-tent (z t j)
  have termwise (j : ℕ) :
      ds y j = ds x j ∧
      inc y j-inc x j = (b^j*(y-x)) * ds x j +
        ((c^j*w).re)*(tentSlope (z y j)-tentSlope (z x j)) := by
    have eq := congrFun same j
    change (if pidx (z x j)=pidx (v x j) then Sum.inl () else Sum.inr (pidx (z x j),pidx (v x j))) =
      (if pidx (z y j)=pidx (v y j) then Sum.inl () else Sum.inr (pidx (z y j),pidx (v y j))) at eq
    split_ifs at eq with X Y Y
    · have step (t : ℝ) (e : pidx (z t j)=pidx (v t j)) : inc t j=tentSlope (z t j)*((c^j*w).re) := by
        simpa [inc,v] using tent_increment_on_piece (z t j) (v t j) e.symm
      simp only [ds,tentSlope_eq_of_half_index X.symm,tentSlope_eq_of_half_index Y.symm,sub_self,
        step x X,step y Y]
      exact ⟨trivial,by ring⟩
    · obtain ⟨Z,V⟩ : pidx (z x j)=pidx (z y j) ∧ pidx (v x j)=pidx (v y j) := by simpa using eq
      have dz := tent_increment_on_piece (z x j) (z y j) Z.symm
      have dv := tent_increment_on_piece (v x j) (v y j) V.symm
      have slopeZ := tentSlope_eq_of_half_index Z.symm
      have slopeV := tentSlope_eq_of_half_index V.symm
      constructor
      · simp only [ds,slopeZ,slopeV]
      · simp only [inc,ds,slopeZ,sub_self,mul_zero,add_zero]
        have Δz : z y j-z x j=b^j*(y-x) := by dsimp [z]; ring
        have Δv : v y j-v x j=b^j*(y-x) := by dsimp [v]; rw [add_sub_add_right_eq_sub,Δz]
        rw [Δz] at dz; rw [Δv] at dv
        linear_combination dv-dz
  have van (j : ℕ) (hj : N ≤ j) : ds x j=0 := by
    have H := tail j hj
    change (if pidx (z x j)=pidx (v x j) then Sum.inl () else Sum.inr (pidx (z x j),pidx (v x j)))=Sum.inl () at H
    split_ifs at H with eq
    · simp [ds,tentSlope_eq_of_half_index eq.symm]
  have Wv (t : ℝ) (j : ℕ) : W j+b^j*t=v t j := by dsimp [W,v,z]; ring
  have sw (t : ℝ) : Summable (fun j : ℕ => lam^j*inc t j) := by
    have H := (summable_term hl h1 b W t).sub (summable_term hl h1 b U t)
    convert H using 1
    funext j
    simp only [term,inc,z,←Wv]; ring_nf
  have sums (t : ℝ) : series b lam W t-series b lam U t=∑' j, lam^j*inc t j := by
    rw [series,series,←(summable_term hl h1 b W t).tsum_sub (summable_term hl h1 b U t)]
    apply tsum_congr; intro j; simp only [term,inc,z,←Wv]; ring_nf
  have cs (t : ℝ) := complex_coordinate_summable hc (fun j => z t j)
  have csW (t : ℝ) := complex_coordinate_summable hc (fun j => v t j)
  have finite : Summable (fun j : ℕ => (b*lam)^j*ds x j) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun j hj => by
      rw [van j (by simpa using hj),mul_zero]
  have aval : A=∑' j, (b*lam)^j*ds x j := by
    dsimp only [A]; simp only [Wv]
    change (∑ j ∈ Finset.range N, (b*lam)^j*ds x j) = _
    exact (tsum_eq_sum (s := Finset.range N) (fun j hj => by
      rw [van j (by simpa using hj),mul_zero])).symm
  let zterm (t : ℝ) (j : ℕ) := ((lam:ℂ)*c)^j*(tentSlope (z t j):ℂ)
  have summable (t) : Summable (zterm t) := cs t
  have realTerm (j : ℕ) : (w*(zterm y j-zterm x j)).re =
      lam^j*(c^j*w).re*(tentSlope (z y j)-tentSlope (z x j)) := by
    have eq : w*(zterm y j-zterm x j)=
        (((lam^j*(tentSlope (z y j)-tentSlope (z x j)):ℝ):ℂ))*(c^j*w) := by
      dsimp [zterm]; push_cast; rw [mul_pow]; ring
    rw [eq,Complex.re_ofReal_mul]; ring
  constructor
  · rw [sums,sums,←(sw y).tsum_sub (sw x),aval]
    change _ = _*(y-x)+(w*((∑' j, zterm y j)-(∑' j, zterm x j))).re
    have m := ((summable y).sub (summable x)).mul_left w
    have ms : Summable (fun j => (w*(zterm y j-zterm x j)).re) :=
      (Complex.reCLM.hasSum m.hasSum).summable
    rw [←(summable y).tsum_sub (summable x),←tsum_mul_left,Complex.re_tsum m,←tsum_mul_right,
      ←(finite.mul_right (y-x)).tsum_add ms]
    apply tsum_congr; intro j
    rw [←mul_sub,(termwise j).2,realTerm,mul_pow]; ring
  · have eqD (t : ℝ) : D W t-D U t=∑' j, ((lam:ℂ)*c)^j*(ds t j:ℂ) := by
      change (∑' j, ((lam:ℂ)*c)^j*(tentSlope (W j+b^j*t):ℂ))-
        (∑' j, ((lam:ℂ)*c)^j*(tentSlope (z t j):ℂ))=_
      simp_rw [Wv,ds,Complex.ofReal_sub,mul_sub]; exact ((csW t).tsum_sub (cs t)).symm
    rw [eqD,eqD]; exact tsum_congr fun j => by rw [(termwise j).1]

/-- At almost every center the future cutoff is uniform in the whole complex unit disc. -/
theorem conjugate_future_crossings_finite {b c : ℝ} (hb : b ≠ 0) (hc : |c| < 1)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, |w|≤1 →
      pidx (phaseLift (V (n:ℤ))+c^n*w) = pidx (phaseLift (V (n:ℤ))) := by
  obtain ⟨q,hcq,hq⟩ := exists_between hc
  have qp := (abs_nonneg c).trans_lt hcq
  have clear := stationary_scaled_avoids_knots hb qp.le hq μ inv (fun n => (n:ℤ))
    (fun n => q^n) (fun n => (abs_of_pos (pow_pos qp n)).le)
  filter_upwards [clear] with V h
  obtain ⟨d,hd,H⟩ := h
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (abs_nonneg c) qp.le)
    ((div_lt_one qp).2 hcq)).eventually_lt_const hd
  filter_upwards [small] with n hn
  intro w hw
  have step : |(c/q)^n*w| < d := by
    rw [abs_mul,abs_pow,abs_div,abs_of_pos qp]
    exact (mul_le_of_le_one_right (pow_nonneg (div_nonneg (abs_nonneg c) qp.le) n) hw).trans_lt hn
  have e : q^n*((c/q)^n*w) = c^n*w := by rw [←mul_assoc,←mul_pow,mul_div_cancel₀ _ qp.ne']
  simpa only [e] using H _ step n

theorem complex_future_crossings_finite {b : ℝ} {c : ℂ} (hb : b≠0) (hc : ‖c‖<1)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖≤1 →
      pidx (phaseLift (V (n:ℤ))+(c^n*w).re) = pidx (phaseLift (V (n:ℤ))) := by
  have finite := conjugate_future_crossings_finite (c := ‖c‖) hb (by simpa using hc) μ inv
  filter_upwards [finite] with V hv
  filter_upwards [hv] with n hn
  intro w hw
  by_cases zero : ‖c‖^n=0
  · have cp : c^n=0 := norm_eq_zero.mp (by simpa using zero)
    simp [cp]
  have pos := lt_of_le_of_ne (pow_nonneg (norm_nonneg c) n) (Ne.symm zero)
  have bound : |(c^n*w).re|≤‖c‖^n := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul,norm_pow]; exact mul_le_of_le_one_right pos.le hw)
  have H := hn ((c^n*w).re/‖c‖^n) (by rwa [abs_div,abs_of_pos pos,div_le_one pos])
  rwa [mul_div_cancel₀ _ zero] at H

/-- The coefficient obtained on the local height pieces is the same function
used for the joint direction law at the stationary center. -/
theorem complexCenterSlope_eq_height_coefficient (b lam : ℝ) (c : ℂ) (V : PhaseSpace) (N : ℕ) (w : ℂ) :
    let T : PhaseSpace := fun j => ((c^j*w).re:PhaseCircle)
    complexCenterSlope b lam c V N w =
      pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift ((V+T) j)) -
      pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift (V j)) +
      ∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (phaseLift (V j)+(c^j*w).re)-tentSlope (phaseLift (V j))) := by
  intro T
  have P (v : ℂ) : complexPastSlope c (b*lam)⁻¹ (fun k => phaseLift (V (-(k:ℤ)))) v =
      pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift ((V+(fun i : ℤ => ((c^i*v).re:PhaseCircle))) j)) := by
    apply tsum_congr; intro n
    congr 1
    apply slope_of_circle_eq
    simp only [AddCircle.coe_add,(phaseLift_spec _).2,Pi.add_apply,Int.natCast_succ,
      zpow_negSucc,div_eq_inv_mul]
    rfl
  change _ - _ + _ = _
  rw [P w,P 0]
  simp [T]

end Takagi.Prof