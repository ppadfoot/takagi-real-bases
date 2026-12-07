import Takagi.ComplexPhysicalDirections
import Takagi.ConjugateLocalHeight
import Takagi.ConjugateDirectionLaw

/-! Piece identities for both coordinates of a complex conjugate. On each
crossing-code fiber, subtracting Re(wD) leaves an affine height correction.
The mark D translates by one constant on the same fiber. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

def complexCoordinate (a : ℂ) (b : ℝ) (U : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' j : ℕ, a^j*(tentSlope (U j+b^j*x):ℂ)

theorem complex_coordinate_summable {a : ℂ} (ha : ‖a‖<1) (U : ℕ → ℝ) :
    Summable (fun j : ℕ => a^j*(tentSlope (U j):ℂ)) := by
  apply (summable_geometric_of_lt_one (norm_nonneg a) ha).of_norm_bounded
  intro j
  simp [tentSlope,norm_mul,norm_pow,norm_zpow]

theorem complexCoordinate_measurable {a : ℂ} (ha : ‖a‖<1) (b : ℝ) (U : ℕ → ℝ) :
    Measurable (complexCoordinate a b U) := by
  let f (i : ℕ) (x : ℝ) := a^i*(tentSlope (U i+b^i*x):ℂ)
  have mt : Measurable tentSlope := (measurable_of_countable (f := fun k : ℤ => (-1:ℝ)^k)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have each (i : ℕ) : Measurable (f i) :=
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (mt.comp (measurable_const.add (measurable_const.mul measurable_id))))
  apply measurable_of_tendsto_metrizable (f := fun n x => ∑ i ∈ Finset.range n, f i x)
    (fun n => Finset.measurable_sum _ fun i _ => each i)
  apply tendsto_pi_nhds.mpr; intro x
  exact (complex_coordinate_summable ha (fun i => U i+b^i*x)).hasSum.tendsto_sum_nat

theorem complexCoordinate_branch {a : ℂ} {b : ℝ} (ha : ‖a‖<1) (U : ℕ → ℝ) (x : ℝ) :
    complexCoordinate a b U x=tentSlope (U 0+x)+
      a*complexCoordinate a b (fun j => U (j+1)) (b*x) := by
  unfold complexCoordinate
  rw [←(complex_coordinate_summable ha (fun j => U j+b^j*x)).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,pow_zero,one_mul,←tsum_mul_left]
  congr 1; apply tsum_congr; intro n
  rw [pow_succ b,pow_succ a]; ring_nf

private theorem slope_eq_of_half_index {x y : ℝ} (h : ⌊2*x⌋=⌊2*y⌋) :
    tentSlope x = tentSlope y := by simp only [tentSlope,h]

/-- At fixed base phase and perturbation, encode each crossing by its time
and two lifted half-period indices. The zero code means no crossing. -/
def complexCrossingCode (b : ℝ) (c w : ℂ) (U : ℕ → ℝ) (x : ℝ) (j : ℕ) : Unit ⊕ (ℤ × ℤ) :=
  let z := U j + b^j*x
  let i := ⌊2*z⌋
  let k := ⌊2*(z+(c^j*w).re)⌋
  if i=k then Sum.inl () else Sum.inr (i,k)

/-- The digit code is measurable in the base phase, input and perturbation. -/
theorem measurable_complexCrossingCode (b : ℝ) (c : ℂ) :
    Measurable (fun p : (ℕ → ℝ) × ℝ × ℂ => complexCrossingCode b c p.2.2 p.1 p.2.1) := by
  apply measurable_pi_lambda; intro j
  let z (p : (ℕ → ℝ) × ℝ × ℂ) := p.1 j+b^j*p.2.1
  have mz : Measurable z := ((measurable_pi_apply j).comp measurable_fst).add
    (measurable_const.mul measurable_snd.fst)
  let i (p : (ℕ → ℝ) × ℝ × ℂ) := ⌊2*z p⌋
  let k (p : (ℕ → ℝ) × ℝ × ℂ) := ⌊2*(z p+(c^j*p.2.2).re)⌋
  have mi : Measurable i := Int.measurable_floor.comp (measurable_const.mul mz)
  have mk : Measurable k := Int.measurable_floor.comp (measurable_const.mul
    (mz.add (Complex.continuous_re.measurable.comp (measurable_const.mul measurable_snd.snd))))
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
    change (if ⌊2*z x j⌋=⌊2*v x j⌋ then Sum.inl () else Sum.inr (⌊2*z x j⌋,⌊2*v x j⌋)) =
      (if ⌊2*z y j⌋=⌊2*v y j⌋ then Sum.inl () else Sum.inr (⌊2*z y j⌋,⌊2*v y j⌋)) at eq
    split_ifs at eq with X Y Y
    · have step (t : ℝ) (e : ⌊2*z t j⌋=⌊2*v t j⌋) : inc t j=tentSlope (z t j)*((c^j*w).re) := by
        simpa [inc,v] using tent_increment_on_piece (z t j) (v t j) e.symm
      simp only [ds,slope_eq_of_half_index X.symm,slope_eq_of_half_index Y.symm,sub_self,
        step x X,step y Y]
      exact ⟨trivial,by ring⟩
    · obtain ⟨Z,V⟩ : ⌊2*z x j⌋=⌊2*z y j⌋ ∧ ⌊2*v x j⌋=⌊2*v y j⌋ := by simpa using eq
      have dz := tent_increment_on_piece (z x j) (z y j) Z.symm
      have dv := tent_increment_on_piece (v x j) (v y j) V.symm
      have slopeZ := slope_eq_of_half_index Z.symm
      have slopeV := slope_eq_of_half_index V.symm
      constructor
      · simp only [ds,slopeZ,slopeV]
      · simp only [inc,ds,slopeZ,sub_self,mul_zero,add_zero]
        have Δz : z y j-z x j=b^j*(y-x) := by dsimp [z]; ring
        have Δv : v y j-v x j=b^j*(y-x) := by dsimp [v]; rw [add_sub_add_right_eq_sub,Δz]
        rw [Δz] at dz; rw [Δv] at dv
        linear_combination dv-dz
  have van (j : ℕ) (hj : N ≤ j) : ds x j=0 := by
    have H := tail j hj
    change (if ⌊2*z x j⌋=⌊2*v x j⌋ then Sum.inl () else Sum.inr (⌊2*z x j⌋,⌊2*v x j⌋))=Sum.inl () at H
    split_ifs at H with eq
    · simp [ds,slope_eq_of_half_index eq.symm]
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
theorem complex_future_crossings_finite {b : ℝ} {c : ℂ} (hb : b≠0) (hc : ‖c‖<1)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖≤1 →
      ⌊2*(phaseLift (V (n:ℤ))+(c^n*w).re)⌋=⌊2*phaseLift (V (n:ℤ))⌋ := by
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

theorem complex_height_on_center_piece {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam)
    (h1 : lam<1) (hc : ‖c‖<1) (w : ℂ) (hw : ‖w‖≤1)
    (physical : (fun j : ℤ => ((c^j*w).re:PhaseCircle)) ∈ orbitGroup b)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    let T : PhaseSpace := fun j => ((c^j*w).re:PhaseCircle)
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ N : ℕ, ∃ d : ℝ, 0<d ∧
      let U (j : ℕ) := phaseLift (V j)
      let W (j : ℕ) := U j+(c^j*w).re
      let D := complexCoordinate (lam*c) b
      let A := complexCenterSlope b lam c V N w
      (∀ j ≥ N, complexCrossingCode b c w U 0 j = Sum.inl ()) ∧
      ∀ h : ℝ, |h|<d → complexCrossingCode b c w U h=complexCrossingCode b c w U 0 →
        torusHeight b lam (V+T) h-torusHeight b lam V h=A*h+(w*(D U h-D U 0)).re ∧
        D W h-D U h=D W 0-D U 0 := by
  intro T
  have b0 := zero_lt_one.trans hb
  have lp := (inv_pos.mpr b0).trans hs
  have ac : ‖(lam:ℂ)*c‖<1 := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg lp.le]; nlinarith [mul_nonneg lp.le (sub_nonneg.mpr hc.le)]
  have past := stationary_past_avoids_knots hb μ inv
  have tr := inv ⟨T,physical⟩
  filter_upwards [past,tr.quasiMeasurePreserving.ae past,
    complex_future_crossings_finite b0.ne' hc μ inv] with V hp hp' finite
  obtain ⟨d,hd,H⟩ := hp
  obtain ⟨d',hd',H'⟩ := hp'
  obtain ⟨N,hN⟩ := eventually_atTop.1 finite
  refine ⟨N,min d d',lt_min hd hd',?_⟩
  intro U W D A
  have tail (j : ℕ) (hj : N ≤ j) : complexCrossingCode b c w U 0 j = Sum.inl () := by
    change (if ⌊2*(U j+b^j*0)⌋=⌊2*(U j+b^j*0+(c^j*w).re)⌋ then _ else _) = _
    simp only [mul_zero,add_zero,U,(hN j hj w hw).symm,if_true]
  refine ⟨tail,?_⟩
  intro h hh code
  let R (j : ℤ) := phaseLift (V j)
  let S : ℤ → ℝ
    | .ofNat n => W n
    | .negSucc n => phaseLift ((V+T) (Int.negSucc n))
  have liftR : (fun j => (R j : PhaseCircle))=V := funext fun _ => (phaseLift_spec _).2
  have liftS : (fun j => (S j : PhaseCircle))=V+T := by
    funext j
    cases j with
    | ofNat n => change ((U n+(c^n*w).re:ℝ):PhaseCircle)=V _+_
                 rw [AddCircle.coe_add,(phaseLift_spec _).2]; rfl
    | negSucc n => exact (phaseLift_spec _).2
  have qr := height_on_clear_past hb hs h1 R h (H h (lt_of_lt_of_le hh (min_le_left _ _)))
  have qs := height_on_clear_past hb hs h1 S h (H' h (lt_of_lt_of_le hh (min_le_right _ _)))
  have id := complex_future_piece_identities lp.le h1 ac U 0 h N tail code.symm
  dsimp only at id
  simp only [mul_zero,add_zero,sub_zero] at id
  refine ⟨?_,id.2⟩
  rw [←liftS,torusHeight_of_real,←liftR,torusHeight_of_real,qr,qs]
  change (series b lam W h-series b lam W 0+pastSlopeValue (b*lam)⁻¹ S*h) -
    (series b lam U h-series b lam U 0+pastSlopeValue (b*lam)⁻¹ R*h) = _
  dsimp only [A]; rw [complexCenterSlope_eq_height_coefficient]
  change _ = (pastSlopeValue (b*lam)⁻¹ S-pastSlopeValue (b*lam)⁻¹ R+
    ∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (W j)-tentSlope (U j)))*h+
      (w*(D U h-D U 0)).re
  linear_combination id.1

set_option maxHeartbeats 850000 in
/-- On the measured crossing-code piece, projection of the augmented source
(x,D−D(0),F) is exactly the external height image for every input measure
restricted to that piece. The coefficient is the one in the physical direction law. -/
theorem complex_external_height_piece_projection {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam)
    (h1 : lam<1) (hc : ‖c‖<1) (w : ℂ) (hw : ‖w‖≤1)
    (physical : (fun j : ℤ => ((c^j*w).re:PhaseCircle)) ∈ orbitGroup b)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    let T : PhaseSpace := fun j => ((c^j*w).re:PhaseCircle)
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ N : ℕ, ∃ d>0,
      let U (j : ℕ) := phaseLift (V j)
      let D := complexCoordinate ((lam:ℂ)*c) b U
      let code := complexCrossingCode b c w U
      let E := {h : ℝ | |h|<d ∧ code h=code 0}
      let source (h : ℝ) := (h,D h-D 0,torusHeight b lam V h)
      let π (z : ℝ × ℂ × ℝ) := z.2.2+complexCenterSlope b lam c V N w*z.1+(w*z.2.1).re
      MeasurableSet E ∧ ∀ ν : Measure ℝ,
        ((ν.restrict E).map source).map π = (ν.restrict E).map (torusHeight b lam (V+T)) := by
  intro T
  filter_upwards [complex_height_on_center_piece hb hs h1 hc w hw physical μ inv] with V piece
  obtain ⟨N,d,dp,_,height⟩ := piece
  refine ⟨N,d,dp,?_⟩
  intro U D code E source π
  have mc : Measurable code :=
    (measurable_complexCrossingCode b c).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have me : MeasurableSet E := by
    change MeasurableSet ({h : ℝ | |h|<d} ∩ {h : ℝ | code h=code 0})
    apply (measurableSet_lt continuous_abs.measurable measurable_const).inter
    simp only [funext_iff,setOf_forall]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp mc)
      (show MeasurableSet ({code 0 i} : Set (Unit ⊕ ℤ × ℤ)) from measurableSet_sum_iff.2 ⟨(Set.to_countable _).measurableSet,(Set.to_countable _).measurableSet⟩)
  refine ⟨me,?_⟩
  intro ν
  have lp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  have ac : ‖(lam:ℂ)*c‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg lp.le]
    nlinarith [mul_nonneg lp.le (sub_nonneg.mpr hc.le)]
  have mD : Measurable D := complexCoordinate_measurable (a := (lam:ℂ)*c) ac b U
  have mk : Measurable (fun h : ℝ => (V,h)) := measurable_const.prodMk measurable_id
  have mF := (measurable_torusHeight hb hs h1).comp mk
  change Measurable (torusHeight b lam V) at mF
  have ms : Measurable source := measurable_id.prodMk ((mD.sub_const _).prodMk mF)
  have proj : Measurable π := (measurable_snd.snd.add (measurable_const.mul measurable_fst)).add
    (Complex.continuous_re.measurable.comp (measurable_const.mul measurable_snd.fst))
  rw [Measure.map_map proj ms]
  apply Measure.map_congr
  filter_upwards [self_mem_ae_restrict me] with h hh
  have eq := (height h hh.1 hh.2).1
  change torusHeight b lam V h+complexCenterSlope b lam c V N w*h+(w*(D h-D 0)).re = torusHeight b lam (V+T) h
  change torusHeight b lam (V+T) h-torusHeight b lam V h =
    complexCenterSlope b lam c V N w*h+(w*(D h-D 0)).re at eq
  linarith only [eq]

end Takagi
