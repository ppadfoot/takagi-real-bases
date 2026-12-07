import Takagi.ConjugateHeight
import Mathlib.MeasureTheory.Function.Floor

/-! Exact identities on the positive-time pieces of a real conjugate
perturbation.  A piece records only the two half-period indices at
crossings. At all other levels the two inputs may be in different cells. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory

theorem tentSlope_eq_of_half_index {x y : ℝ} (h : ⌊2*x⌋=⌊2*y⌋) :
    tentSlope x = tentSlope y := by simp only [tentSlope,h]

/-- At fixed base phase and perturbation, encode each crossing by its time
and two lifted half-period indices. The zero code means no crossing. -/
def conjugateCrossingCode (b c w : ℝ) (U : ℕ → ℝ) (x : ℝ) (j : ℕ) : Unit ⊕ (ℤ × ℤ) :=
  let z := U j + b^j*x
  let i := ⌊2*z⌋
  let k := ⌊2*(z+c^j*w)⌋
  if i=k then Sum.inl () else Sum.inr (i,k)

/-- The digit code is measurable in the base phase, input and perturbation. -/
theorem measurable_conjugateCrossingCode (b c : ℝ) :
    Measurable (fun p : (ℕ → ℝ) × ℝ × ℝ => conjugateCrossingCode b c p.2.2 p.1 p.2.1) := by
  apply measurable_pi_lambda; intro j
  let z (p : (ℕ → ℝ) × ℝ × ℝ) := p.1 j+b^j*p.2.1
  have mz : Measurable z := ((measurable_pi_apply j).comp measurable_fst).add
    (measurable_const.mul measurable_snd.fst)
  let i (p : (ℕ → ℝ) × ℝ × ℝ) := ⌊2*z p⌋
  let k (p : (ℕ → ℝ) × ℝ × ℝ) := ⌊2*(z p+c^j*p.2.2)⌋
  have mi : Measurable i := Int.measurable_floor.comp (measurable_const.mul mz)
  have mk : Measurable k := Int.measurable_floor.comp (measurable_const.mul
    (mz.add (measurable_const.mul measurable_snd.snd)))
  exact Measurable.ite (measurableSet_eq_fun mi mk) measurable_const
    ((measurable_of_countable (f := @Sum.inr Unit (ℤ × ℤ))).comp (mi.prodMk mk))

/-- The nontrivial fibers used in (P) have countably many possible codes
once the crossings stop.  The stopping time may vary with the center. -/
theorem countable_eventually_empty_crossing_codes :
    {f : ℕ → Unit ⊕ (ℤ × ℤ) | ∀ᶠ n in atTop, f n = Sum.inl ()}.Countable := by
  let extend (p : (N : ℕ) × (Fin N → Unit ⊕ (ℤ × ℤ))) (j : ℕ) :=
    if h : j < p.1 then p.2 ⟨j,h⟩ else Sum.inl ()
  apply (Set.countable_range extend).mono
  intro f hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  refine ⟨⟨N,fun j => f j⟩,funext fun j => ?_⟩
  by_cases lt : j<N
  · simp [extend,lt]
  · simpa [extend,lt] using (hN j (le_of_not_gt lt)).symm

/-- Both identities on one positive-time piece. The input need only have
the same crossing code as the center. The summation cutoff bounds the
crossings of the center; no bound for the other point is assumed. -/
theorem conjugate_future_piece_identities {b lam c w : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1)
    (hc : |lam*c| < 1) (U : ℕ → ℝ) (x y : ℝ) (N : ℕ)
    (tail : ∀ j ≥ N, conjugateCrossingCode b c w U x j = Sum.inl ())
    (same : conjugateCrossingCode b c w U x = conjugateCrossingCode b c w U y) :
    let W := fun j : ℕ => U j+c^j*w
    let D := conjugateCoordinate (lam*c) b
    let A := ∑ j ∈ Finset.range N, (b*lam)^j *
      (tentSlope (W j+b^j*x)-tentSlope (U j+b^j*x))
    (series b lam W y-series b lam U y) - (series b lam W x-series b lam U x) =
      A*(y-x)+w*(D U y-D U x) ∧ D W y-D U y = D W x-D U x := by
  classical
  intro W D A
  let z (t : ℝ) (j : ℕ) := U j+b^j*t
  let v (t : ℝ) (j : ℕ) := z t j + c^j*w
  let ds (t : ℝ) (j : ℕ) := tentSlope (v t j)-tentSlope (z t j)
  let inc (t : ℝ) (j : ℕ) := tent (v t j)-tent (z t j)
  have termwise (j : ℕ) :
      ds y j = ds x j ∧
      inc y j-inc x j = (b^j*(y-x)) * ds x j +
        (c^j*w)*(tentSlope (z y j)-tentSlope (z x j)) := by
    have eq := congrFun same j
    change (if ⌊2*z x j⌋=⌊2*v x j⌋ then Sum.inl () else Sum.inr (⌊2*z x j⌋,⌊2*v x j⌋)) =
      (if ⌊2*z y j⌋=⌊2*v y j⌋ then Sum.inl () else Sum.inr (⌊2*z y j⌋,⌊2*v y j⌋)) at eq
    split_ifs at eq with X Y Y
    · have step (t : ℝ) (e : ⌊2*z t j⌋=⌊2*v t j⌋) : inc t j=tentSlope (z t j)*(c^j*w) := by
        simpa [inc,v] using tent_increment_on_piece (z t j) (v t j) e.symm
      simp only [ds,tentSlope_eq_of_half_index X.symm,tentSlope_eq_of_half_index Y.symm,sub_self,
        step x X,step y Y]
      exact ⟨trivial,by ring⟩
    · obtain ⟨Z,V⟩ : ⌊2*z x j⌋=⌊2*z y j⌋ ∧ ⌊2*v x j⌋=⌊2*v y j⌋ := by simpa using eq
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
    change (if ⌊2*z x j⌋=⌊2*v x j⌋ then Sum.inl () else Sum.inr (⌊2*z x j⌋,⌊2*v x j⌋))=Sum.inl () at H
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
  have cs (t : ℝ) := coordinate_summable hc (fun j => z t j)
  have csW (t : ℝ) := coordinate_summable hc (fun j => v t j)
  have finite : Summable (fun j : ℕ => (b*lam)^j*ds x j) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun j hj => by
      rw [van j (by simpa using hj),mul_zero]
  have aval : A=∑' j, (b*lam)^j*ds x j := by
    dsimp only [A]; simp only [Wv]
    change (∑ j ∈ Finset.range N, (b*lam)^j*ds x j) = _
    exact (tsum_eq_sum (s := Finset.range N) (fun j hj => by
      rw [van j (by simpa using hj),mul_zero])).symm
  constructor
  · rw [sums,sums,←(sw y).tsum_sub (sw x),aval]
    change _ = _*(y-x)+w*((∑' j, (lam*c)^j*tentSlope (z y j))-
      (∑' j, (lam*c)^j*tentSlope (z x j)))
    rw [←(cs y).tsum_sub (cs x),←tsum_mul_left,←tsum_mul_right,
      ←(finite.mul_right (y-x)).tsum_add (((cs y).sub (cs x)).mul_left w)]
    apply tsum_congr; intro j
    rw [←mul_sub,(termwise j).2,mul_pow,mul_pow]; ring
  · have eqD (t : ℝ) : D W t-D U t=∑' j, (lam*c)^j*ds t j := by
      change (∑' j, (lam*c)^j*tentSlope (W j+b^j*t))-(∑' j, (lam*c)^j*tentSlope (z t j))=_
      simp_rw [Wv,ds,mul_sub]; exact ((csW t).tsum_sub (cs t)).symm
    rw [eqD,eqD]
    exact tsum_congr fun j => by rw [(termwise j).1]

end Takagi
