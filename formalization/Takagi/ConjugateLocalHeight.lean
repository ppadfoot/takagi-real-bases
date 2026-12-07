import Takagi.ConjugatePieces
import Takagi.ConjugatePhase

/-! Piece formulas at the actual center of a stationary tent phase. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped ENNReal Topology

private theorem future_increment_sum {b lam : ℝ} (lp : 0 ≤ lam) (h1 : lam<1)
    (U : ℤ → ℝ) (h : ℝ) :
    (∑' n : ℕ, incrementTerm tent b lam U (n:ℤ) h) =
      series b lam (fun n => U n) h-series b lam (fun n => U n) 0 := by
  rw [series,series,←(summable_term lp h1 b _ h).tsum_sub (summable_term lp h1 b _ 0)]
  apply tsum_congr; intro n
  simp only [incrementTerm,term,zpow_natCast,mul_zero,zero_add,mul_sub]
  rw [add_comm (U n)]

private theorem past_increment_sum (b lam : ℝ) (U : ℤ → ℝ) (h : ℝ)
    (clear : ∀ n : ℕ, ⌊2*(U (Int.negSucc n)+b^(Int.negSucc n)*h)⌋=⌊2*U (Int.negSucc n)⌋) :
    (∑' n : ℕ, incrementTerm tent b lam U (Int.negSucc n) h)=pastSlopeValue (b*lam)⁻¹ U*h := by
  rw [pastSlopeValue,←tsum_mul_right]
  apply tsum_congr; intro n
  simp only [incrementTerm,tent_increment_on_piece _ _ (clear n),add_sub_cancel_left]
  have eq : lam^(Int.negSucc n)*b^(Int.negSucc n)=(b*lam)⁻¹^(n+1) := by
    simp [zpow_negSucc,mul_pow,inv_pow,mul_comm]
  rw [←eq]; ring

theorem height_on_clear_past {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (U : ℤ → ℝ) (h : ℝ) (clear : ∀ n : ℕ,
      ⌊2*(U (Int.negSucc n)+b^(Int.negSucc n)*h)⌋=⌊2*U (Int.negSucc n)⌋) :
    height tent b lam U h =
      series b lam (fun n => U n) h-series b lam (fun n => U n) 0 +
        pastSlopeValue (b*lam)⁻¹ U*h := by
  let f (j : ℤ) := incrementTerm tent b lam U j h
  have sm : Summable f := summable_increment tent_lipschitz tent_norm_le hb hs h1 U h
  have sp : Summable (fun n : ℕ => f (n:ℤ)) := sm.comp_injective Nat.cast_injective
  have sn : Summable (fun n : ℕ => f (-((n:ℤ)+1))) := sm.comp_injective
    (i := fun n : ℕ => -((n:ℤ)+1)) (by intro i j eq; dsimp at eq; omega)
  change (∑' j, f j)=_
  rw [tsum_of_nat_of_neg_add_one sp sn]
  exact congrArg₂ (·+·) (future_increment_sum ((inv_pos.mpr (zero_lt_one.trans hb)).trans hs).le h1 U h)
    (past_increment_sum b lam U h clear)

/-- At almost every physical center, one measurable crossing code and a
single neighborhood give both real conjugate identities (P), for the
two-sided height and D. The exceptional set can depend on w. -/
theorem conjugate_height_on_center_piece {b lam c : ℝ} (hb : 1<b) (hs : b⁻¹<lam)
    (h1 : lam<1) (hc : |c|<1) (w : ℝ) (hw : |w|≤1)
    (physical : (fun j : ℤ => ((c^j*w:ℝ):PhaseCircle)) ∈ orbitGroup b)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ N : ℕ, ∃ d : ℝ, 0<d ∧
      let U (j : ℕ) := phaseLift (V j)
      let W (j : ℕ) := U j+c^j*w
      let D := conjugateCoordinate (lam*c) b
      let A := pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift ((V+T) j)) -
        pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift (V j)) +
        ∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (W j)-tentSlope (U j))
      (∀ j ≥ N, conjugateCrossingCode b c w U 0 j = Sum.inl ()) ∧
      ∀ h : ℝ, |h|<d → conjugateCrossingCode b c w U h=conjugateCrossingCode b c w U 0 →
        torusHeight b lam (V+T) h-torusHeight b lam V h=A*h+w*(D U h-D U 0) ∧
        D W h-D U h=D W 0-D U 0 := by
  intro T
  have b0 := zero_lt_one.trans hb
  have lp := (inv_pos.mpr b0).trans hs
  have ac : |lam*c|<1 := by rw [abs_mul,abs_of_pos lp]; nlinarith [mul_nonneg lp.le (sub_nonneg.mpr hc.le)]
  have past := stationary_past_avoids_knots hb μ inv
  have tr := inv ⟨T,physical⟩
  filter_upwards [past,tr.quasiMeasurePreserving.ae past,
    conjugate_future_crossings_finite b0.ne' hc μ inv] with V hp hp' finite
  obtain ⟨d,hd,H⟩ := hp
  obtain ⟨d',hd',H'⟩ := hp'
  obtain ⟨N,hN⟩ := eventually_atTop.1 finite
  refine ⟨N,min d d',lt_min hd hd',?_⟩
  intro U W D A
  have tail (j : ℕ) (hj : N ≤ j) : conjugateCrossingCode b c w U 0 j = Sum.inl () := by
    simp [conjugateCrossingCode,U,(hN j hj w hw).symm]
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
    | ofNat n => change ((U n+c^n*w:ℝ):PhaseCircle)=V _+_
                 rw [AddCircle.coe_add,(phaseLift_spec _).2]; rfl
    | negSucc n => exact (phaseLift_spec _).2
  have qr := height_on_clear_past hb hs h1 R h (H h (lt_of_lt_of_le hh (min_le_left _ _)))
  have qs := height_on_clear_past hb hs h1 S h (H' h (lt_of_lt_of_le hh (min_le_right _ _)))
  have id := conjugate_future_piece_identities lp.le h1 ac U 0 h N tail code.symm
  dsimp only at id
  simp only [mul_zero,add_zero,sub_zero] at id
  refine ⟨?_,id.2⟩
  rw [←liftS,torusHeight_of_real,←liftR,torusHeight_of_real,qr,qs]
  change (series b lam W h-series b lam W 0+pastSlopeValue (b*lam)⁻¹ S*h) -
    (series b lam U h-series b lam U 0+pastSlopeValue (b*lam)⁻¹ R*h) = _
  change _ = (pastSlopeValue (b*lam)⁻¹ S-pastSlopeValue (b*lam)⁻¹ R+
    ∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (W j)-tentSlope (U j)))*h+
      w*(D U h-D U 0)
  linear_combination id.1

/-- At the golden ratio the fast-coordinate argument covers every
supercritical amplitude. -/
theorem golden_conjugateCoordinate_deriv_zero {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    ∀ᵐ V ∂(physicalHaar goldenRatio : Measure PhaseSpace),
      HasDerivAt (conjugateCoordinate (lam*goldenConj) goldenRatio (fun n => phaseLift (V (n:ℤ)))) 0 0 := by
  have lp := (inv_pos.mpr gold_pos).trans hs
  apply conjugateCoordinate_deriv_zero one_lt_gold _ _ (physicalHaar_stationary one_lt_gold).2
  rw [abs_mul,abs_of_pos lp,abs_of_neg goldConj_neg]
  calc
    _ = -(goldenRatio*goldenConj)*lam := by ring
    _ < 1 := by simpa [gold_mul_goldConj] using h1

end Takagi
