import Takagi.Prof.PLBasic
import Takagi.Prof.SupportedPerturbation
import Takagi.NonunitHeightOne

/-! # Past perturbations of piecewise affine profiles

For a stationary law, all past coordinates stay inside their pieces throughout
a common neighbourhood of the origin, so a perturbation of the past changes the
two-sided height by an exactly linear function there, with the difference of
the past slopes as derivative. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace Prof
variable [PLProfile]

/-! ### Past slopes -/

/-- The slope of the negative-index part of the height. -/
def pastSlope (q : ℝ) (V : ℤ → ℝ) : ℝ := ∑' k : ℕ, q^(k+1) * slope (V (Int.negSucc k))

/-- The past slope at a circle-valued phase. -/
def pastSlopeAt (q : ℝ) (W : PhaseSpace) : ℝ := pastSlope q (fun j => phaseLift (W j))

theorem summable_pastSlope {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (V : ℤ → ℝ) :
    Summable (fun k : ℕ => q^(k+1) * slope (V (Int.negSucc k))) :=
  ((summable_geometric_of_lt_one q0 q1).mul_left q).of_norm_bounded _ fun k => by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg q0 _), pow_succ, Real.norm_eq_abs]
    calc q^k*q*|slope (V (Int.negSucc k))| ≤ q^k*q*1 :=
          mul_le_mul_of_nonneg_left (abs_slope_le _) (by positivity)
      _ = q * q^k := by ring

theorem abs_pastSlope_le {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (V : ℤ → ℝ) :
    |pastSlope q V| ≤ q / (1 - q) := by
  have S := summable_pastSlope q0 q1 V
  have G : Summable (fun k : ℕ => q^(k+1)) := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one q0 q1)
  rw [pastSlope, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm S.norm).trans ((S.norm.tsum_le_tsum (fun k => ?_) G).trans_eq ?_)
  · rw [norm_mul, Real.norm_of_nonneg (pow_nonneg q0 _)]
    exact mul_le_of_le_one_right (pow_nonneg q0 _) (abs_slope_le _)
  · rw [show (fun k : ℕ => q^(k+1)) = fun k => q * q^k by funext k; ring, tsum_mul_left,
      tsum_geometric_of_lt_one q0 q1, div_eq_mul_inv]

theorem measurable_pastSlope {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    Measurable (pastSlope q) := by
  let f (j : ℕ) (U : ℤ → ℝ) := q^(j+1) * slope (U (Int.negSucc j))
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ)) (f := fun J U => ∑ j ∈ J, f j U)
  · intro J; exact Finset.measurable_sum J (fun j _ => measurable_const.mul (measurable_slope.comp (measurable_pi_apply _)))
  · apply tendsto_pi_nhds.2; intro U
    exact (summable_pastSlope q0 q1 U).hasSum

theorem measurable_pastSlopeAt {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) : Measurable (pastSlopeAt q) :=
  (measurable_pastSlope q0 q1).comp
    (measurable_pi_lambda _ fun j => measurePreserving_phaseLift.measurable.comp (measurable_pi_apply j))

/-- Past perturbations change the height linearly on a common neighbourhood. -/
theorem pastPert_height_on_piece {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (V W : ℤ → ℝ) (fut : ∀ n : ℕ, W n = V n) (t : ℝ)
    (clearV : ∀ n : ℕ, SamePiece (V (Int.negSucc n)) (V (Int.negSucc n)+b^(Int.negSucc n)*t))
    (clearW : ∀ n : ℕ, SamePiece (W (Int.negSucc n)) (W (Int.negSucc n)+b^(Int.negSucc n)*t)) :
    height tent b lam W t-height tent b lam V t =
      (pastSlope (b*lam)⁻¹ W-pastSlope (b*lam)⁻¹ V)*t := by
  let d (j : ℤ) := incrementTerm tent b lam W j t-incrementTerm tent b lam V j t
  have sm (U : ℤ → ℝ) := summable_increment tent_lipschitz tent_norm_le hb hs h1 U t
  have sD : Summable d := (sm W).sub (sm V)
  have Dnat : Summable (fun n : ℕ => d (n:ℤ)) := sD.comp_injective Nat.cast_injective
  have Dneg : Summable (fun n : ℕ => d (-(n+1:ℤ))) :=
    sD.comp_injective (i := fun n : ℕ => -((n:ℤ)+1)) (by intro i j h; dsimp at h; omega)
  let q := (b*lam)⁻¹
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  have q0 : 0<q := inv_pos.mpr (mul_pos b0 l0)
  have hq : q<1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  let f (U : ℤ → ℝ) (n : ℕ) := q^(n+1)*slope (U (Int.negSucc n))
  have summ (U : ℤ → ℝ) : Summable (f U) := summable_pastSlope q0.le hq U
  have negterm (n : ℕ) : d (Int.negSucc n) = (f W n-f V n)*t := by
    let j := Int.negSucc n
    have coeff : lam^j*b^j=q^(n+1) := by simp [j,zpow_negSucc,q,mul_pow,inv_pow,mul_comm]
    change lam^j*(tent (W j+b^j*t)-tent (W j))-lam^j*(tent (V j+b^j*t)-tent (V j))=_
    rw [increment_on_piece (clearW n),increment_on_piece (clearV n)]
    simp only [add_sub_cancel_left,f,←coeff]
    change _ = (lam^j*b^j*slope (W j)-lam^j*b^j*slope (V j))*t
    ring
  change (∑' j, incrementTerm tent b lam W j t)-(∑' j, incrementTerm tent b lam V j t)=_
  rw [←(sm W).tsum_sub (sm V)]
  change (∑' j, d j)=_
  rw [tsum_of_nat_of_neg_add_one Dnat Dneg]
  have zero (n : ℕ) : d (n:ℤ)=0 := by simp [d,incrementTerm,fut n]
  simp_rw [zero]; rw [tsum_zero,zero_add]
  change (∑' n : ℕ, d (Int.negSucc n))=_
  simp_rw [negterm]
  rw [tsum_mul_right,(summ W).tsum_sub (summ V)]; rfl

theorem torusHeight_eq_lift (b lam : ℝ) (V : PhaseSpace) (t : ℝ) :
    torusHeight b lam V t = height tent b lam (fun j => phaseLift (V j)) t := by
  have e : (fun j => ((phaseLift (V j) : ℝ) : PhaseCircle)) = V := funext fun j => (phaseLift_spec _).2
  rw [← torusHeight_of_real, e]

/-- A physical perturbation of the past makes the height difference
differentiable at almost every phase, with the difference of past slopes as
derivative. -/
theorem pastPert_derivative {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) {w : PhaseSpace}
    (hw : w ∈ orbitGroup b) (fut : ∀ n : ℕ, w n = 0) :
    ∀ᵐ V ∂(η : Measure PhaseSpace),
      HasDerivAt (fun h => torusHeight b lam (V+w) h-torusHeight b lam V h)
        (pastSlopeAt (b*lam)⁻¹ (V+w) - pastSlopeAt (b*lam)⁻¹ V) 0 := by
  have mp : MeasurePreserving (fun z : PhaseSpace => z+w) (η : Measure PhaseSpace) η := stat.2 ⟨w,hw⟩
  filter_upwards [stationary_past_samePiece hb η stat.2,
    mp.quasiMeasurePreserving.ae (stationary_past_samePiece hb η stat.2)] with V hV hW
  obtain ⟨d,dp,cV⟩ := hV
  obtain ⟨e,ep,cW⟩ := hW
  let A := pastSlopeAt (b*lam)⁻¹ (V+w) - pastSlopeAt (b*lam)⁻¹ V
  have lin : ∀ t, |t| < min d e →
      torusHeight b lam (V+w) t-torusHeight b lam V t = A * t := by
    intro t ht
    rw [torusHeight_eq_lift, torusHeight_eq_lift]
    have fut' : ∀ n : ℕ, phaseLift ((V+w) n) = phaseLift (V n) := fun n => by simp [fut n]
    exact pastPert_height_on_piece hb hs h1 _ _ fut' t
      (fun n => cV t (ht.trans_le (min_le_left _ _)) n) (fun n => cW t (ht.trans_le (min_le_right _ _)) n)
  have near : (fun h => torusHeight b lam (V+w) h-torusHeight b lam V h) =ᶠ[𝓝 0] (fun h => A * h) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min dp ep)] with t ht
    rw [mem_ball, Real.dist_eq, sub_zero] at ht
    exact lin t ht
  have H : HasDerivAt (fun h : ℝ => A * h) A 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul A
  exact H.congr_of_eventuallyEq near

end Prof
end Takagi
