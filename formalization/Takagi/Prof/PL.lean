import Takagi.Prof.SupportedPerturbation
import Takagi.NonunitHeightOne
import Takagi.ParentPastCells

/-! # Piecewise affine profiles

A normalized profile is *piecewise affine* when finitely many knots per
period cut the line into pieces on which it is affine. Its right slope is
then a bounded measurable step function. For a stationary law, all past
coordinates stay inside their pieces throughout a common neighbourhood of
the origin, so a perturbation of the past changes the two-sided height by an
exactly linear function there, with the difference of the past slopes as
derivative. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- A normalized profile with finitely many affine pieces per period. -/
class PLProfile extends Profile where
  /-- number of knots per period -/
  N : ℕ
  /-- the knots in one period -/
  knot : Fin N → ℝ
  knot_mem : ∀ i, knot i ∈ Ico (0:ℝ) 1
  /-- the right slope -/
  slope : ℝ → ℝ
  measurable_slope : Measurable slope
  slope_add_one : ∀ x, slope (x+1) = slope x
  /-- affine on every piece, with the right slope -/
  incr : ∀ x y, (∀ i (k : ℤ), knot i + k ∉ Ioc (min x y) (max x y)) → fn y - fn x = slope x * (y - x)
  /-- the slope is not constant -/
  slope_ne : ∃ x y, slope x ≠ slope y

namespace Prof
variable [PLProfile]

/-- Two points lie in one affine piece. -/
def SamePiece (x y : ℝ) : Prop := ∀ i (k : ℤ), PLProfile.knot i + k ∉ Ioc (min x y) (max x y)

/-- The right slope of the profile. -/
def slope (x : ℝ) : ℝ := PLProfile.slope x

theorem measurable_slope : Measurable slope := PLProfile.measurable_slope

theorem slope_add_one (x : ℝ) : slope (x+1) = slope x := PLProfile.slope_add_one x

theorem slope_add_int (x : ℝ) (k : ℤ) : slope (x + k) = slope x := by
  induction k using Int.induction_on with
  | hz => simp
  | hp n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, slope_add_one, ih]
  | hn n ih =>
    rw [← ih, ← slope_add_one]; congr 1; push_cast; ring

theorem increment_on_piece {x y : ℝ} (h : SamePiece x y) : tent y - tent x = slope x * (y - x) :=
  PLProfile.incr x y h

theorem samePiece_comm {x y : ℝ} : SamePiece x y ↔ SamePiece y x := by
  simp only [SamePiece, min_comm, max_comm]

/-- To the right of every point there is a knot-free interval. -/
theorem exists_clear_right (x : ℝ) : ∃ ε > 0, ∀ i (k : ℤ), PLProfile.knot i + k ∉ Ioc x (x+ε) := by
  classical
  let S : Finset ℝ := (Finset.univ : Finset (Fin PLProfile.N)).image
    (fun i => PLProfile.knot i + (⌊x - PLProfile.knot i⌋ + 1 : ℤ))
  have pos : ∀ s ∈ S, x < s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have := Int.lt_floor_add_one (x - PLProfile.knot i)
    push_cast; linarith
  by_cases ne : S.Nonempty
  · refine ⟨(S.min' ne - x)/2, half_pos (sub_pos.2 (pos _ (S.min'_mem ne))), ?_⟩
    intro i k hk
    have mem : PLProfile.knot i + (⌊x - PLProfile.knot i⌋ + 1 : ℤ) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have le := S.min'_le _ mem
    have k1 : ⌊x - PLProfile.knot i⌋ + 1 ≤ k := by
      have : x - PLProfile.knot i < k := by linarith [hk.1]
      have := Int.floor_lt.2 (show x - PLProfile.knot i < (k:ℝ) from this)
      omega
    have : ((⌊x - PLProfile.knot i⌋ + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast k1
    linarith [hk.2, pos _ (S.min'_mem ne)]
  · refine ⟨1, one_pos, fun i k _ => ne ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩

theorem samePiece_of_clear {x ε y : ℝ} (hc : ∀ i (k : ℤ), PLProfile.knot i + k ∉ Ioc x (x+ε))
    (h0 : x ≤ y) (h1 : y ≤ x + ε) : SamePiece x y ∧ SamePiece y (x+ε) := by
  constructor
  · intro i k hk
    rw [min_eq_left h0, max_eq_right h0] at hk
    exact hc i k ⟨hk.1, hk.2.trans h1⟩
  · intro i k hk
    rw [min_eq_left h1, max_eq_right h1] at hk
    exact hc i k ⟨lt_of_le_of_lt h0 hk.1, hk.2⟩

/-- The right slope is at most one in modulus. -/
theorem abs_slope_le (x : ℝ) : |slope x| ≤ 1 := by
  obtain ⟨ε, εp, hc⟩ := exists_clear_right x
  have hε := (samePiece_of_clear hc le_rfl (by linarith)).2
  have e := increment_on_piece hε
  have l := abs_tent_sub_le (x + ε) x
  rw [e, abs_mul, show x + ε - x = ε by ring, abs_of_pos εp] at l
  exact le_of_mul_le_mul_right (by linarith) εp

/-- The right slope is constant on a right neighbourhood of every point. -/
theorem slope_right_const (x : ℝ) : ∃ ε > 0, ∀ y, x ≤ y → y < x + ε → slope y = slope x := by
  obtain ⟨ε, εp, hc⟩ := exists_clear_right x
  refine ⟨ε, εp, fun y h0 h1 => ?_⟩
  obtain ⟨p1, p2⟩ := samePiece_of_clear hc h0 h1.le
  have e1 := increment_on_piece p1
  have e2 := increment_on_piece p2
  have e3 := increment_on_piece (samePiece_of_clear hc le_rfl (by linarith)).2
  have : (slope y - slope x) * (x + ε - y) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

theorem slope_circle {x y : ℝ} (h : (x : PhaseCircle) = (y : PhaseCircle)) : slope x = slope y := by
  obtain ⟨k, hk⟩ := circle_lifts_int h
  rw [hk, slope_add_int]

/-! ### Clearance of the knots -/

/-- The cut points used for clearance: knots, knots shifted by one, `0` and `1`. -/
def cutPoint : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2 → ℝ
  | .inl i => PLProfile.knot i
  | .inr (.inl i) => PLProfile.knot i + 1
  | .inr (.inr j) => j.val

/-- If neither of two nearby points, one of them in `(0,1]`, lies on the other
side of a cut, they are in the same piece. -/
theorem samePiece_of_cuts {z w : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) (hwz : |w - z| < 1)
    (h : ∀ c, (w < cutPoint c ↔ z < cutPoint c) ∧ w ≠ cutPoint c) : SamePiece z w := by
  intro i k hk
  have k0 := (PLProfile.knot_mem i)
  have w0 : 0 < w := by
    have := (h (.inr (.inr 0))).1; simp only [cutPoint, Fin.val_zero, Nat.cast_zero] at this
    rcases lt_or_ge w 0 with hw | hw
    · exact absurd (this.1 hw) (not_lt.2 hz.1.le)
    · exact lt_of_le_of_ne hw (fun e => (h (.inr (.inr 0))).2 (by simp [cutPoint, e]))
  have ab := abs_lt.1 hwz
  have lo : 0 < PLProfile.knot i + k := lt_of_le_of_lt (le_min hz.1.le w0.le) hk.1
  have hi : PLProfile.knot i + k < 2 := lt_of_le_of_lt hk.2 (max_lt (by linarith [hz.2]) (by linarith [hz.2]))
  have kk : k = 0 ∨ k = 1 := by
    have a : (-1:ℝ) < k := by linarith [k0.2]
    have b' : (k:ℝ) < 2 := by linarith [k0.1]
    have a' : -1 < k := by exact_mod_cast a
    have b'' : k < 2 := by exact_mod_cast b'
    omega
  let c : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2 := if k = 0 then .inl i else .inr (.inl i)
  have ec : cutPoint c = PLProfile.knot i + k := by
    rcases kk with rfl | rfl <;> simp [c, cutPoint]
  obtain ⟨iff, ne⟩ := h c
  rw [ec] at iff ne
  rcases le_total z w with hzw | hzw
  · rw [min_eq_left hzw, max_eq_right hzw] at hk
    have : PLProfile.knot i + k < w := lt_of_le_of_ne hk.2 (Ne.symm ne)
    exact (not_lt.2 this.le) (iff.2 hk.1)
  · rw [min_eq_right hzw, max_eq_left hzw] at hk
    exact (not_lt.2 hk.2) (iff.1 hk.1)

/-- At almost every phase of a translation invariant law, the past coordinates
stay in their affine pieces throughout one neighbourhood of the origin. -/
theorem stationary_past_samePiece {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ d : ℝ, 0<d ∧ ∀ t, |t|<d → ∀ n : ℕ,
      SamePiece (phaseLift (V (Int.negSucc n))) (phaseLift (V (Int.negSucc n))+b^(Int.negSucc n)*t) := by
  have b0 := zero_lt_one.trans hb
  let u (n : ℕ) (_ : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) (V : PhaseSpace) := phaseLift (V (Int.negSucc n))
  let a (_ : ℕ) (c : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) := cutPoint c
  let v (n : ℕ) (_ : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) (_ : PhaseSpace) := b^(Int.negSucc n)
  have pres (n : ℕ) := measurePreserving_phaseLift.comp (stationary_phase_coordinate_uniform b0.ne' μ inv (Int.negSucc n))
  have speed (n : ℕ) c (V : PhaseSpace) : |v n c V| ≤ 1*(b⁻¹)^n := by
    simp only [v, one_mul, zpow_negSucc, ← inv_pow, abs_of_pos (pow_pos (inv_pos.mpr b0) _)]
    exact pow_le_pow_of_le_one (inv_nonneg.mpr b0.le) (inv_lt_one_of_one_lt₀ hb).le (by omega)
  have data := past_affine_cuts_stable (μ : Measure PhaseSpace) u a (fun n _ => (pres n).measurable)
    (fun n _ => (pres n).map_eq.le.trans Measure.restrict_le_self) (inv_nonneg.mpr b0.le)
    (inv_lt_one_of_one_lt₀ hb) zero_lt_one v speed
  filter_upwards [data] with V g
  obtain ⟨d, pos, H⟩ := g
  refine ⟨min d 1, lt_min pos one_pos, fun t ht n => samePiece_of_cuts (phaseLift_spec _).1 ?_
    (fun c => H t (ht.trans_le (min_le_left _ _)) n c)⟩
  rw [add_sub_cancel_left, abs_mul]
  have e : |b^(Int.negSucc n)| ≤ 1 := by
    rw [zpow_negSucc, abs_inv, abs_pow, abs_of_pos b0]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)
  calc |b^(Int.negSucc n)| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right e (abs_nonneg t)
    _ < 1 := by rw [one_mul]; exact ht.trans_le (min_le_right _ _)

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
