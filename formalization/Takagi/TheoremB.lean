import Takagi.PolygonalPL
import Takagi.Prof.NonunitCase
import Takagi.Prof.Transcendental
import Takagi.Prof.ComplexConjugateHeightOne
import Takagi.Prof.UnitSlowCase
import Takagi.Prof.ErgodicHeightTransfer
import Takagi.Prof.SharpTransfer
import Takagi.AlgebraicTheoremA
import Takagi.UnitSlowCase
import Takagi.JumpPaths
import Takagi.PhaseSpectrum
import Takagi.ExceptionalPairs

/-! # Theorem B: the phase spectrum of polygonal profiles

Assembly of Theorem B for a nonconstant continuous `1`-periodic profile `ψ`
with finitely many affine pieces per period, `b > 1` and `b⁻¹ < λ < 1`, with
`D = 2 + log λ / log b`:

* (B0) every graph has Hausdorff dimension in `[1, D]`;
* (B1) without a cancelling two-sided phase every prescribed phase gives graph
  dimension `D`, and on bounded inputs the natural graph measure is exact
  dimensional of dimension `D`;
* (B2) a cancelling phase gives a periodic cancelling phase;
* (B3) a cancelling phase gives every dimension in `[1, D]`, with any finite
  set of prescribed phase coordinates;
* (B4) the exceptional pairs `(b, λ)` are the roots `(R^{1/n}, L^{1/n})` of a
  finite list of rational pairs.

Part (B1) runs through the normalized profile `aψ + c` (`Polygonal.exists_PLProfile`)
and the case analysis on the base of the generalized stationary machinery. -/

noncomputable section
set_option linter.unusedSectionVars false

namespace Takagi
open Set Filter MeasureTheory Metric Polynomial
open scoped ENNReal NNReal Topology

/-! ### Height one at every base for piecewise affine profiles -/

/-- Every ergodic jointly stationary law has height dimension one, at every
supercritical pair without cancelling phases. -/
theorem Prof.ergodic_height_one_all [PLProfile] {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    [Prof.NoCancel b lam]
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    Prof.HeightOneForLaw b lam η := by
  have b0 := zero_lt_one.trans hb
  by_cases tr : Transcendental ℤ b
  · exact Prof.transcendental_ergodic_height_one hb hs h1
      (transcendental_orbitGroup_eq_top b0.ne' tr) η stat erg
  obtain ⟨P, prim, irr, root⟩ := exists_minimal_relation tr
  have p0 := minimal_relation_coeff_zero b0.ne' irr root
  by_cases two : 2 ≤ (P.coeff 0).natAbs
  · exact (Prof.nonunit_ergodic_height_one hb hs h1 prim irr root two η stat erg).1
  have one : (P.coeff 0).natAbs = 1 := by
    have := Int.natAbs_pos.2 p0; omega
  by_cases fastRoot : ∃ c : ℂ, aeval c P = 0 ∧ b*(lam*‖c‖) < 1
  · obtain ⟨c, cr, fast⟩ := fastRoot
    have c0 : c ≠ 0 := by
      rintro rfl
      apply p0
      have h := cr
      rw [aeval_def, eval₂_at_zero] at h
      exact (map_eq_zero_iff _ (RingHom.injective_int _)).1 h
    have lp := (inv_pos.mpr b0).trans hs
    have bl : 1 < b * lam := (inv_lt_iff_one_lt_mul₀' b0).1 hs
    have hc : ‖c‖ < 1 := by
      refine not_le.1 fun big => ?_
      have : b * lam ≤ b * (lam * ‖c‖) := by nlinarith [mul_pos b0 lp]
      linarith
    exact (Prof.complexConj_ergodic_height_one ⟨hb, c0, hc, fast, conjugate_phases_of_root irr root cr,
      root_powers_not_rational hb irr root cr hc⟩ hs h1 η stat erg).1
  · have unit : IsUnit (P.coeff 0) := Int.isUnit_iff_natAbs_eq.2 one
    obtain ⟨c, cpos, small, cr⟩ := contracting_root_of_unit hb P prim.ne_zero root unit
    have phases (w : ℂ) : conjTranslation c w ∈ orbitGroup b := by
      have e : conjTranslation c w = fun j : ℤ => (((w*c^j).re:ℝ):PhaseCircle) := by
        funext j; simp [conjTranslation, mul_comm]
      rw [e]; exact conjugate_phases_of_root irr root cr w
    exact Prof.height_one_of_contracting_conjugate hb hs h1 (norm_pos_iff.1 cpos) small
      (root_powers_not_rational hb irr root cr small) phases η stat erg

/-- Sharp dimension of every prescribed-phase graph of a piecewise affine
profile without cancelling phases, and exact dimensionality of its natural
measure on bounded inputs. -/
theorem Prof.sharp_graph_all [PLProfile] {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    [Prof.NoCancel b lam] (θ : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (Prof.graph b lam θ I) = ENNReal.ofReal (2+Real.log lam/Real.log b) ∧
      (Bornology.IsBounded I →
        ExactDimensional (Prof.graphMeasure b lam θ I) (2+Real.log lam/Real.log b)) := by
  have est : Prof.StationaryHeightOne b lam univ := fun μ hμ =>
    Prof.height_lower_of_ergodic_laws hb hs h1 isClosed_univ
      (fun ν hν erg => Prof.ergodic_height_one_all hb hs h1 ν hν.1 erg) μ hμ
  let V (j : ℤ) := θ j.toNat
  have inc : (fun j => (V j : PhaseCircle)) ∈ (univ : Set PhaseSpace) := mem_univ _
  have sh : MapsTo phaseShift univ univ := mapsTo_univ _ _
  have tr (w : orbitGroup b) : MapsTo (fun z : PhaseSpace => z+w.val) univ univ := mapsTo_univ _ _
  constructor
  · simpa only [V, Int.toNat_natCast] using
      Prof.prescribed_phase_graph_dimension hb hs h1 isClosed_univ sh tr est inc hi
  · intro hI
    simpa only [V, Int.toNat_natCast] using
      (Prof.sharp_graph_of_stationary_height hb hs h1 isClosed_univ sh tr est inc hi hI).2

/-! ### Vertical affine changes of the plane -/

/-- The vertical affine map `(x, y) ↦ (x, a y + c)`. -/
def vertAff (a c : ℝ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, a * z.im + c⟩
  invFun z := ⟨z.re, (z.im - c) / a⟩
  left_inv z := by
    apply Complex.ext
    · rfl
    · change (a * z.im + c - c) / a = z.im
      field_simp
  right_inv z := by
    apply Complex.ext
    · rfl
    · change a * ((z.im - c) / a) + c = z.im
      field_simp
  continuous_toFun := by
    have e : (fun z : ℂ => (⟨z.re, a * z.im + c⟩ : ℂ)) =
        fun z => (z.re : ℂ) + ((a * z.im + c : ℝ) : ℂ) * Complex.I := by
      funext z; rw [Complex.mk_eq_add_mul_I]
    rw [e]
    exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
      ((Complex.continuous_ofReal.comp ((continuous_const.mul Complex.continuous_im).add
        continuous_const)).mul continuous_const)
  continuous_invFun := by
    have e : (fun z : ℂ => (⟨z.re, (z.im - c) / a⟩ : ℂ)) =
        fun z => (z.re : ℂ) + (((z.im - c) / a : ℝ) : ℂ) * Complex.I := by
      funext z; rw [Complex.mk_eq_add_mul_I]
    rw [e]
    exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
      ((Complex.continuous_ofReal.comp ((Complex.continuous_im.sub continuous_const).div_const a)).mul
        continuous_const)

theorem vertAff_apply (a c : ℝ) (ha : a ≠ 0) (z : ℂ) :
    vertAff a c ha z = ⟨z.re, a * z.im + c⟩ := rfl

theorem vertAff_symm_apply (a c : ℝ) (ha : a ≠ 0) (z : ℂ) :
    (vertAff a c ha).symm z = ⟨z.re, (z.im - c) / a⟩ := rfl

theorem norm_mk_le (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| := Complex.norm_le_abs_re_add_abs_im _

/-- The vertical map stretches distances by at most `1 + |a|`. -/
theorem dist_vertAff_le (a c : ℝ) (ha : a ≠ 0) (u v : ℂ) :
    dist (vertAff a c ha u) (vertAff a c ha v) ≤ (1 + |a|) * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, vertAff_apply, vertAff_apply]
  have e : (⟨u.re, a * u.im + c⟩ : ℂ) - ⟨v.re, a * v.im + c⟩ = ⟨(u - v).re, a * (u - v).im⟩ := by
    apply Complex.ext <;> simp; ring
  rw [e]
  refine (norm_mk_le _ _).trans ?_
  rw [abs_mul]
  have h1 := Complex.abs_re_le_norm (u - v)
  have h2 := Complex.abs_im_le_norm (u - v)
  nlinarith [abs_nonneg a]

theorem vertAff_symm_eq (a c : ℝ) (ha : a ≠ 0) :
    ⇑(vertAff a c ha).symm = vertAff a⁻¹ (-c/a) (inv_ne_zero ha) := by
  funext z
  rw [vertAff_symm_apply, vertAff_apply]
  apply Complex.ext
  · rfl
  · change (z.im - c) / a = a⁻¹ * z.im + -c / a
    field_simp; ring

theorem lipschitz_vertAff (a c : ℝ) (ha : a ≠ 0) :
    LipschitzWith ⟨1 + |a|, by positivity⟩ (vertAff a c ha) :=
  LipschitzWith.of_dist_le_mul fun u v => dist_vertAff_le a c ha u v

theorem dimH_image_vertAff (a c : ℝ) (ha : a ≠ 0) (S : Set ℂ) :
    dimH (vertAff a c ha '' S) = dimH S := by
  refine le_antisymm ((lipschitz_vertAff a c ha).dimH_image_le S) ?_
  have h := (lipschitz_vertAff a⁻¹ (-c/a) (inv_ne_zero ha)).dimH_image_le (vertAff a c ha '' S)
  rw [← vertAff_symm_eq a c ha] at h
  have e : (vertAff a c ha).symm '' (vertAff a c ha '' S) = S := (vertAff a c ha).toEquiv.symm_image_image S
  rwa [e] at h

/-- Exact dimensionality is preserved by bi-Lipschitz homeomorphisms of the plane. -/
theorem ExactDimensional.map_homeomorph {μ : Measure ℂ} [IsFiniteMeasure μ] {d : ℝ} (hd : 0 < d)
    (F : ℂ ≃ₜ ℂ) {L : ℝ} (L1 : 1 ≤ L)
    (up : ∀ u v, dist (F u) (F v) ≤ L * dist u v) (down : ∀ u v, dist u v ≤ L * dist (F u) (F v))
    (h : ExactDimensional μ d) : ExactDimensional (μ.map F) d := by
  have me := F.measurableEmbedding
  have L0 : 0 < L := zero_lt_one.trans_le L1
  unfold ExactDimensional at h ⊢
  rw [me.ae_map_iff]
  filter_upwards [h] with z hz
  have sub1 (r : ℝ) : ball z (r / L) ⊆ F ⁻¹' ball (F z) r := fun w hw => by
    rw [mem_ball] at hw
    rw [mem_preimage, mem_ball]
    calc dist (F w) (F z) ≤ L * dist w z := up w z
      _ < L * (r / L) := mul_lt_mul_of_pos_left hw L0
      _ = r := by field_simp
  have sub2 (r : ℝ) : F ⁻¹' ball (F z) r ⊆ ball z (L * r) := fun w hw => by
    rw [mem_preimage, mem_ball] at hw
    rw [mem_ball]
    calc dist w z ≤ L * dist (F w) (F z) := down w z
      _ < L * r := mul_lt_mul_of_pos_left hw L0
  -- radii rescaled by a constant factor
  have scale (κ : ℝ) (κ0 : 0 < κ) :
      Tendsto (fun r : ℝ => Real.log (μ (ball z (κ * r))).toReal / Real.log r) (𝓝[>] 0) (𝓝 d) := by
    have tκ : Tendsto (fun r : ℝ => κ * r) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun r : ℝ => κ * r) (𝓝 0) (𝓝 (κ * 0)) := tendsto_id.const_mul κ
        rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact mul_pos κ0 hr
    have hlog : Tendsto Real.log (𝓝[>] (0:ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
    have ratio : Tendsto (fun r : ℝ => Real.log (κ * r) / Real.log r) (𝓝[>] 0) (𝓝 1) := by
      have t0 : Tendsto (fun r : ℝ => Real.log κ * (Real.log r)⁻¹) (𝓝[>] 0) (𝓝 (Real.log κ * 0)) :=
        hlog.inv_tendsto_atBot.const_mul _
      rw [mul_zero] at t0
      have t1 := t0.const_add 1
      rw [add_zero] at t1
      refine t1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
      have lr : Real.log r ≠ 0 := (Real.log_neg hr.1 hr.2).ne
      rw [Real.log_mul κ0.ne' hr.1.ne']
      field_simp; ring
    have prod := (hz.comp tκ).mul ratio
    rw [mul_one] at prod
    refine prod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min 1 κ⁻¹ by positivity)] with r hr
    have r1 : r < 1 := hr.2.trans_le (min_le_left _ _)
    have rκ : κ * r < 1 := by
      have := hr.2.trans_le (min_le_right _ _)
      calc κ * r < κ * κ⁻¹ := mul_lt_mul_of_pos_left this κ0
        _ = 1 := mul_inv_cancel₀ κ0.ne'
    have l1 : Real.log (κ * r) ≠ 0 := (Real.log_neg (mul_pos κ0 hr.1) rκ).ne
    simp only [Function.comp]
    field_simp
  have lowF := scale L⁻¹ (inv_pos.2 L0)
  have upF := scale L L0
  have eqF (r : ℝ) : (μ.map F) (ball (F z) r) = μ (F ⁻¹' ball (F z) r) := me.map_apply _ _
  -- squeeze
  have lowPos : ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < Real.log (μ (ball z (L⁻¹ * r))).toReal / Real.log r :=
    lowF.eventually (lt_mem_nhds hd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' upF lowF ?_ ?_
  · filter_upwards [lowPos, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hpos hr
    have lr : Real.log r < 0 := Real.log_neg hr.1 hr.2
    have m1pos : 0 < (μ (ball z (L⁻¹ * r))).toReal := by
      have : Real.log (μ (ball z (L⁻¹ * r))).toReal < 0 := by
        have := mul_neg_of_pos_of_neg hpos lr
        rwa [div_mul_cancel₀ _ lr.ne] at this
      rcases (ENNReal.toReal_nonneg (a := μ (ball z (L⁻¹ * r)))).lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, Real.log_zero] at this; exact absurd this (lt_irrefl 0)
    have mono : (μ.map F (ball (F z) r)).toReal ≤ (μ (ball z (L * r))).toReal := by
      rw [eqF]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (sub2 r))
    have mono1 : (μ (ball z (L⁻¹ * r))).toReal ≤ (μ.map F (ball (F z) r)).toReal := by
      rw [eqF]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      rw [inv_mul_eq_div]; exact sub1 r
    exact div_le_div_of_nonpos_of_le lr.le (Real.log_le_log (m1pos.trans_le mono1) mono)
  · filter_upwards [lowPos, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hpos hr
    have lr : Real.log r < 0 := Real.log_neg hr.1 hr.2
    have m1pos : 0 < (μ (ball z (L⁻¹ * r))).toReal := by
      have : Real.log (μ (ball z (L⁻¹ * r))).toReal < 0 := by
        have := mul_neg_of_pos_of_neg hpos lr
        rwa [div_mul_cancel₀ _ lr.ne] at this
      rcases (ENNReal.toReal_nonneg (a := μ (ball z (L⁻¹ * r)))).lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, Real.log_zero] at this; exact absurd this (lt_irrefl 0)
    have mono1 : (μ (ball z (L⁻¹ * r))).toReal ≤ (μ.map F (ball (F z) r)).toReal := by
      rw [eqF]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      rw [inv_mul_eq_div]; exact sub1 r
    exact div_le_div_of_nonpos_of_le lr.le (Real.log_le_log m1pos mono1)

/-! ### Transfer from the normalized profile -/

/-- The natural measure on the graph of the one-sided series over `J`: the
normalized length on `J` lifted to the graph. -/
def polyGraphMeasure (ψ : ℝ → ℝ) (b lam : ℝ) (θ : ℕ → ℝ) (J : Set ℝ) : Measure ℂ :=
  Measure.map (fun x : ℝ => (⟨x, polySeries ψ b lam θ x⟩ : ℂ)) ((volume J)⁻¹ • volume.restrict J)

theorem height_affine {f g : ℝ → ℝ} {a c : ℝ} (h : ∀ x, f x = a * g x + c) (b lam : ℝ) (V : ℤ → ℝ)
    (x : ℝ) : height f b lam V x = a * height g b lam V x := by
  have e : (fun j => incrementTerm f b lam V j x) = fun j => a * incrementTerm g b lam V j x := by
    funext j; simp only [incrementTerm, h]; ring
  unfold height; rw [e, tsum_mul_left]

theorem summable_polyTerm {ψ : ℝ → ℝ} {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) {lam : ℝ} (hl : 0 ≤ lam)
    (h1 : lam < 1) (b : ℝ) (θ : ℕ → ℝ) (x : ℝ) :
    Summable (fun n : ℕ => lam^n * ψ (θ n + b^n * x)) := by
  refine ((summable_geometric_of_lt_one hl h1).mul_left M).of_norm_bounded _ fun n => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hl, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg hl n)

/-- The series of the normalized profile is an affine image of the series of `ψ`. -/
theorem Prof.series_affine [PLProfile] {ψ : ℝ → ℝ} {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) {a c : ℝ}
    (ht : ∀ x, Prof.tent x = a * ψ x + c) {lam : ℝ} (hl : 0 ≤ lam) (h1 : lam < 1)
    (b : ℝ) (θ : ℕ → ℝ) (x : ℝ) :
    Prof.series b lam θ x = a * polySeries ψ b lam θ x + c * (1 - lam)⁻¹ := by
  have s1 := (summable_polyTerm hM hl h1 b θ x).mul_left a
  have s2 := (summable_geometric_of_lt_one hl h1).mul_left c
  have e : (fun j => Prof.term b lam θ j x) =
      fun j => a * (lam^j * ψ (θ j + b^j * x)) + c * lam^j := by
    funext j; simp only [Prof.term, ht, add_comm (b^j * x)]; ring
  unfold Prof.series polySeries
  rw [e, s1.tsum_add s2, tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hl h1]

/-- **(B1)** Without cancelling phases, every prescribed phase gives graph
dimension `D`, and on bounded inputs an exact dimensional natural measure. -/
theorem polygonal_sharp {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y)
    {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (nex : ¬ Exceptional ψ b lam)
    (θ : ℕ → ℝ) {J : Set ℝ} (hi : (interior J).Nonempty) :
    dimH (polyGraph ψ b lam θ J) = ENNReal.ofReal (2 + Real.log lam / Real.log b) ∧
      (Bornology.IsBounded J →
        ExactDimensional (polyGraphMeasure ψ b lam θ J) (2 + Real.log lam / Real.log b)) := by
  obtain ⟨I, a, c, a0, hfn⟩ := hψ.exists_PLProfile nonconst
  have ht : ∀ x, Prof.tent x = a * ψ x + c := hfn
  have b0 := zero_lt_one.trans hb
  have hl : 0 < lam := (inv_pos.2 b0).trans hs
  haveI : Prof.NoCancel b lam := ⟨fun V => by
    have nc : ¬ Cancelling ψ b lam V := fun h => nex ⟨V, h⟩
    unfold Cancelling at nc; push_neg at nc
    obtain ⟨t, ht'⟩ := nc
    exact ⟨t, by rw [height_affine ht]; exact mul_ne_zero a0.ne' ht'⟩⟩
  obtain ⟨M, hM⟩ := hψ.bounded
  set c' := c * (1 - lam)⁻¹
  let F := vertAff a c' a0.ne'
  have ser := Prof.series_affine hM ht hl.le h1 b θ
  -- graphs
  have gr : Prof.graph b lam θ J = F '' polyGraph ψ b lam θ J := by
    rw [Prof.graph, polyGraph, image_image]
    refine image_congr fun x _ => ?_
    rw [vertAff_apply, ser x]
  obtain ⟨hdim, hexact⟩ := Prof.sharp_graph_all hb hs h1 θ hi
  refine ⟨by rw [← dimH_image_vertAff a c' a0.ne', ← gr]; exact hdim, fun hJ => ?_⟩
  -- measures
  have gm : Prof.graphMap b lam θ = F ∘ fun x : ℝ => (⟨x, polySeries ψ b lam θ x⟩ : ℂ) := by
    funext x
    rw [Function.comp, vertAff_apply, Prof.graphMap, ser x]
  have pm : (fun x : ℝ => (⟨x, polySeries ψ b lam θ x⟩ : ℂ)) = F.symm ∘ Prof.graphMap b lam θ := by
    rw [gm, ← Function.comp_assoc, Homeomorph.symm_comp_self, Function.id_comp]
  have cpoly : Continuous fun x : ℝ => (⟨x, polySeries ψ b lam θ x⟩ : ℂ) := by
    rw [pm]; exact F.symm.continuous.comp (Prof.graphMap_continuous hl.le h1 b θ)
  have meq : polyGraphMeasure ψ b lam θ J = (Prof.graphMeasure b lam θ J).map F.symm := by
    rw [Prof.graphMeasure, Measure.map_map F.symm.continuous.measurable
      (Prof.graphMap_continuous hl.le h1 b θ).measurable, ← pm]
    rfl
  have fin : IsFiniteMeasure (Prof.graphMeasure b lam θ J) := by
    have vJ : volume J ≠ ⊤ := hJ.measure_lt_top.ne
    have v0 : volume J ≠ 0 :=
      ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
    refine ⟨?_⟩
    rw [Prof.graphMeasure, Measure.map_apply (Prof.graphMap_continuous hl.le h1 b θ).measurable
      MeasurableSet.univ, preimage_univ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel v0 vJ]
    exact ENNReal.one_lt_top
  have D0 : 0 < 2 + Real.log lam / Real.log b := by
    have lb := Real.log_pos hb
    have : -Real.log b < Real.log lam := by
      rw [← Real.log_inv]; exact Real.log_lt_log (inv_pos.mpr b0) hs
    have : -1 < Real.log lam / Real.log b := by
      rw [lt_div_iff₀ lb]; linarith
    linarith
  rw [meq]
  have L1 : (1:ℝ) ≤ (1 + |a|) * (1 + |a⁻¹|) := by nlinarith [abs_nonneg a, abs_nonneg a⁻¹]
  refine (hexact hJ).map_homeomorph D0 F.symm L1 (fun u v => ?_) (fun u v => ?_)
  · rw [vertAff_symm_eq]
    refine (dist_vertAff_le _ _ _ u v).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg a, abs_nonneg a⁻¹]) dist_nonneg
  · have h := dist_vertAff_le a c' a0.ne' (F.symm u) (F.symm v)
    rw [show vertAff a c' a0.ne' (F.symm u) = u from F.apply_symm_apply u,
      show vertAff a c' a0.ne' (F.symm v) = v from F.apply_symm_apply v] at h
    rw [dist_comm u v, dist_comm (F.symm u)] at h ⊢
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg a, abs_nonneg a⁻¹]) dist_nonneg

/-! ### Theorem B -/

/-- **Theorem B (the phase spectrum).** Let `ψ` be a nonconstant continuous
`1`-periodic profile with finitely many affine pieces per period.

* (B4) There is a finite list of rational pairs `(R, L) = (u/v, L)` with
  `R > 1` and `R⁻¹ < L < 1` such that, for `b > 1` and `b⁻¹ < λ < 1`, a
  cancelling two-sided phase exists exactly when `(bⁿ, λⁿ)` is a listed pair for
  some `n ≥ 1` (see `exceptional_pairs_effective` for the effective bounds).

For every `b > 1` and `b⁻¹ < λ < 1`, with `D = 2 + log λ / log b`:

* (B0) every graph over a set with nonempty interior has Hausdorff dimension
  in `[1, D]`;
* (B1) without cancelling phases every prescribed phase gives dimension `D`,
  and on bounded inputs the natural graph measure is exact dimensional of
  dimension `D`;
* (B2) a cancelling phase gives a periodic cancelling phase;
* (B3) a cancelling phase gives, for every `d ∈ [1, D]` and every finite set of
  prescribed coordinates, a phase extending them whose graph has dimension `d`
  over every interval with nonempty interior. -/
theorem theoremB {ψ : ℝ → ℝ} (hψ : Polygonal ψ) (nonconst : ∃ x y, ψ x ≠ ψ y) :
    (∃ S : Finset (ℕ × ℕ × ℝ),
      (∀ p ∈ S, 0 < p.2.1 ∧ p.2.1 < p.1 ∧ Nat.Coprime p.1 p.2.1 ∧ ((p.1:ℝ) / p.2.1)⁻¹ < p.2.2 ∧
        p.2.2 < 1 ∧ Exceptional ψ ((p.1:ℝ) / p.2.1) p.2.2) ∧
      ∀ b lam : ℝ, 1 < b → b⁻¹ < lam → lam < 1 →
        (Exceptional ψ b lam ↔ ∃ p ∈ S, ∃ n : ℕ, 0 < n ∧ b ^ n = (p.1:ℝ) / p.2.1 ∧ lam ^ n = p.2.2)) ∧
    ∀ b lam : ℝ, 1 < b → b⁻¹ < lam → lam < 1 →
      (∀ (θ : ℕ → ℝ) (J : Set ℝ), (interior J).Nonempty →
        1 ≤ dimH (polyGraph ψ b lam θ J) ∧
          dimH (polyGraph ψ b lam θ J) ≤ ENNReal.ofReal (2 + Real.log lam / Real.log b)) ∧
      (¬ Exceptional ψ b lam → ∀ (θ : ℕ → ℝ) (J : Set ℝ), (interior J).Nonempty →
        dimH (polyGraph ψ b lam θ J) = ENNReal.ofReal (2 + Real.log lam / Real.log b) ∧
        (Bornology.IsBounded J →
          ExactDimensional (polyGraphMeasure ψ b lam θ J) (2 + Real.log lam / Real.log b))) ∧
      (Exceptional ψ b lam →
        ∃ p : ℕ, 0 < p ∧ ∃ V : ℤ → ℝ, (∀ j, V (j + p) = V j) ∧ Cancelling ψ b lam V) ∧
      (Exceptional ψ b lam → ∀ d : ℝ, 1 ≤ d → d ≤ 2 + Real.log lam / Real.log b →
        ∀ (P : Finset ℕ) (θ0 : ℕ → ℝ), ∃ θ : ℕ → ℝ, (∀ m ∈ P, θ m = θ0 m) ∧
          ∀ J : Set ℝ, J.OrdConnected → (interior J).Nonempty →
            dimH (polyGraph ψ b lam θ J) = ENNReal.ofReal d) := by
  refine ⟨exceptional_pairs hψ nonconst, fun b lam hb hs h1 =>
    ⟨fun θ J hi => ?_, fun nex θ J hi => polygonal_sharp hψ nonconst hb hs h1 nex θ hi,
      periodic_cancelling hψ nonconst hb hs h1,
      fun ex d hd1 hdD P θ0 => phase_spectrum_of_exceptional hψ nonconst hb hs h1 ex hd1 hdD P θ0⟩⟩
  obtain ⟨K, hK⟩ := hψ.lipschitz
  exact ⟨one_le_polyGraph_dim ψ b lam θ hi, polyGraph_dim_le hψ.periodic hK hb hs.le h1 θ J⟩

end Takagi
