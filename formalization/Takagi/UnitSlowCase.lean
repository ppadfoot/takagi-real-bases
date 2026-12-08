import Takagi.LiftedColumns
import Takagi.DirectionAtMarks
import Takagi.HSupported
import Takagi.AlgebraicTheoremA

/-! # The unit slow case and Theorem A

Given a contracting conjugate `c` of the base (`0 < |c| < 1`, all phase
translations `Re(c^j w)` physical, no power of `c` rational), the lifted
observation `(X, Re D, Im D, Y)` has a marked CP limit with mean entropy one
bit and vanishing column deficits. At almost every mark the piece event
bounds give the projection upper bound at the realized slopes, and the
directions `(A, Re w, -Im w)` have a law with Fourier moments carried by the
support of the parameter image. The CP endgame then forces the height
dimension to be one. A unit constant coefficient always provides such a
root, which discharges the remaining case of Theorem A. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric Polynomial
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem depthCost_add_two (n : ℕ) : depthCost (n+1+1) = depthCost n + 2 * Real.log 2 := by
  simp only [depthCost, Real.log_pow, Real.log_inv]; push_cast; ring

/-- Normalized area on the unit disc. -/
def discLaw : Measure ℂ := (volume (ball (0:ℂ) 1))⁻¹ • volume.restrict (ball (0:ℂ) 1)

instance : IsProbabilityMeasure discLaw := by
  constructor
  have pos : volume (ball (0:ℂ) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have fin : volume (ball (0:ℂ) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [discLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
    ENNReal.inv_mul_cancel pos fin]

theorem discLaw_map_ne_zero {α : Type*} [MeasurableSpace α] (f : ℂ → α) (O : Set α) :
    (discLaw.map f) O ≠ 0 ↔ ((volume.restrict (ball (0:ℂ) 1)).map f) O ≠ 0 := by
  rw [discLaw, Measure.map_smul, Measure.smul_apply, smul_eq_mul]
  have pos : (volume (ball (0:ℂ) 1))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 measure_ball_lt_top.ne
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h h0; exact h ((mul_eq_zero.1 h0).resolve_left pos)

set_option maxHeartbeats 1600000 in
/-- **Height one along a contracting conjugate.** -/
theorem height_one_of_contracting_conjugate {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    {c : ℂ} (nz : c ≠ 0) (hc : ‖c‖ < 1) (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ))
    (phases : ∀ w : ℂ, conjTranslation c w ∈ orbitGroup b)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw b lam η := by
  let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
  let len (n : ℕ) := n*n-1
  let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
  let P := P₀.prod (gridShiftLaw 4)
  let M := (windowDepthLaw len).prod P
  let s (p : LiftedSource) := parentObservation b 0 p.1
  let o (p : LiftedSource) : Fin 4 → ℝ := fun i => unitRep (p.2 i)
  let u (p : LiftedSource) := liftedSample b lam c p.1
  let mark (p : LiftedSource) : LiftedMark := ((s p, o p), u p)
  let z := mark ∘ (Prod.snd : (ℕ → ℕ) × LiftedSource → _)
  obtain ⟨t,tp,t1,lower,rate0,rate⟩ := grid_external_event_rate hb hs h1 η stat erg 4
  obtain ⟨t',_,_,rate',k,Q,mk,mQ,lim,prop,mean,deficit⟩ := lifted_cp_column (c := c) hb hs h1 hc η stat erg
  obtain ⟨x,hx⟩ := (rate0.and rate').exists
  have eq : t=t' := tendsto_nhds_unique hx.1 hx.2
  subst t'
  letI := mQ
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable o := measurable_gridOrigin4
  have mu : Measurable u := (measurable_liftedSample hb hs h1 hc).comp measurable_fst
  have mm : Measurable mark := (ms.prodMk ma).prodMk mu
  have mz : Measurable z := mm.comp measurable_snd
  have marginal : M.map z = P.map mark := by
    change M.map (mark ∘ Prod.snd) = _; rw [← Measure.map_map mm measurable_snd]; simp [M]
  have good : MeasurableSet {p : ℝ × ℝ | 0≤p.1 ∧ p.1<p.2 ∧ p.2≤1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  letI : StandardBorelSpace PositiveInterval := good.standardBorel
  letI : StandardBorelSpace ParentObservation :=
    @StandardBorelSpace.prod (PhaseSpace × ℝ) _ PositiveInterval _
      (@StandardBorelSpace.prod PhaseSpace _ ℝ _ inferInstance inferInstance) inferInstance
  let μ := M.map z
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map mz.aemeasurable
  -- the centre phase of a mark has law η
  have center : MeasurePreserving (markCentre b) (P.map mark) (η : Measure PhaseSpace) := by
    let ν := (volume.restrict (Ico (0:ℝ) 1) : Measure ℝ)
    letI : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
    have fstP : MeasurePreserving (Prod.fst : LiftedSource → _) P P₀ := ⟨measurable_fst,by simp [P]⟩
    have H := (translated_phase_sampling b η stat ν).comp ((trajectory_phase_input η stat 0).comp fstP)
    exact ⟨measurable_markCentre b, by rw [Measure.map_map (measurable_markCentre b) mm]; exact H.map_eq⟩
  -- the projection upper bound at every parameter of the disc
  let Θ (p : LiftedMark × ℂ) := markDirection b lam c p.1 p.2
  have mΘ : Measurable Θ := measurable_markDirection hb hs
  let C (l : ℕ) := t * depthCost (l+1) + ((2*3+5 : ℕ) : ℝ)
  have upper : ∀ᵐ w ∂discLaw, ∀ l : ℕ, ∀ B : Set LiftedMark, MeasurableSet B →
      (∫ p in Prod.fst ⁻¹' B, hProjectedInformation l (Θ (p.1, w)) p.2.1 * depthCost l ∂μ ⊗ₘ Q) ≤
        μ.real B * C l := by
    have inball : ∀ᵐ w ∂discLaw, w ∈ ball (0:ℂ) 1 :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _
    filter_upwards [inball] with w hw l B hB
    have hw' : ‖w‖ ≤ 1 := by rw [mem_ball_zero_iff] at hw; exact hw.le
    exact lifted_event_bound hb hs h1 hc η stat t1 rate w hw' (phases w) hB mk lim l
  have all := h_marked_supported_slope_bound μ Q discLaw mΘ C upper
  -- the direction laws at almost every mark
  have dirs : ∀ᵐ q ∂μ, ∃ ω : Measure (HSpace 3), IsProbabilityMeasure ω ∧ VecFourierMoments ω ∧
      ∀ᵐ θ ∂ω, ∀ e ∈ 𝓝 θ, (discLaw.map (fun w => Θ (q, w))) e ≠ 0 := by
    change ∀ᵐ q ∂M.map z, _
    rw [marginal]
    have fd := center.quasiMeasurePreserving.ae (full_direction_law hb hs nz hc irr η stat.2)
    filter_upwards [fd, mark_direction_eq_full hb hs h1 hc η stat phases] with q hq he
    obtain ⟨ω, prob, fm, carried⟩ := hq
    refine ⟨ω, prob, fm, carried.mono fun θ hθ e he' => ?_⟩
    rw [discLaw_map_ne_zero]
    have same : (volume.restrict (ball (0:ℂ) 1)).map (fun w => Θ (q, w)) =
        (volume.restrict (ball (0:ℂ) 1)).map (fullDirection b lam c (markCentre b q)) := Measure.map_congr he
    rw [same]; exact hθ e he'
  -- realized slices from the column deficits
  have mixture : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ m,
      ∫ p, hColumnSliceDeficit t m l p ∂(μ ⊗ₘ Q).snd ≤ ε := by
    intro ε hε
    filter_upwards [deficit ε hε] with l hl m
    exact (integral_map measurable_snd.aemeasurable
      (measurable_hColumnSliceDeficit t m l).aestronglyMeasurable).trans_le (hl m)
  have cp : ∀ᵐ q ∂μ, DyadicCP (Q q) ∧ _ := prop
  have localZero := h_ae_mark_realized μ Q tp.le
    (h_realized_of_column_deficit μ Q (cp.mono fun _ h => h.1) tp.le mixture)
  obtain ⟨x, ⟨⟨⟨gx, dx⟩, directions⟩, hx⟩, mx⟩ :=
    d_exists_mark_one_bit μ Q (((cp.and localZero).and dirs).and all) mean
  obtain ⟨ω, prob, fm, carried⟩ := directions
  letI := prob
  have estimate : ∀ᵐ θ ∂ω, ∃ K : ℝ, ∀ n, hMarkProjectionScore n θ (Q x) ≤ t * depthCost n + K := by
    filter_upwards [carried] with θ hθ
    refine ⟨2 * t * Real.log 2 + ((2*3+5 : ℕ) : ℝ), fun n => (hx θ hθ n).trans_eq ?_⟩
    simp only [C, depthCost_add_two]; ring
  have one := h_height_one_at_supported_mark (Q x) gx.1 tp t1 dx mx ω fm estimate
  rw [one] at lower
  exact lower

private theorem norm_product_ge_one' (s : Multiset ℂ) (h : ∀ z ∈ s, 1 ≤ ‖z‖) :
    1 ≤ ‖(s.map Neg.neg).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_neg]
    exact one_le_mul_of_one_le_of_one_le (h z (Multiset.mem_cons_self ..))
      (ih fun k hk => h k (Multiset.mem_cons_of_mem hk))

/-- A unit constant coefficient gives a contracting root. -/
theorem contracting_root_of_unit {b : ℝ} (hb : 1 < b) (P : ℤ[X])
    (hP : P ≠ 0) (hr : aeval b P = 0) (hu : IsUnit (P.coeff 0)) :
    ∃ c : ℂ, 0 < ‖c‖ ∧ ‖c‖ < 1 ∧ aeval c P = 0 := by
  classical
  let R := P.map (algebraMap ℤ ℂ)
  have inj := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hn : R ≠ 0 := fun h =>
    hP ((Polynomial.map_injective _ inj).eq_iff.mp (h.trans (Polynomial.map_zero _).symm))
  have C : aeval (b:ℂ) P = 0 := by
    have H := aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) b P
    change aeval (b:ℂ) P = ((aeval b P:ℝ):ℂ) at H
    simpa [hr] using H
  have rb : (b:ℂ) ∈ R.roots :=
    (mem_roots hn).mpr (by simpa only [R,IsRoot,eval_map_algebraMap] using C)
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem rb
  have hzero : R.eval 0 = (P.coeff 0:ℂ) := by
    rw [← coeff_zero_eq_eval_zero]; exact coeff_map _ _
  have habs : ‖R.eval 0‖ = 1 := by
    rw [hzero,Complex.norm_intCast,← Int.cast_abs,Int.isUnit_iff_abs_eq.mp hu,Int.cast_one]
  have lc : R.leadingCoeff = (P.leadingCoeff:ℂ) := leadingCoeff_map' inj _
  have ao : 1 ≤ ‖R.leadingCoeff‖ := by
    rw [lc,Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |P.leadingCoeff| by
      have := abs_pos.mpr (leadingCoeff_ne_zero.mpr hP); omega)
  have pc := congrArg (fun z : ℂ => ‖z‖)
    (eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits_codomain R) (0:ℂ))
  simp only [habs,hs,Multiset.map_cons,Multiset.prod_cons,zero_sub,norm_mul,norm_neg,
    Complex.norm_real,Real.norm_of_nonneg (zero_lt_one.trans hb).le] at pc
  obtain ⟨c,hc,small⟩ : ∃ c ∈ s, ‖c‖ < 1 := by
    by_contra! no
    have ge := norm_product_ge_one' s no
    change 1 = ‖R.leadingCoeff‖ * (b * ‖(s.map Neg.neg).prod‖) at pc
    nlinarith [mul_le_mul_of_nonneg_left ge (zero_lt_one.trans hb).le,
      mul_le_mul_of_nonneg_right ao (mul_nonneg (zero_lt_one.trans hb).le (norm_nonneg (s.map Neg.neg).prod))]
  have isroot := isRoot_of_mem_roots (show c ∈ R.roots from hs ▸ Multiset.mem_cons_of_mem hc)
  have nz : c ≠ 0 := by
    rintro rfl
    change R.eval 0 = 0 at isroot
    simp [isroot] at habs
  exact ⟨c,norm_pos_iff.mpr nz,small,by simpa only [R,IsRoot,eval_map_algebraMap] using isroot⟩

/-- **The unit slow case.** -/
theorem unitSlow_height_one {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∀ P : ℤ[X], P.IsPrimitive → Irreducible (P.map (algebraMap ℤ ℚ)) → aeval b P = 0 →
      (P.coeff 0).natAbs = 1 → (∀ c : ℂ, aeval c P = 0 → 1 ≤ b*(lam*‖c‖)) → UnitSlowHeightOne b lam := by
  intro P prim irr root one _ η stat erg
  have unit : IsUnit (P.coeff 0) := Int.isUnit_iff_natAbs_eq.2 one
  obtain ⟨c, cpos, small, cr⟩ := contracting_root_of_unit hb P prim.ne_zero root unit
  have phases (w : ℂ) : conjTranslation c w ∈ orbitGroup b := by
    have e : conjTranslation c w = fun j : ℤ => (((w*c^j).re:ℝ):PhaseCircle) := by
      funext j; simp [conjTranslation, mul_comm]
    rw [e]; exact conjugate_phases_of_root irr root cr w
  exact height_one_of_contracting_conjugate hb hs h1 (norm_pos_iff.1 cpos) small
    (root_powers_not_rational hb irr root cr small) phases η stat erg

/-- **Theorem A.** For every base `b > 1`, amplitude `0 < λ < 1`, phase
sequence and interval with nonempty interior, the graph has Hausdorff
dimension `max 1 (2 + log λ / log b)`, and on bounded intervals the graph
measure is exact dimensional with this dimension. -/
theorem theoremA {b lam : ℝ} (hb : 1<b) (hl : 0<lam) (h1 : lam<1)
    (θ : ℕ → ℝ) {I : Set ℝ} (hc : I.OrdConnected) (hi : (interior I).Nonempty) :
    dimH (graph b lam θ I) = ENNReal.ofReal (max 1 (2+Real.log lam/Real.log b)) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure b lam θ I) (max 1 (2+Real.log lam/Real.log b))) :=
  theoremA_of_unitSlow hb hl h1 (fun hs => unitSlow_height_one hb hs h1) θ hc hi

end Takagi
