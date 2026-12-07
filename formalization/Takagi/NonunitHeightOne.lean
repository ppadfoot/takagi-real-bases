import Takagi.NonunitDirections
import Takagi.SupportedPerturbation

/-! # Theorem A at algebraic bases with a non-unit constant coefficient

If the primitive minimal relation `P` of `b` has `|P(0)| ≥ 2`, the physical
phases vanishing at nonnegative times form an infinite compact group. Its digit
phases perturb only the past, so the two-sided heights differ by an exactly
linear function near almost every point. The slope-controlled digit phases give
direction laws with Fourier moments in the essential support of these slopes.
Hence every ergodic stationary law has height dimension one, and Theorem A
holds at every such base, in particular at every rational base `b > 1`.
No external theorem is assumed. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric Polynomial
open scoped ENNReal Topology

/-- Past perturbations change the height linearly on a common neighbourhood. -/
theorem pastPert_height_on_piece {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (V W : ℤ → ℝ) (fut : ∀ n : ℕ, W n = V n) (t : ℝ)
    (clearV : ∀ n : ℕ, ⌊2*(V (Int.negSucc n)+b^(Int.negSucc n)*t)⌋=⌊2*V (Int.negSucc n)⌋)
    (clearW : ∀ n : ℕ, ⌊2*(W (Int.negSucc n)+b^(Int.negSucc n)*t)⌋=⌊2*W (Int.negSucc n)⌋) :
    height tent b lam W t-height tent b lam V t =
      (pastSlopeValue (b*lam)⁻¹ W-pastSlopeValue (b*lam)⁻¹ V)*t := by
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
  let f (U : ℤ → ℝ) (n : ℕ) := q^(n+1)*tentSlope (U (Int.negSucc n))
  have summ (U : ℤ → ℝ) : Summable (f U) := ((summable_geometric_of_lt_one q0.le hq).mul_right q).of_norm_bounded _
    (fun n => by simp [f,tentSlope,norm_mul,norm_zpow,pow_succ,Real.norm_of_nonneg (pow_nonneg q0.le _),Real.norm_of_nonneg q0.le])
  have negterm (n : ℕ) : d (Int.negSucc n) = (f W n-f V n)*t := by
    let j := Int.negSucc n
    have coeff : lam^j*b^j=q^(n+1) := by simp [j,zpow_negSucc,q,mul_pow,inv_pow,mul_comm]
    change lam^j*(tent (W j+b^j*t)-tent (W j))-lam^j*(tent (V j+b^j*t)-tent (V j))=_
    rw [tent_increment_on_piece _ _ (clearW n),tent_increment_on_piece _ _ (clearV n)]
    simp only [add_sub_cancel_left,f,←coeff]
    change _ = (lam^j*b^j*tentSlope (W j)-lam^j*b^j*tentSlope (V j))*t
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
        (pastSlopeOf (b*lam)⁻¹ (V+w) - pastSlopeOf (b*lam)⁻¹ V) 0 := by
  have mp : MeasurePreserving (fun z : PhaseSpace => z+w) (η : Measure PhaseSpace) η := stat.2 ⟨w,hw⟩
  filter_upwards [stationary_past_avoids_knots hb η stat.2,
    mp.quasiMeasurePreserving.ae (stationary_past_avoids_knots hb η stat.2)] with V hV hW
  obtain ⟨d,dp,cV⟩ := hV
  obtain ⟨e,ep,cW⟩ := hW
  let A := pastSlopeOf (b*lam)⁻¹ (V+w) - pastSlopeOf (b*lam)⁻¹ V
  have lin : ∀ t, |t| < min d e →
      torusHeight b lam (V+w) t-torusHeight b lam V t = A * t := by
    intro t ht
    rw [torusHeight_eq_lift, torusHeight_eq_lift]
    apply pastPert_height_on_piece hb hs h1 _ _ (fun n => by simp [fut n]) t
      (fun n => cV t (ht.trans_le (min_le_left _ _)) n) (fun n => cW t (ht.trans_le (min_le_right _ _)) n)
  have near : (fun h => torusHeight b lam (V+w) h-torusHeight b lam V h) =ᶠ[𝓝 0] (fun h => A * h) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min dp ep)] with t ht
    rw [mem_ball, Real.dist_eq, sub_zero] at ht
    exact lin t ht
  have H : HasDerivAt (fun h : ℝ => A * h) A 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul A
  exact H.congr_of_eventuallyEq near

theorem measurable_pastSlopeOf {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) : Measurable (pastSlopeOf q) := by
  have mt : Measurable tentSlope := (measurable_of_countable (f := fun j : ℤ => (-1:ℝ)^j)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have series : Measurable (pastSlopeValue q) := by
    let f (j : ℕ) (U : ℤ → ℝ) := q^(j+1)*tentSlope (U (Int.negSucc j))
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ)) (f := fun J U => ∑ j ∈ J, f j U)
    · intro J; exact Finset.measurable_sum J (fun j _ => measurable_const.mul (mt.comp (measurable_pi_apply (Int.negSucc j))))
    · apply tendsto_pi_nhds.2; intro U
      have S : Summable (fun j : ℕ => q^(j+1)) := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one q0 q1)
      exact (Summable.of_norm_bounded (f := fun j => f j U) _ S (fun j => by simp [f,tentSlope,norm_mul,Real.norm_of_nonneg (pow_nonneg q0 _),norm_zpow])).hasSum
  exact series.comp (measurable_pi_lambda _ fun j => measurePreserving_phaseLift.measurable.comp (measurable_pi_apply j))

theorem measurable_digitPhase (P : ℤ[X]) {K : ℕ} [NeZero K] : Measurable (digitPhase P (K := K)) := by
  apply measurable_pi_lambda; intro j
  rcases j with n | n
  · exact measurable_const
  · -- the lift depends only on a finite prefix
    let m := n+1
    let ext (v : Fin m → Fin K) : ℕ → Fin K := fun k => if h : k < m then v ⟨k,h⟩ else 0
    let F (v : Fin m → Fin K) : PhaseCircle := (relationLift P (fun k _ => (((ext v) k : ℕ) : ℤ)) m : PhaseCircle)
    have eq : (fun u : ℕ → Fin K => digitPhase P u (Int.negSucc n)) = F ∘ (fun u i => u i) := by
      funext u
      simp only [digitPhase, relationPhase, Function.comp, F]
      congr 1
      apply relationLift_congr P (n := m) _ m le_rfl
      intro k hk _
      simp [ext, hk]
    rw [eq]
    exact (measurable_of_countable F).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)

theorem isClosed_essSupport (ν : Measure ℝ) : IsClosed {a : ℝ | ∀ s ∈ 𝓝 a, ν s ≠ 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  simp only [mem_compl_iff, mem_setOf_eq, not_forall, not_not] at ha
  obtain ⟨s, hs, zero⟩ := ha
  filter_upwards [interior_mem_nhds.2 hs] with x hx
  simp only [mem_compl_iff, mem_setOf_eq, not_forall, not_not]
  exact ⟨s, mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset, zero⟩

set_option maxHeartbeats 800000 in
/-- Every ergodic stationary law has height dimension one at a base whose
primitive minimal relation has a constant coefficient of modulus at least two. -/
theorem nonunit_ergodic_height_one {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    {P : ℤ[X]} (prim : P.IsPrimitive) (irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (root : aeval b P = 0) (hK : 2 ≤ (P.coeff 0).natAbs)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw b lam η ∧
      ∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs h1 V) 1 := by
  set K := (P.coeff 0).natAbs
  haveI : NeZero K := ⟨by omega⟩
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  set q := (b*lam)⁻¹
  have q0 : 0<q := inv_pos.mpr (mul_pos b0 l0)
  have q1 : q<1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  have p0 : P.coeff 0 ≠ 0 := by intro h; simp [K, h] at hK
  obtain ⟨L, hL⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and (eventually_gt_atTop 0) |>.exists
  have phys (u : ℕ → Fin K) : digitPhase P u ∈ orbitGroup b :=
    relations_mem_orbitGroup b0.ne' prim irr root (relationPhase_relation P p0 _)
  let A (p : PhaseSpace × (ℕ → Fin K)) := pastSlopeOf q (p.1 + digitPhase P p.2) - pastSlopeOf q p.1
  have mZ := measurable_pastSlopeOf q0.le q1
  have mA : Measurable A :=
    (mZ.comp (measurable_fst.add ((measurable_digitPhase P).comp measurable_snd))).sub (mZ.comp measurable_fst)
  apply height_one_of_supported_perturbations hb hs h1 η stat erg (digitLaw K) (digitPhase P) phys mA
  · apply Eventually.of_forall; intro u
    exact pastPert_derivative hb hs h1 η stat (phys u) (fun n => rfl)
  · apply Eventually.of_forall; intro V
    let C := q / (1 - q) - pastSlopeOf q V
    let g (e : FlipAddress) := C + q * (signedDigitCode (q^L) (fun _ => 1) e -
      signedDigitCode (q^L) (fun _ => 1) (fun _ => 0))
    have unit (n : ℕ) : |(fun _ : ℕ => (1:ℝ)) n| = 1 := by simp
    have sp := pow_lt_one₀ q0.le q1 hL.2.ne'
    have mg : Measurable g := (continuous_const.add (continuous_const.mul
      ((continuous_signedDigitCode (pow_nonneg q0.le _) sp unit).sub continuous_const))).measurable
    refine ⟨flipLaw.map g, isProbabilityMeasure_map mg.aemeasurable,
      fourierMoments_signedCode q0 q1 hL.2 hL.1 C, ?_⟩
    have value (e : FlipAddress) : g e = A (V, signedDigits P hK V L e) := by
      simp only [A, digitPhase_signedDigits, signed_slope_code q0 q1 hL.2 P hK V e, g, C]; ring
    have mAV : Measurable (fun u : ℕ → Fin K => pastSlopeOf q (V + digitPhase P u)) :=
      mZ.comp (measurable_const.add (measurable_digitPhase P))
    rw [ae_map_iff mg.aemeasurable (isClosed_essSupport _).measurableSet]
    apply Eventually.of_forall; intro e
    rw [value]
    exact digit_slope_support q0 q1 P V mAV (signedDigits P hK V L e) (pastSlopeOf q V)

/-- Stationary height one at a non-unit algebraic base. -/
theorem nonunit_stationary_height_one {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    {P : ℤ[X]} (prim : P.IsPrimitive) (irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (root : aeval b P = 0) (hK : 2 ≤ (P.coeff 0).natAbs) : StationaryHeightOne b lam univ := fun μ hμ =>
  height_lower_of_ergodic_laws hb hs h1 isClosed_univ
    (fun ν hν erg => (nonunit_ergodic_height_one hb hs h1 prim irr root hK ν hν.1 erg).1) μ hμ

/-- Theorem A at a base whose primitive minimal relation has `|P(0)| ≥ 2`,
for every supercritical amplitude and every prescribed phase. -/
theorem nonunit_graph {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    {P : ℤ[X]} (prim : P.IsPrimitive) (irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (root : aeval b P = 0) (hK : 2 ≤ (P.coeff 0).natAbs)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph b lam p I)=ENNReal.ofReal (2+Real.log lam/Real.log b) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure b lam p I) (2+Real.log lam/Real.log b)) := by
  have est := nonunit_stationary_height_one hb hs hl prim irr root hK
  let V (j : ℤ) := p j.toNat
  have inc : (fun j => (V j : PhaseCircle)) ∈ (univ : Set PhaseSpace) := mem_univ _
  have sh : MapsTo phaseShift univ univ := mapsTo_univ _ _
  have tr (w : orbitGroup b) : MapsTo (fun z : PhaseSpace => z+w.val) univ univ := mapsTo_univ _ _
  constructor
  · simpa only [V,Int.toNat_natCast] using prescribed_phase_graph_dimension hb hs hl isClosed_univ sh tr est inc hi
  · intro hI
    simpa only [V,Int.toNat_natCast] using (sharp_graph_of_stationary_height hb hs hl isClosed_univ sh tr est inc hi hI).2

/-- Theorem A at every rational base `b > 1`, for every supercritical amplitude
and every prescribed phase. -/
theorem rational_graph (r : ℚ) (hb : 1 < (r:ℝ)) {lam : ℝ} (hs : (r:ℝ)⁻¹<lam) (hl : lam<1)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph r lam p I)=ENNReal.ofReal (2+Real.log lam/Real.log r) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure r lam p I) (2+Real.log lam/Real.log r)) := by
  let P : ℤ[X] := C (r.den : ℤ) * X - C r.num
  have den0 : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  have deg : P.natDegree = 1 := by
    simp only [P]; compute_degree!
  have c0 : P.coeff 0 = -r.num := by simp [P]
  have c1 : P.coeff 1 = r.den := by
    rw [show P.coeff 1 = (C (r.den:ℤ) * X).coeff 1 - (C r.num).coeff 1 from coeff_sub _ _ _, coeff_C_mul_X, coeff_C]
    simp
  have prim : P.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro a ha
    have h0 : a ∣ r.num := by
      have := (C_dvd_iff_dvd_coeff a P).1 ha 0; rw [c0] at this; exact (dvd_neg).1 this
    have h1 : a ∣ (r.den : ℤ) := by
      have := (C_dvd_iff_dvd_coeff a P).1 ha 1; rwa [c1] at this
    have cop := r.reduced
    have : a ∣ ((Int.gcd r.num r.den : ℕ) : ℤ) := Int.dvd_coe_gcd h0 h1
    have g : Int.gcd r.num r.den = 1 := by rw [Int.gcd_eq_natAbs, Int.natAbs_ofNat]; exact cop
    rw [g] at this
    exact isUnit_of_dvd_one (by simpa using this)
  have irr : Irreducible (P.map (algebraMap ℤ ℚ)) := by
    apply Polynomial.irreducible_of_degree_eq_one
    rw [degree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℚ)), degree_eq_natDegree, deg]
    · rfl
    · intro h; rw [h] at deg; simp at deg
  have rr : (r:ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
  have denr : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have root : aeval (r:ℝ) P = 0 := by
    simp only [P, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    rw [rr]; field_simp
  have hK : 2 ≤ (P.coeff 0).natAbs := by
    rw [c0, Int.natAbs_neg]
    have : (r.den:ℝ) < r.num := by
      have := hb; rw [rr, lt_div_iff₀ denr, one_mul] at this; exact this
    have h2 : (r.den : ℤ) < r.num := by exact_mod_cast this
    have h3 : (1:ℤ) ≤ r.den := by exact_mod_cast r.den_pos
    omega
  exact nonunit_graph hb hs hl prim irr root hK p hi

/-- The classical integer bases. -/
theorem integer_graph (n : ℕ) (hn : 2 ≤ n) {lam : ℝ} (hs : (n:ℝ)⁻¹<lam) (hl : lam<1)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph n lam p I)=ENNReal.ofReal (2+Real.log lam/Real.log n) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure n lam p I) (2+Real.log lam/Real.log n)) := by
  have hb : (1:ℝ) < ((n:ℚ):ℝ) := by push_cast; exact_mod_cast hn
  have H := rational_graph (n:ℚ) hb (by push_cast; exact hs) hl p hi
  push_cast at H; exact H

end Takagi
