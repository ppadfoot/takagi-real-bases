import Takagi.ComplexConjugateHeightOne
import Takagi.SlicePieceHeight

/-! # Theorem A: assembly over all bases

Every base `b > 1` is transcendental, or a root of a primitive integral
polynomial `P`, irreducible over the rationals. If `|P(0)| ≥ 2` the past
resampling argument applies. If `|P(0)| = 1` some root of `P` lies strictly
inside the unit disc, and every root yields physical conjugate translations.
When a root `c` satisfies `b λ |c| < 1` the conjugate argument applies. The
remaining amplitudes at unit constant coefficient are isolated as an explicit
hypothesis `UnitSlowHeightOne`. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Polynomial
open scoped ENNReal Topology

theorem exists_irreducible_factor_at_root {b : ℝ} (S : ℤ[X]) (hS : S ≠ 0) (root : aeval b S = 0) :
    ∃ P : ℤ[X], Irreducible P ∧ P ∣ S ∧ aeval b P = 0 := by
  let A (s : ℤ[X]) := s ≠ 0 → aeval b s = 0 →
    ∃ P : ℤ[X], Irreducible P ∧ P ∣ s ∧ aeval b P = 0
  have H : A S := by
    apply WfDvdMonoid.induction_on_irreducible (motive := A)
    · intro h; exact (h rfl).elim
    · intro u hu _ hz; exact ((hu.map (aeval b)).ne_zero hz).elim
    · intro q p hq hp ih _ hz
      rcases mul_eq_zero.mp ((map_mul (aeval b) p q).symm.trans hz) with h | h
      · exact ⟨p,hp,dvd_mul_right _ _,h⟩
      · obtain ⟨f,hf,hd,hr⟩ := ih hq h
        exact ⟨f,hf,hd.trans (dvd_mul_left _ _),hr⟩
  exact H hS root

/-- The primitive minimal relation of an algebraic real number. -/
theorem exists_minimal_relation {b : ℝ} (alg : ¬ Transcendental ℤ b) :
    ∃ P : ℤ[X], P.IsPrimitive ∧ Irreducible (P.map (algebraMap ℤ ℚ)) ∧ aeval b P = 0 := by
  obtain ⟨S, hS, root⟩ := not_not.1 alg
  obtain ⟨P, hi, _, hr⟩ := exists_irreducible_factor_at_root S hS root
  have deg : P.natDegree ≠ 0 := by
    intro h
    have e := eq_C_of_natDegree_eq_zero h
    have eq : aeval b (C (P.coeff 0)) = 0 := e ▸ hr
    rw [aeval_C] at eq
    have c0 : P.coeff 0 = 0 := (map_eq_zero_iff _ (RingHom.injective_int _)).1 eq
    exact hi.ne_zero (by rw [e, c0, map_zero])
  have prim := hi.isPrimitive deg
  exact ⟨P, prim, prim.irreducible_iff_irreducible_map_fraction_map.mp hi, hr⟩

theorem minimal_relation_coeff_zero {b : ℝ} (hb : b ≠ 0) {P : ℤ[X]}
    (irr : Irreducible (P.map (algebraMap ℤ ℚ))) (root : aeval b P = 0) : P.coeff 0 ≠ 0 := by
  intro z
  have dvd : (X : ℤ[X]) ∣ P := X_dvd_iff.2 z
  obtain ⟨Q, hQ⟩ := dvd
  have hmap : P.map (algebraMap ℤ ℚ) = X * Q.map (algebraMap ℤ ℚ) := by rw [hQ, Polynomial.map_mul, map_X]
  rcases irr.isUnit_or_isUnit hmap with h | h
  · exact not_isUnit_X h
  · -- then P is a unit multiple of X, so its only root is zero
    obtain ⟨u, hu⟩ := Polynomial.isUnit_iff.1 h
    have e : aeval b (P.map (algebraMap ℤ ℚ)) = 0 := (aeval_map_algebraMap ℚ b P).trans root
    rw [hmap, ← hu.2, map_mul, aeval_X, aeval_C] at e
    rcases mul_eq_zero.1 e with h' | h'
    · exact hb h'
    · exact hu.1.ne_zero ((map_eq_zero_iff _ (algebraMap ℚ ℝ).injective).1 h')

/-- Every root of the minimal relation gives physical conjugate translations. -/
theorem conjugate_phases_of_root {b : ℝ} {P : ℤ[X]} (irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (br : aeval b P = 0) {c : ℂ} (cr : aeval c P = 0) :
    ∀ z : ℂ, (fun j : ℤ => (((z*c^j).re:ℝ):PhaseCircle)) ∈ orbitGroup b := by
  let f := P.map (algebraMap ℤ ℚ)
  letI : Fact (Irreducible f) := ⟨irr⟩
  have r : f.eval₂ (algebraMap ℚ ℝ) b = 0 := (aeval_map_algebraMap ℚ b P).trans br
  have s : f.eval₂ (algebraMap ℚ ℂ) c = 0 := (aeval_map_algebraMap ℚ c P).trans cr
  let σ := AdjoinRoot.lift (algebraMap ℚ ℝ) b r
  let τ := AdjoinRoot.lift (algebraMap ℚ ℂ) c s
  intro z
  have H := conjugate_phase_mem σ τ (AdjoinRoot.root f) z
  simpa only [σ,τ,AdjoinRoot.lift_root] using H

/-- A root of modulus less than one of the minimal relation of `b > 1` has no
rational positive power. -/
theorem root_powers_not_rational {b : ℝ} (hb : 1 < b) {P : ℤ[X]}
    (irr : Irreducible (P.map (algebraMap ℤ ℚ))) (br : aeval b P = 0) {c : ℂ} (cr : aeval c P = 0)
    (hc : ‖c‖ < 1) : ∀ n : ℕ, 0 < n → ∀ r : ℚ, c^n ≠ (r:ℂ) := by
  intro n hn r eq
  let i := algebraMap ℤ ℚ
  have pc : aeval c (P.map i) = 0 := (aeval_map_algebraMap ℚ c P).trans cr
  have ha : IsAlgebraic ℚ c := ⟨P.map i, irr.ne_zero, pc⟩
  have d : P.map i ∣ minpoly ℚ c :=
    (minpoly.irreducible ha.isIntegral).dvd_symm irr (minpoly.dvd ℚ c pc)
  have root : aeval c (X ^ n - Polynomial.C r : ℚ[X]) = 0 := by simp [eq]
  have d2 : P.map i ∣ (X ^ n - Polynomial.C r : ℚ[X]) := d.trans (minpoly.dvd ℚ c root)
  have pb : aeval b (P.map i) = 0 := (aeval_map_algebraMap ℚ b P).trans br
  obtain ⟨g, hg⟩ := d2
  have eb : aeval b (X ^ n - Polynomial.C r : ℚ[X]) = 0 := by rw [hg, map_mul, pb, zero_mul]
  simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, sub_eq_zero] at eb
  have big : 1 < b ^ n := one_lt_pow₀ hb hn.ne'
  have small : ‖c ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg c) hc hn.ne'
  have nr : ‖(r:ℂ)‖ = |(r:ℝ)| := by rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [eq, nr, ← eb, abs_of_pos (pow_pos (zero_lt_one.trans hb) n)] at small
  linarith

set_option maxHeartbeats 800000 in
/-- Height one along any fast root of the minimal relation. -/
theorem fastRoot_ergodic_height_one {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    {P : ℤ[X]} (irr : Irreducible (P.map (algebraMap ℤ ℚ))) (br : aeval b P = 0)
    {c : ℂ} (cr : aeval c P = 0) (c0 : c ≠ 0) (fast : b*(lam*‖c‖) < 1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw b lam η := by
  have b0 := zero_lt_one.trans hb
  have lp := (inv_pos.mpr b0).trans hs
  have bl : 1 < b * lam := (inv_lt_iff_one_lt_mul₀' b0).1 hs
  have hc : ‖c‖ < 1 := by
    by_contra big; push_neg at big
    have : b * lam ≤ b * (lam * ‖c‖) := by nlinarith [mul_pos b0 lp]
    linarith
  exact (complexConj_ergodic_height_one ⟨hb, c0, hc, fast, conjugate_phases_of_root irr br cr,
    root_powers_not_rational hb irr br cr hc⟩ hs h1 η stat erg).1

/-- The remaining case: a unit constant coefficient and every root of the
minimal relation slow at the amplitude. -/
def UnitSlowHeightOne (b lam : ℝ) : Prop :=
  ∀ η ∈ stationaryLaws b, Ergodic phaseShift (η : Measure PhaseSpace) → HeightOneForLaw b lam η

/-- Height one for every ergodic stationary law at every supercritical pair,
given the unit slow case. -/
theorem ergodic_height_one_of_unitSlow {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (slow : ∀ P : ℤ[X], P.IsPrimitive → Irreducible (P.map (algebraMap ℤ ℚ)) → aeval b P = 0 →
      (P.coeff 0).natAbs = 1 → (∀ c : ℂ, aeval c P = 0 → 1 ≤ b*(lam*‖c‖)) → UnitSlowHeightOne b lam)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw b lam η := by
  have b0 := zero_lt_one.trans hb
  by_cases tr : Transcendental ℤ b
  · have top := transcendental_orbitGroup_eq_top b0.ne' tr
    have H := (full_torus_stationary_height_one_fourier hb hs h1 top).1
    have supp : ∀ᵐ z ∂(η : Measure PhaseSpace), z ∈ orbitGroup b :=
      Eventually.of_forall (fun z => by rw [top]; trivial)
    rw [physicalHaar_unique b η supp stat.2]; exact H
  obtain ⟨P, prim, irr, root⟩ := exists_minimal_relation tr
  have p0 := minimal_relation_coeff_zero b0.ne' irr root
  by_cases two : 2 ≤ (P.coeff 0).natAbs
  · exact (nonunit_ergodic_height_one hb hs h1 prim irr root two η stat erg).1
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
    exact fastRoot_ergodic_height_one hb hs h1 irr root cr c0 fast η stat erg
  · push_neg at fastRoot
    exact slow P prim irr root one fastRoot η stat erg

/-- Theorem A for every base and amplitude, given the unit slow case. -/
theorem theoremA_of_unitSlow {b lam : ℝ} (hb : 1<b) (hl : 0<lam) (h1 : lam<1)
    (slow : b⁻¹<lam → ∀ P : ℤ[X], P.IsPrimitive → Irreducible (P.map (algebraMap ℤ ℚ)) → aeval b P = 0 →
      (P.coeff 0).natAbs = 1 → (∀ c : ℂ, aeval c P = 0 → 1 ≤ b*(lam*‖c‖)) → UnitSlowHeightOne b lam)
    (θ : ℕ → ℝ) {I : Set ℝ} (hc : I.OrdConnected) (hi : (interior I).Nonempty) :
    dimH (graph b lam θ I) = ENNReal.ofReal (max 1 (2+Real.log lam/Real.log b)) ∧
      (Bornology.IsBounded I → ExactDimensional (graphMeasure b lam θ I) (max 1 (2+Real.log lam/Real.log b))) := by
  have b0 := zero_lt_one.trans hb
  have lb : 0 < Real.log b := Real.log_pos hb
  by_cases sub : lam ≤ b⁻¹
  · have m : max 1 (2+Real.log lam/Real.log b) = 1 := by
      apply max_eq_left
      have : Real.log lam ≤ -Real.log b := by
        rw [← Real.log_inv]; exact Real.log_le_log hl sub
      have : Real.log lam / Real.log b ≤ -1 := by
        rw [div_le_iff₀ lb]; linarith
      linarith
    rw [m, ENNReal.ofReal_one]
    exact ⟨graph_dim_eq_one hb hl sub θ hi, fun hI => graphMeasure_exact_one hb hl sub θ hc hi hI⟩
  push_neg at sub
  have m : max 1 (2+Real.log lam/Real.log b) = 2+Real.log lam/Real.log b := by
    apply max_eq_right
    have : -Real.log b < Real.log lam := by
      rw [← Real.log_inv]; exact Real.log_lt_log (inv_pos.mpr b0) sub
    have : -1 < Real.log lam / Real.log b := by
      rw [lt_div_iff₀ lb]; linarith
    linarith
  rw [m]
  have est : StationaryHeightOne b lam univ := fun μ hμ =>
    height_lower_of_ergodic_laws hb sub h1 isClosed_univ
      (fun ν hν erg => ergodic_height_one_of_unitSlow hb sub h1 (slow sub) ν hν.1 erg) μ hμ
  let V (j : ℤ) := θ j.toNat
  have inc : (fun j => (V j : PhaseCircle)) ∈ (univ : Set PhaseSpace) := mem_univ _
  have sh : MapsTo phaseShift univ univ := mapsTo_univ _ _
  have tr (w : orbitGroup b) : MapsTo (fun z : PhaseSpace => z+w.val) univ univ := mapsTo_univ _ _
  constructor
  · simpa only [V,Int.toNat_natCast] using prescribed_phase_graph_dimension hb sub h1 isClosed_univ sh tr est inc hi
  · intro hI
    simpa only [V,Int.toNat_natCast] using (sharp_graph_of_stationary_height hb sub h1 isClosed_univ sh tr est inc hi hI).2

end Takagi
