import Takagi.RemoteFuture
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Arithmetic alternative in the stationary argument. The root-product argument
adapts the companion Weierstrass formalization to the Takagi tail criterion. -/
noncomputable section
namespace Takagi
open Polynomial
open scoped Polynomial

private theorem factor_at_root {b : ℝ} (S : ℤ[X]) (hS : S ≠ 0) (root : aeval b S = 0) :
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

private theorem norm_product_ge_one (s : Multiset ℂ) (h : ∀ z ∈ s, 1 ≤ ‖z‖) :
    1 ≤ ‖(s.map Neg.neg).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_neg]
    exact one_le_mul_of_one_le_of_one_le (h z (Multiset.mem_cons_self ..))
      (ih fun k hk => h k (Multiset.mem_cons_of_mem hk))

private theorem contracting_root_of_unit_constant {b : ℝ} (hb : 1 < b) (P : ℤ[X])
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
    have ge := norm_product_ge_one s no
    change 1 = ‖R.leadingCoeff‖ * (b * ‖(s.map Neg.neg).prod‖) at pc
    nlinarith [mul_le_mul_of_nonneg_left ge (zero_lt_one.trans hb).le,
      mul_le_mul_of_nonneg_right ao (mul_nonneg (zero_lt_one.trans hb).le (norm_nonneg (s.map Neg.neg).prod))]
  have isroot := isRoot_of_mem_roots (show c ∈ R.roots from hs ▸ Multiset.mem_cons_of_mem hc)
  have nz : c ≠ 0 := by
    rintro rfl
    change R.eval 0 = 0 at isroot
    simp [isroot] at habs
  exact ⟨c,norm_pos_iff.mpr nz,small,by simpa only [R,IsRoot,eval_map_algebraMap] using isroot⟩

/-- Exhaustive arithmetic split at every real b > 1. In the second case the
two numbers are roots of the same polynomial irreducible over the rationals,
and every initial frequency survives at every future depth. -/
theorem remote_or_contracting_conjugate {b : ℝ} (hb : 1 < b) :
    (∀ ξ : ℝ, (∀ n : ℕ, FutureFrequency b n ξ) → ξ = 0) ∨
    ((∀ ξ : ℝ, FutureFrequency b 0 ξ → ∀ n : ℕ, FutureFrequency b n ξ) ∧
      ∃ (P : ℤ[X]) (c : ℂ), P.IsPrimitive ∧ Irreducible (P.map (algebraMap ℤ ℚ)) ∧
        aeval b P = 0 ∧ IsUnit (P.coeff 0) ∧ aeval c P = 0 ∧ 0 < ‖c‖ ∧ ‖c‖ < 1) := by
  by_cases H : ∃ Q : ℤ[X], b*aeval b Q = 1
  · obtain ⟨Q,hQ⟩ := H
    right
    refine ⟨fun _ h n => future_frequency_of_reciprocal Q hQ h n,?_⟩
    let S : ℤ[X] := 1-X*Q
    have s0 : S.eval 0 = 1 := by simp [S]
    have hn : S ≠ 0 := by intro h; simp [h] at s0
    obtain ⟨P,hi,hd,hr⟩ := factor_at_root (b := b) S hn (by simp [S,hQ])
    have unit : IsUnit (P.coeff 0) := isUnit_iff_dvd_one.mpr (by
      simpa [coeff_zero_eq_eval_zero,s0] using map_dvd (evalRingHom (0:ℤ)) hd)
    have deg : P.natDegree ≠ 0 := by
      intro h
      have eq := congrArg (aeval b) (eq_C_of_natDegree_eq_zero h)
      rw [hr,aeval_C] at eq
      exact (unit.map (algebraMap ℤ ℝ)).ne_zero eq.symm
    have prim := hi.isPrimitive deg
    obtain ⟨c,hc,small,cr⟩ := contracting_root_of_unit_constant hb P hi.ne_zero hr unit
    exact ⟨P,c,prim,prim.irreducible_iff_irreducible_map_fraction_map.mp hi,hr,unit,cr,hc,small⟩
  · exact Or.inl (fun _ => remote_frequency_eq_zero (fun Q eq => H ⟨Q,eq⟩))

end Takagi
