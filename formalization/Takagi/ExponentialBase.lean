import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Nat.Prime.Infinite

/-! The integer-exponent case of Hermite's argument, in the version of
mathlib pinned by this project. This supplies the arithmetic hypothesis
for the physical phase group at the exponential test base. -/
noncomputable section
namespace Takagi
open Set Filter Polynomial
open scoped Topology Nat

/-- Exponentiating a positive integer gives a transcendental real number.
Use the integer remainder in Hermite's simultaneous approximation at
the nonzero integral exponents occurring in a putative relation. -/
theorem exp_nat_transcendental {d : ℕ} (hd : 0<d) : Transcendental ℤ (Real.exp (d:ℝ)) := by
  classical
  intro alg
  obtain ⟨P,h0,vanish⟩ := alg.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (Real.exp_pos (d:ℝ)).ne')
  let S := P.support.erase 0
  let root (i : ℕ) : ℤ := (d:ℤ)*i
  let f : ℤ[X] := ∏ i ∈ S, (X-C (root i))
  have eval0 : f.eval 0 ≠ 0 := by
    change (evalRingHom (0:ℤ)) (∏ i ∈ S, (X-C (root i)))≠0
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.2
    intro i hi
    have iz := (Finset.mem_erase.1 hi).1
    have rz : root i≠0 := mul_ne_zero (by exact_mod_cast hd.ne') (by exact_mod_cast iz)
    simpa using rz
  have roots (i : ℕ) (hi : i ∈ S) : (root i : ℂ) ∈ f.aroots ℂ := by
    apply mem_aroots.2
    refine ⟨fun hz => eval0 (by rw [hz]; simp),?_⟩
    dsimp only [f]; rw [map_prod]
    exact Finset.prod_eq_zero hi (by simp)
  have rel : (P.coeff 0:ℝ)+∑ i ∈ S, (P.coeff i:ℝ)*Real.exp (root i:ℝ)=0 := by
    have eq (i : ℕ) : Real.exp (root i:ℝ) = Real.exp (d:ℝ)^i := by
      dsimp [root]; push_cast; rw [mul_comm,Real.exp_nat_mul]
    simp_rw [eq]
    have zero : 0 ∈ P.support := mem_support_iff.2 h0
    have all : ∑ i ∈ P.support, (P.coeff i:ℝ)*Real.exp (d:ℝ)^i=0 := by
      simpa only [aeval_def,eval₂_eq_sum,Polynomial.sum_def,
        eq_intCast (algebraMap ℤ ℝ)] using vanish
    rw [←Finset.add_sum_erase P.support (fun i => (P.coeff i:ℝ)*Real.exp (d:ℝ)^i) zero] at all
    simpa only [pow_zero,mul_one] using all
  obtain ⟨C,approx⟩ := LindemannWeierstrass.exp_polynomial_approx f eval0
  let M := ∑ i ∈ S, |(P.coeff i:ℝ)|
  have decay := (FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop M C 1).eventually_lt_const zero_lt_one
  obtain ⟨N,Nok⟩ := eventually_atTop.1 decay
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max N (max (f.eval 0).natAbs (P.coeff 0).natAbs+1))
  have threshold : (f.eval 0).natAbs<p := by omega
  have ⟨n,nd,g,_,err⟩ := approx p threshold prime
  let G (i : ℕ) : ℤ := g.eval (root i)
  let J : ℤ := n*P.coeff 0 + (p:ℤ)*∑ i ∈ S, P.coeff i*G i
  have nz : J≠0 := by
    intro z
    have divides : (p:ℤ) ∣ n*P.coeff 0 := by
      refine ⟨-(∑ i ∈ S, P.coeff i*G i),?_⟩
      dsimp [J] at z; linarith
    rcases (Nat.prime_iff_prime_int.1 prime).dvd_mul.mp divides with h | h
    · exact nd h
    · have h' := Nat.le_of_dvd (Int.natAbs_pos.2 h0) (Int.natCast_dvd.mp h)
      omega
  have E (i : ℕ) (hi : i ∈ S) :
      |(n:ℝ)*Real.exp (root i:ℝ)-(p:ℝ)*(G i:ℝ)|≤C^p/(p-1)! := by
    have h := err (roots i hi)
    have eg : aeval (root i : ℂ) g = (G i:ℂ) :=
      aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (root i) g
    have ex : Complex.exp (root i : ℂ) = (Real.exp (root i : ℝ):ℂ) := by
      rw [Complex.ofReal_exp,Complex.ofReal_intCast]
    rw [eg,ex,zsmul_eq_mul,nsmul_eq_mul] at h
    exact (by
      have eq : ((↑((n:ℝ)*Real.exp (root i:ℝ)-(p:ℝ)*(G i:ℝ)):ℂ)) =
          (n:ℂ)*(Real.exp (root i:ℝ):ℂ)-(p:ℂ)*(G i:ℂ) := by push_cast; rfl
      simpa only [←eq,Complex.norm_real,Real.norm_eq_abs] using h)
  let e (i : ℕ) := (n:ℝ)*Real.exp (root i:ℝ)-(p:ℝ)*(G i:ℝ)
  have id : (∑ i ∈ S, (P.coeff i:ℝ)*e i) = -(J:ℝ) := by
    have each (i : ℕ) : (P.coeff i:ℝ)*e i=(n:ℝ)*((P.coeff i:ℝ)*Real.exp (root i:ℝ))-
        (p:ℝ)*((P.coeff i:ℝ)*(G i:ℝ)) := by dsimp [e]; ring
    simp_rw [each]; rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
    dsimp [J]; push_cast; linear_combination (n:ℝ)*rel
  have cap : |(J:ℝ)|≤ M*C^p/(p-1)! := by
    calc
      _ = |∑ i ∈ S, (P.coeff i:ℝ)*e i| := by rw [id,abs_neg]
      _ ≤ ∑ i ∈ S, |(P.coeff i:ℝ)*e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, |(P.coeff i:ℝ)| *(C^p/(p-1)!) := Finset.sum_le_sum (fun i hi => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (E i hi) (abs_nonneg _))
      _ = _ := by rw [←Finset.sum_mul]; dsimp [M]; ring
  have jpos : (1:ℝ)≤|(J:ℝ)| := by
    rw [←Int.cast_abs]; exact_mod_cast (show (1:ℤ)≤|J| by have h := abs_pos.2 nz; omega)
  exact (not_lt_of_ge jpos) (cap.trans_lt (Nok p (by omega)))

end Takagi
