import Takagi.JumpTelescope
import Takagi.OrbitHarmonic

/-! Prescribing the complete finite set of cancelling amplitudes at zero phase.
The proof uses the dilation factor in the two-sided increment itself. -/
noncomputable section
namespace Takagi
open Set
open scoped NNReal

/-- Apply the finite product of the operators g(v·) - a^h g(u·) to the tent. -/
def amplitudeProfile (u v h : ℕ) : List ℝ → ℝ → ℝ
  | [] => tent
  | a :: xs => fun t =>
      amplitudeProfile u v h xs (v*t) - a^h * amplitudeProfile u v h xs (u*t)

theorem amplitudeProfile_regular (u v h : ℕ) (xs : List ℝ) :
    ∃ (M : ℝ) (K : ℝ≥0), (∀ t, ‖amplitudeProfile u v h xs t‖ ≤ M) ∧
      LipschitzWith K (amplitudeProfile u v h xs) := by
  induction xs with
  | nil => exact ⟨1,1,tent_norm_le,tent_lipschitz⟩
  | cons a xs ih =>
    obtain ⟨M,K,hm,hk⟩ := ih
    refine ⟨M + ‖a^h‖*M,K*‖(v:ℝ)‖₊ + ‖a^h‖₊*(K*‖(u:ℝ)‖₊),?_,?_⟩
    · intro t
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add (hm _) (mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _))
    · have dil (n : ℕ) : LipschitzWith ‖(n:ℝ)‖₊ (fun t : ℝ => n*t) := by
        apply LipschitzWith.of_dist_le_mul; intro x y
        simp [Real.dist_eq,← mul_sub,abs_mul,Real.norm_eq_abs]
      have sc : LipschitzWith ‖a^h‖₊ (fun t : ℝ => a^h*t) := by
        apply LipschitzWith.of_dist_le_mul; intro x y
        simp [Real.dist_eq,← mul_sub,abs_mul,Real.norm_eq_abs]
      exact (hk.comp (dil v)).sub (sc.comp (hk.comp (dil u)))

theorem amplitudeProfile_periodic (u v h : ℕ) (xs : List ℝ) :
    Function.Periodic (amplitudeProfile u v h xs) 1 := by
  induction xs with
  | nil => intro t; simpa using tent_add_int t 1
  | cons a xs ih =>
    intro t
    have H (n : ℕ) := ih.nat_mul n ((n:ℝ)*t)
    simp only [nsmul_eq_mul,mul_one] at H
    simp only [amplitudeProfile,mul_add,mul_one,H]

private theorem zero_height_factor {b lam v u M a : ℝ} {K : ℝ≥0} (h : ℕ)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (hu : v*b^h = u)
    (g : ℝ → ℝ) (hm : ∀ t, ‖g t‖ ≤ M) (hg : LipschitzWith K g) (x : ℝ) :
    height (fun t => g (v*t)-a^h*g (u*t)) b lam (fun _ => 0) x =
      (1-a^h/lam^h) * height g b lam (fun _ => 0) (v*x) := by
  let z (j : ℤ) := incrementTerm g b lam (fun _ => 0) j (v*x)
  have summ : Summable z := summable_increment hg hm hb hs h1 _ _
  let e := Equiv.addRight (h:ℤ)
  have ss : Summable (fun j : ℤ => z (j+h)) := summ.comp_injective e.injective
  have reindex : (∑' j : ℤ, z (j+h)) = ∑' j, z j := e.tsum_eq z
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  calc
    _ = ∑' j : ℤ, (z j - (a^h/lam^h)*z (j+h)) := by
      apply tsum_congr; intro j
      simp only [incrementTerm,z,mul_zero,zero_add,zpow_add₀ hb0.ne',zpow_add₀ hl.ne',zpow_natCast]
      rw [show v*(b^j*x) = b^j*(v*x) by ring,
        show b^j*b^h*(v*x) = u*(b^j*x) by rw [← hu]; ring]
      field_simp [hl.ne']; ring
    _ = _ := by
      rw [summ.tsum_sub (ss.mul_left _),tsum_mul_left,reindex]
      change _ = (1-_) * ∑' j, z j
      ring

/-- The factorization holds on the whole real line, including away from the
prescribed roots. No implication about cancellation is assumed. -/
theorem amplitudeProfile_height {b lam : ℝ} (u v h : ℕ) (hr : (v:ℝ)*b^h = u)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (xs : List ℝ) (x : ℝ) :
    height (amplitudeProfile u v h xs) b lam (fun _ => 0) x =
      (xs.map (fun a => 1-a^h/lam^h)).prod *
        height tent b lam (fun _ => 0) ((v:ℝ)^xs.length*x) := by
  induction xs generalizing x with
  | nil => simp [amplitudeProfile]
  | cons a xs ih =>
    obtain ⟨M,K,hm,hg⟩ := amplitudeProfile_regular u v h xs
    rw [amplitudeProfile,zero_height_factor h hb hs h1 hr _ hm hg,ih]
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,mul_assoc]

/-- At every supercritical amplitude, cancellation of the constructed profile
is equivalent to membership in the prescribed list. -/
theorem amplitudeProfile_cancels_iff {b lam : ℝ} (u v h : ℕ) (hv : 0 < v) (hh : 0 < h)
    (hr : (v:ℝ)*b^h = u) (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (xs : List ℝ) (hp : ∀ a ∈ xs, 0 < a) :
    (∀ x, height (amplitudeProfile u v h xs) b lam (fun _ => 0) x = 0) ↔ lam ∈ xs := by
  have hl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  have roots : (xs.map (fun a => 1-a^h/lam^h)).prod = 0 ↔ lam ∈ xs := by
    rw [List.prod_eq_zero_iff,List.mem_map]
    constructor
    · rintro ⟨a,ha,eq⟩
      have eq' := (div_eq_one_iff_eq (pow_pos hl h).ne').mp (sub_eq_zero.mp eq).symm
      have same := (pow_left_inj₀ (hp a ha).le hl.le hh.ne').mp eq'
      simpa only [← same] using ha
    · intro ha
      exact ⟨lam,ha,by simp [(pow_pos hl h).ne']⟩
  constructor
  · intro cancel
    apply roots.mp
    by_cases hz : (xs.map (fun a => 1-a^h/lam^h)).prod = 0
    · exact hz
    · obtain ⟨t,ht⟩ := tent_no_cancelling_phase hb hs h1 (fun _ => 0)
      have H (y : ℝ) : height tent b lam (fun _ => 0) y = 0 := by
        have vpos : 0 < (v:ℝ) := by exact_mod_cast hv
        have Z := cancel (y/(v:ℝ)^xs.length)
        rw [amplitudeProfile_height u v h hr hb hs h1,
          show (v:ℝ)^xs.length*(y/(v:ℝ)^xs.length) = y by field_simp] at Z
        exact (mul_eq_zero.mp Z).resolve_left hz
      exact (ht ((H _).trans (H _).symm)).elim
  · intro mem x
    rw [amplitudeProfile_height u v h hr hb hs h1,roots.mpr mem,zero_mul]

/-- A common grid of width 1/N. The affine laws include the endpoints,
so on the unit interval this gives a continuous polygon with at most N pieces. -/
def AffineOnGrid (f : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ k : ℤ, ∃ slope offset : ℝ, ∀ x : ℝ,
    k ≤ (N:ℝ)*x → (N:ℝ)*x ≤ (k:ℝ)+1 → f x = slope*x+offset

private theorem grid_refine {f : ℝ → ℝ} {N p : ℕ} (hg : AffineOnGrid f N)
    (hp : 0 < p) : AffineOnGrid f (N*p) := by
  intro k
  let j : ℤ := k / (p:ℤ)
  have hz : (0:ℤ) < p := by exact_mod_cast hp
  have H := Int.emod_add_ediv k (p:ℤ)
  have h₀ := Int.emod_nonneg k hz.ne'
  have h₁ := Int.emod_lt_of_pos k hz
  have lo : j*(p:ℤ) ≤ k := by dsimp [j]; rw [mul_comm]; omega
  have hi : k+1 ≤ (j+1)*(p:ℤ) := by rw [add_mul,one_mul,mul_comm j]; dsimp [j]; omega
  obtain ⟨a,c,h⟩ := hg j
  refine ⟨a,c,fun x hx hy => h x ?_ ?_⟩
  · have L : (j:ℝ)*(p:ℝ) ≤ k := by exact_mod_cast lo
    have H' : (j:ℝ)*(p:ℝ) ≤ ((N:ℝ)*x)*p := by
      push_cast at hx; nlinarith
    exact le_of_mul_le_mul_right H' (by exact_mod_cast hp : (0:ℝ) < p)
  · have U : (k:ℝ)+1 ≤ ((j:ℝ)+1)*p := by exact_mod_cast hi
    have H' : ((N:ℝ)*x)*p ≤ ((j:ℝ)+1)*p := by
      push_cast at hy; nlinarith
    exact le_of_mul_le_mul_right H' (by exact_mod_cast hp : (0:ℝ) < p)

private theorem grid_dilate {f : ℝ → ℝ} {N : ℕ} (hg : AffineOnGrid f N) (d : ℕ) :
    AffineOnGrid (fun x => f (d*x)) (N*d) := by
  intro k
  obtain ⟨a,c,H⟩ := hg k
  refine ⟨a*d,c,fun x hx hy => ?_⟩
  simpa only [mul_assoc] using H (d*x)
    (by simpa only [Nat.cast_mul,mul_assoc] using hx)
    (by simpa only [Nat.cast_mul,mul_assoc] using hy)

private theorem tent_grid : AffineOnGrid tent 2 := by
  intro k
  let j : ℤ := k / 2
  have e : k = 2*j ∨ k = 2*j+1 := by dsimp [j]; omega
  have shift (x : ℝ) : tent x = tent (x-(j:ℝ)) := by
    simpa using (tent_add_int (x-j) j)
  rcases e with e | e
  · refine ⟨1,-(j:ℝ),fun x hx hy => ?_⟩
    rw [e] at hx hy; push_cast at hx hy
    rw [shift, tent_left (by constructor <;> linarith : x-(j:ℝ) ∈ Icc 0 (1/2))]
    ring
  · refine ⟨-1,(j:ℝ)+1,fun x hx hy => ?_⟩
    rw [e] at hx hy; push_cast at hx hy
    rw [shift, tent_right (by constructor <;> linarith : x-(j:ℝ) ∈ Icc (1/2) 1)]
    ring

theorem amplitudeProfile_polygonal (u v h : ℕ) (hu : 0 < u) (hv : 0 < v) (xs : List ℝ) :
    ∃ N : ℕ, 0 < N ∧ AffineOnGrid (amplitudeProfile u v h xs) N := by
  induction xs with
  | nil => exact ⟨2,by decide,tent_grid⟩
  | cons a xs ih =>
    obtain ⟨N,hN,g⟩ := ih
    refine ⟨N*v*u,by positivity,?_⟩
    intro k
    obtain ⟨s,c,A⟩ := grid_refine (grid_dilate g v) hu k
    have G := grid_refine (grid_dilate g u) hv
    rw [show N*u*v = N*v*u by ring] at G
    obtain ⟨t,d,B⟩ := G k
    refine ⟨s-a^h*t,c-a^h*d,fun x hx hy => ?_⟩
    dsimp only [amplitudeProfile]
    dsimp only at A B
    rw [A x hx hy,B x hx hy]; ring

/-- Converse of the manuscript's proposition on the number and realization of
zero-phase exceptions. One nonconstant periodic polygon realizes the entire
prescribed finite set throughout the supercritical interval. -/
theorem finite_exception_realization {b : ℝ} (hb : 1 < b) (u v h : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hh : 0 < h) (hr : (v:ℝ)*b^h = u)
    (E : Finset ℝ) (hE : ∀ a ∈ E, a ∈ Ioo b⁻¹ 1) :
    ∃ f : ℝ → ℝ, Function.Periodic f 1 ∧ (∃ x y, f x ≠ f y) ∧
      (∃ N : ℕ, 0 < N ∧ AffineOnGrid f N) ∧
      ∀ lam ∈ Ioo b⁻¹ 1, (∀ x, height f b lam (fun _ => 0) x = 0) ↔ lam ∈ E := by
  classical
  let xs := E.toList
  have hp : ∀ a ∈ xs, 0 < a := fun a ha =>
    (inv_pos.mpr (zero_lt_one.trans hb)).trans (hE a (by simpa [xs] using ha)).1
  have criterion (lam : ℝ) (hl : lam ∈ Ioo b⁻¹ 1) :=
    amplitudeProfile_cancels_iff u v h hv hh hr hb hl.1 hl.2 xs hp
  refine ⟨amplitudeProfile u v h xs,amplitudeProfile_periodic u v h xs,?_,
    amplitudeProfile_polygonal u v h hu hv xs,fun lam hl => by simpa [xs] using criterion lam hl⟩
  have hi : b⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hb)).2 hb
  obtain ⟨lam,hl,hout⟩ := (Ioo_infinite hi).exists_not_mem_finset E
  apply Classical.byContradiction
  intro constant
  push_neg at constant
  apply hout
  have z : ∀ x, height (amplitudeProfile u v h xs) b lam (fun _ => 0) x = 0 := by
    intro x
    have H (j : ℤ) : incrementTerm (amplitudeProfile u v h xs) b lam (fun _ => 0) j x = 0 := by
      unfold incrementTerm; rw [constant (0+b^j*x) 0,sub_self,mul_zero]
    simp [height,H]
  simpa [xs] using (criterion lam hl).mp z

end Takagi
