import Takagi.Returns

/-! A cancelling two-sided phase gives a Lipschitz one-sided graph. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Metric
open scoped ENNReal NNReal

def profileSeries (f : ℝ → ℝ) (b lam : ℝ) (V : ℤ → ℝ) (x : ℝ) :=
  ∑' n : ℕ, lam^n * f (V n + b^n*x)

/-- Passing between a one-sided series and any two-sided extension adds a Lipschitz function. -/
theorem uniform_profile_minus_height_lipschitz {f : ℝ → ℝ} {M b lam : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hm : ∀ t, ‖f t‖ ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ C : ℝ≥0, ∀ V : ℤ → ℝ, LipschitzWith C (fun x => profileSeries f b lam V x - height f b lam V x) := by
  let q := (b*lam)⁻¹
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have hp := (inv_lt_iff_one_lt_mul₀' hb0).mp hs
  have hq : 0 < q := inv_pos.mpr (mul_pos hb0 hl)
  have hq1 : q < 1 := (inv_lt_one₀ (mul_pos hb0 hl)).mpr hp
  refine ⟨⟨(K:ℝ)*(1-q)⁻¹, mul_nonneg K.2 (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))⟩, fun V => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  let d (j : ℤ) := incrementTerm f b lam V j x - incrementTerm f b lam V j y
  have hd : Summable d := (summable_increment hf hm hb hs h1 V x).sub (summable_increment hf hm hb hs h1 V y)
  have hz : ∑' j, d j = height f b lam V x - height f b lam V y :=
    (summable_increment hf hm hb hs h1 V x).tsum_sub (summable_increment hf hm hb hs h1 V y)
  have hnat : Summable (fun n : ℕ => d (n:ℤ)) := hd.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ => d (-(n+1:ℤ))) := hd.comp_injective (i := fun n : ℕ => -((n:ℤ)+1)) (by intro i j h; dsimp at h; omega)
  rw [tsum_of_nat_of_neg_add_one hnat hneg] at hz
  have summ (z : ℝ) : Summable (fun n : ℕ => lam^n*f (V n + b^n*z)) := by
    apply ((summable_geometric_of_lt_one hl.le h1).mul_right M).of_norm_bounded _
    intro n
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hl.le _)]
    exact mul_le_mul_of_nonneg_left (hm _) (pow_nonneg hl.le _)
  have posSum : profileSeries f b lam V x - profileSeries f b lam V y = ∑' n : ℕ, d n := by
    rw [profileSeries,profileSeries, ← (summ x).tsum_sub (summ y)]
    apply tsum_congr; intro n
    simp only [d, incrementTerm, zpow_natCast]; ring
  have bound : ‖∑' n : ℕ, d (-(n+1))‖ ≤ ((K:ℝ)*|x-y|)*(1-q)⁻¹ := by
    apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq.le hq1).mul_left _)
    intro n
    let j : ℤ := -((n:ℤ)+1)
    have h := hf.dist_le_mul (V j + b^j*x) (V j + b^j*y)
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_pos (zpow_pos hb0 j)] at h
    change ‖d j‖ ≤ _
    have form : d j = lam^j * (f (V j + b^j*x)-f (V j + b^j*y)) := by unfold d incrementTerm; ring
    rw [form, norm_mul, Real.norm_of_nonneg (zpow_pos hl _).le, Real.norm_eq_abs]
    calc
      _ ≤ lam^j*((K:ℝ)*(b^j*|x-y|)) := mul_le_mul_of_nonneg_left h (zpow_pos hl _).le
      _ = ((K:ℝ)*|x-y|)*q^(n+1) := by
        dsimp [j,q]
        rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add]
        simp only [zpow_neg, zpow_natCast, inv_pow, mul_pow, mul_inv_rev]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq.le _) hq1.le) (by positivity)
  have eqd : (profileSeries f b lam V x - height f b lam V x) -
      (profileSeries f b lam V y - height f b lam V y) = -(∑' n : ℕ, d (-(n+1))) := by linarith
  rw [Real.dist_eq, Real.dist_eq, eqd, abs_neg]
  simpa only [Real.norm_eq_abs, NNReal.coe_mk, mul_right_comm] using bound


theorem profile_minus_height_lipschitz {f : ℝ → ℝ} {M b lam : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hm : ∀ t, ‖f t‖ ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (V : ℤ → ℝ) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x => profileSeries f b lam V x - height f b lam V x) := by
  obtain ⟨C,hC⟩ := uniform_profile_minus_height_lipschitz hf hm hb hs h1
  exact ⟨C,hC V⟩

theorem cancelling_lipschitz {f : ℝ → ℝ} {M b lam : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hm : ∀ t, ‖f t‖ ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (V : ℤ → ℝ)
    (cancel : ∀ x, height f b lam V x = 0) :
    ∃ C : ℝ≥0, LipschitzWith C (profileSeries f b lam V) := by
  simpa [cancel] using profile_minus_height_lipschitz hf hm hb hs h1 V

private theorem dimH_add_lipschitz (f g : ℝ → ℝ) {K : ℝ≥0} (hg : LipschitzWith K g)
    (I : Set ℝ) : dimH ((fun x : ℝ => (x,f x+g x)) '' I) ≤ dimH ((fun x : ℝ => (x,f x)) '' I) := by
  let S (v : ℝ × ℝ) := (v.1,v.2+g v.1)
  have he : LipschitzWith (max 1 (1+K)) S :=
    LipschitzWith.prod_fst.prodMk (LipschitzWith.prod_snd.vadd (by simpa using hg.comp (LipschitzWith.prod_fst (α:=ℝ) (β:=ℝ))))
  simpa [S, Set.image_image] using he.dimH_image_le ((fun x : ℝ => (x,f x)) '' I)

/-- The one-sided and two-sided graphs have the same Hausdorff dimension for
every extension of the phase and every parameter set. -/
theorem profile_graph_dim_eq_height {f : ℝ → ℝ} {M b lam : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hm : ∀ t, ‖f t‖ ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (V : ℤ → ℝ) (I : Set ℝ) :
    dimH ((fun x : ℝ => (x, profileSeries f b lam V x)) '' I) =
    dimH ((fun x : ℝ => (x, height f b lam V x)) '' I) := by
  obtain ⟨C,hC⟩ := profile_minus_height_lipschitz hf hm hb hs h1 V
  apply le_antisymm
  · simpa only [add_sub_cancel] using dimH_add_lipschitz (height f b lam V) _ hC I
  · simpa only [Pi.neg_apply, neg_sub, add_sub_cancel] using dimH_add_lipschitz (profileSeries f b lam V) _ hC.neg I

/-- Here the graph is in the plane with the maximum metric. -/
theorem cancelling_graph_dim {f : ℝ → ℝ} {M b lam : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hm : ∀ t, ‖f t‖ ≤ M) (hb : 1 < b)
    (hs : b⁻¹ < lam) (h1 : lam < 1) (V : ℤ → ℝ) (cancel : ∀ x, height f b lam V x = 0)
    {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH ((fun x : ℝ => (x, profileSeries f b lam V x)) '' I) = 1 := by
  obtain ⟨C,hC⟩ := cancelling_lipschitz hf hm hb hs h1 V cancel
  have hi' : dimH I = 1 := by simpa using Real.dimH_of_nonempty_interior hi
  apply le_antisymm
  · exact (LipschitzWith.id.prodMk hC).dimH_image_le I |>.trans hi'.le
  · have h := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).dimH_image_le
        ((fun x : ℝ => (x, profileSeries f b lam V x)) '' I)
    simpa [image_image, hi'] using h

/-- A noninteger-base periodic polygonal example from the paper.
The theorem holds for any bounded starting wave, including the tent. -/
theorem telescope_three_halves {g : ℝ → ℝ} {M lam : ℝ} (hm : ∀ t, ‖g t‖ ≤ M)
    (hl : 0 ≤ lam) (h1 : lam < 1) (x : ℝ) :
    profileSeries (fun t => g (2*t)-lam*g (3*t)) (3/2) lam (fun _ => 0) x = g (2*x) := by
  let a (j : ℕ) := lam^j*g (2*((3/2:ℝ)^j*x))
  have ha : Summable a := by
    apply ((summable_geometric_of_lt_one hl h1).mul_right M).of_norm_bounded _
    intro j
    dsimp only [a]
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hl j)]
    exact mul_le_mul_of_nonneg_left (hm _) (pow_nonneg hl _)
  have hb := (summable_nat_add_iff 1).2 ha
  have h := ha.tsum_eq_zero_add
  calc
    _ = ∑' j, (a j-a (j+1)) := by
      apply tsum_congr; intro j; dsimp [a]; rw [pow_succ,pow_succ]; ring_nf
    _ = _ := by rw [ha.tsum_sub hb,h]; simp [a]

end Takagi
