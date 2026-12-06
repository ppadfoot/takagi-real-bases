import Takagi.Cancellation
import Takagi.Measure
import Mathlib.Topology.Instances.Real.Lemmas

/-! The subcritical and critical clauses for every periodic Lipschitz profile.
The summability estimate is also valid above the critical amplitude for any
strictly admissible Hölder exponent. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

private theorem profile_holder_increments {f : ℝ → ℝ} {M : ℝ} {K : ℝ≥0}
    (lip : LipschitzWith K f) (bdd : ∀ x, ‖f x‖ ≤ M) {a : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (x y : ℝ) : |f x-f y| ≤ max (K:ℝ) (2*M) * |x-y|^a := by
  by_cases small : |x-y|≤1
  · have L := lip.dist_le_mul x y
    simp only [Real.dist_eq] at L
    exact L.trans (mul_le_mul (le_max_left _ _)
      (Real.self_le_rpow_of_le_one (abs_nonneg _) small ha1) (abs_nonneg _) (K.2.trans (le_max_left _ _)))
  · have L := (norm_sub_le (f x) (f y)).trans (add_le_add (bdd x) (bdd y))
    rw [Real.norm_eq_abs] at L
    have d := Real.one_le_rpow (le_of_not_ge small) ha
    calc
      _ ≤ 2*M := by linarith
      _ ≤ max (K:ℝ) (2*M) := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (K.2.trans (le_max_left _ _)) d

/-- Uniform in the phase and the observation point. -/
theorem periodic_profile_series_holder {f : ℝ → ℝ} {K : ℝ≥0} (per : Function.Periodic f 1)
    (lip : LipschitzWith K f) {b lam a : ℝ} (hb : 0<b) (hl : 0≤lam) (h1 : lam<1)
    (ha : 0≤a) (ha1 : a≤1) (ratio : lam*b^a<1) :
    ∃ C>0, ∀ (V : ℤ → ℝ) (x y : ℝ), |profileSeries f b lam V x-profileSeries f b lam V y| ≤ C*|x-y|^a := by
  obtain ⟨M,hm⟩ := (per.isBounded_of_continuous one_ne_zero lip.continuous).exists_norm_le
  have bdd (x : ℝ) := hm (f x) (mem_range_self x)
  let D := max (K:ℝ) (2*M)
  have D0 : 0≤D := K.2.trans (le_max_left _ _)
  let A := (1-lam*b^a)⁻¹
  have pos : 0<A := inv_pos.mpr (sub_pos.mpr ratio)
  refine ⟨D*A+1,by positivity,?_⟩
  intro V x y
  have summ (z : ℝ) : Summable (fun n : ℕ => lam^n * f (V n+b^n*z)) := by
    apply ((summable_geometric_of_lt_one hl h1).mul_right M).of_norm_bounded _
    intro n
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hl _)]
    exact mul_le_mul_of_nonneg_left (bdd _) (pow_nonneg hl _)
  rw [profileSeries,profileSeries,←(summ x).tsum_sub (summ y),←Real.norm_eq_abs]
  have estimate : ‖∑' n : ℕ, (lam^n*f (V n+b^n*x)-lam^n*f (V n+b^n*y))‖ ≤
      (D*|x-y|^a)*A := by
    apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (mul_nonneg hl (Real.rpow_nonneg hb.le _)) ratio).mul_left _)
    intro n
    rw [←mul_sub,norm_mul,Real.norm_of_nonneg (pow_nonneg hl _),Real.norm_eq_abs]
    have H := profile_holder_increments lip bdd ha ha1 (V n+b^n*x) (V n+b^n*y)
    rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hb.le _),
      Real.mul_rpow (pow_nonneg hb.le _) (abs_nonneg _),←Real.rpow_pow_comm hb.le] at H
    exact (mul_le_mul_of_nonneg_left H (pow_nonneg hl _)).trans_eq (by dsimp only [D]; rw [mul_pow]; ring)
  exact estimate.trans (by nlinarith [Real.rpow_nonneg (abs_nonneg (x-y)) a])

/-- The subcritical and critical graph dimension on every nondegenerate
interval, bounded or unbounded, and exact dimensionality of its natural
probability on every bounded nondegenerate interval. -/
theorem periodic_profile_dimension_one {f : ℝ → ℝ} {K : ℝ≥0} (per : Function.Periodic f 1)
    (lip : LipschitzWith K f) {b lam : ℝ} (hb : 1<b) (hl : 0<lam) (hs : lam≤b⁻¹)
    (V : ℤ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    let F := profileSeries f b lam V
    dimH ((fun x : ℝ => (⟨x,F x⟩ : ℂ)) '' I)=1 ∧
      (I.OrdConnected → Bornology.IsBounded I → ExactDimensional (functionGraphMeasure F I) 1) := by
  intro F
  have hb0 := zero_lt_one.trans hb
  have h1 := hs.trans_lt ((inv_lt_one₀ hb0).mpr hb)
  have holder (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) : ∃ C>0, ∀ x y, |F x-F y|≤C*|x-y|^a := by
    have ratio : lam*b^a<1 := calc
      _ < lam*b^(1:ℝ) := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hb ha.2) hl
      _ ≤ 1 := by rw [Real.rpow_one]; exact (mul_le_mul_of_nonneg_right hs hb0.le).trans (inv_mul_cancel₀ hb0.ne').le
    obtain ⟨C,cpos,H⟩ := periodic_profile_series_holder per lip hb0 hl.le h1 ha.1.le ha.2.le ratio
    exact ⟨C,cpos,H V⟩
  constructor
  · let G (x : ℝ) : ℂ := ⟨x,F x⟩
    refine le_antisymm ?_ ?_
    · have lim : Tendsto (fun u : ℝ => ENNReal.ofReal (2-u)) (𝓝[<] 1) (𝓝 1) := by
        have L : Tendsto (fun u : ℝ => ENNReal.ofReal (2-u)) (𝓝[<] 1) (𝓝 (ENNReal.ofReal (2-1))) := ((ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).tendsto (1:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
        norm_num at L ⊢
        exact L
      apply ge_of_tendsto lim
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with a ha
      obtain ⟨C,cpos,H⟩ := holder a ha
      exact dimH_holder_graph_le F cpos.le ha.1.le ha.2.le (fun x y _ => H x y) I
    · have proj : Complex.reCLM '' (G '' I)=I := by rw [image_image]; exact image_id I
      have low := Complex.reCLM.lipschitz.dimH_image_le (G '' I)
      rwa [proj,Real.dimH_of_nonempty_interior hi,Module.finrank_self,Nat.cast_one] at low
  · intro hc hI
    obtain ⟨M,hm⟩ := (per.isBounded_of_continuous one_ne_zero lip.continuous).exists_norm_le
    have cf : Continuous F := by
      apply continuous_tsum (u := fun j : ℕ => lam^j*M)
      · intro j
        exact continuous_const.mul (lip.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))
      · exact (summable_geometric_of_lt_one hl.le h1).mul_right M
      · intro j x
        rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hl.le _)]
        exact mul_le_mul_of_nonneg_left (hm _ (mem_range_self _)) (pow_nonneg hl.le _)
    exact functionGraphMeasure_exact_one cf holder hc hi hI

end Takagi
