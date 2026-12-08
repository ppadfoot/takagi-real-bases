import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.Basic
import Takagi.Bounds
import Takagi.Cover

/-! Dimension bounds obtained by summing the interpolated increments of the tent. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace Takagi.Prof
variable [Profile]
theorem tent_increment_rpow (x y : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    |tent x - tent y| ≤ |x-y| ^ a := by
  by_cases hd : |x-y| ≤ 1
  · have h := tent_lipschitz.dist_le_mul x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      h.trans (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.self_le_rpow_of_le_one (abs_nonneg (x-y)) hd ha1)
  · apply le_trans (b := 1)
    · linarith [abs_tent_sub_le_half x y]
    · exact Real.one_le_rpow (le_of_not_ge hd) ha

theorem series_increment_rpow {b lam a : ℝ} (hb : 0 < b) (hl : 0 ≤ lam)
    (h1 : lam < 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hs : lam*b^a < 1)
    (phase : ℕ → ℝ) (x y : ℝ) :
    |series b lam phase x - series b lam phase y| ≤ (1-(lam*b^a))⁻¹ * |x-y|^a := by
  rw [series, series, ← (summable_term hl h1 b phase x).tsum_sub (summable_term hl h1 b phase y),
    ← Real.norm_eq_abs, mul_comm]
  apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (mul_nonneg hl (Real.rpow_nonneg hb.le _)) hs).mul_left _)
  intro j
  rw [Real.norm_eq_abs, term, term, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hl j)]
  have h := tent_increment_rpow (b^j*x+phase j) (b^j*y+phase j) ha ha1
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb.le j),
    Real.mul_rpow (pow_nonneg hb.le j) (abs_nonneg _), ← Real.rpow_pow_comm hb.le] at h
  calc
    _ ≤ lam^j * ((b^a)^j * |x-y|^a) := mul_le_mul_of_nonneg_left h (pow_nonneg hl j)
    _ = _ := by rw [mul_pow]; ring

theorem graph_dim_le_of_ratio {b lam a : ℝ} (hb : 0 < b) (hl : 0 ≤ lam)
    (h1 : lam < 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hs : lam*b^a < 1)
    (phase : ℕ → ℝ) (I : Set ℝ) : dimH (graph b lam phase I) ≤ ENNReal.ofReal (2-a) :=
  dimH_holder_graph_le _ (inv_nonneg.mpr (sub_nonneg.mpr hs.le)) ha ha1
    (fun x y _ => series_increment_rpow hb hl h1 ha ha1 hs phase x y) I

/-- Pass to an endpoint exponent through strictly summable smaller powers. -/
theorem graph_dim_le_endpoint {b lam a : ℝ} (hb : 1 < b) (hl : 0 < lam)
    (h1 : lam < 1) (ha : 0 < a) (ha1 : a ≤ 1) (hs : lam*b^a ≤ 1)
    (phase : ℕ → ℝ) (I : Set ℝ) : dimH (graph b lam phase I) ≤ ENNReal.ofReal (2-a) := by
  have ht : Tendsto (fun u : ℝ => ENNReal.ofReal (2-u)) (𝓝[<] a) (𝓝 (ENNReal.ofReal (2-a))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with u hlt hpos
  exact graph_dim_le_of_ratio (zero_lt_one.trans hb) hl.le h1 hpos.le ((show u < a from hlt).le.trans ha1)
    ((mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hb hlt) hl).trans_le hs) phase I

theorem graph_dim_eq_one {b lam : ℝ} (hb : 1 < b) (hl : 0 < lam)
    (hs : lam ≤ b⁻¹) (phase : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph b lam phase I) = 1 := by
  have hb0 := zero_lt_one.trans hb
  have h1 := hs.trans_lt ((inv_lt_one₀ hb0).mpr hb)
  refine le_antisymm ?_ (one_le_graph_dim _ _ _ hi)
  have hprod : lam * b ^ (1:ℝ) ≤ 1 := by
    rw [Real.rpow_one]
    calc
      _ ≤ b⁻¹*b := mul_le_mul_of_nonneg_right hs hb0.le
      _ = 1 := inv_mul_cancel₀ hb0.ne'
  simpa only [show (2:ℝ)-1=1 by norm_num, ENNReal.ofReal_one] using graph_dim_le_endpoint hb hl h1 zero_lt_one le_rfl hprod phase I

theorem graph_dim_supercritical_upper {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam)
    (h1 : lam < 1) (phase : ℕ → ℝ) (I : Set ℝ) :
    dimH (graph b lam phase I) ≤ ENNReal.ofReal (2 + Real.log lam / Real.log b) := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have hlog := Real.log_lt_log (inv_pos.mpr hb0) hs
  rw [Real.log_inv] at hlog
  let a := -Real.log lam / Real.log b
  have ha : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hl h1)) (Real.log_pos hb)
  have ha1 : a ≤ 1 := (div_le_iff₀ (Real.log_pos hb)).mpr (by linarith)
  have hv : b ^ a = lam⁻¹ := by
    rw [Real.rpow_def_of_pos hb0, show Real.log b * a = -Real.log lam by
      dsimp [a]; field_simp [(Real.log_pos hb).ne']; ring, Real.exp_neg, Real.exp_log hl]
  have hprod : lam * b ^ a ≤ 1 := by rw [hv, mul_inv_cancel₀ hl.ne']
  simpa [a, neg_div, sub_neg_eq_add] using graph_dim_le_endpoint hb hl h1 ha ha1 hprod phase I

end Takagi.Prof