import Takagi.Prof.Basic
import Takagi.Prof.Series

/-! # The two-sided height of a profile on the phase torus

Generalization of the height part of `Takagi.OrbitHarmonic` from the tent to a
normalized profile. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
open Set Filter MeasureTheory
open scoped Topology

variable [Profile]

/-- Termwise envelope of the two-sided increments. -/
def envelope (b lam u : ℝ) (j : ℤ) := lam^j * min 1 (b^j*|u|)

theorem summable_envelope {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (u : ℝ) : Summable (envelope b lam u) := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have hp := (inv_lt_iff_one_lt_mul₀' hb0).mp hs
  have pos (j : ℤ) : 0 ≤ envelope b lam u j :=
    mul_nonneg (zpow_pos hl _).le (le_min zero_le_one (mul_nonneg (zpow_pos hb0 _).le (abs_nonneg _)))
  apply Summable.of_nat_of_neg
  · apply (summable_geometric_of_lt_one hl.le h1).of_nonneg_of_le (fun n : ℕ => pos (n:ℤ))
    intro n; dsimp [envelope]; rw [zpow_natCast]
    exact mul_le_of_le_one_right (pow_nonneg hl.le _) (min_le_left _ _)
  · apply ((summable_geometric_of_lt_one (inv_nonneg.mpr (mul_pos hb0 hl).le)
      ((inv_lt_one₀ (mul_pos hb0 hl)).mpr hp)).mul_right |u|).of_nonneg_of_le (fun n : ℕ => pos (-(n:ℤ)))
    intro n
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (zpow_pos hl _).le).trans
    simp only [mul_inv_rev, mul_pow, zpow_neg, zpow_natCast,inv_pow]
    apply le_of_eq; ring

theorem circle_increment_bound {b lam : ℝ} (hb : 0 < b) (hl : 0 < lam)
    (a : PhaseCircle) (u : ℝ) (j : ℤ) :
    ‖lam^j * (ctent (a+((b^j*u:ℝ):PhaseCircle)) - ctent a)‖ ≤ envelope b lam u j := by
  let d := ((b^j*u:ℝ):PhaseCircle)
  change ‖lam^j * (ctent (a+d) - ctent a)‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (zpow_pos hl _).le]
  apply mul_le_mul_of_nonneg_left _ (zpow_pos hl _).le
  apply le_min
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ctent_nonneg a, ctent_nonneg (a+d), ctent_le_half a, ctent_le_half (a+d)]
  · have h := abs_ctent_sub_le a d
    have hc : ‖d‖ ≤ ‖b^j*u‖ := QuotientAddGroup.norm_mk_le_norm
    rw [Real.norm_eq_abs]
    exact h.trans (hc.trans_eq (by rw [norm_mul, Real.norm_of_nonneg (zpow_pos hb _).le,Real.norm_eq_abs]))

/-- The two-sided height of the profile on the full phase torus. -/
def torusHeight (b lam : ℝ) (V : PhaseSpace) (u : ℝ) : ℝ :=
  ∑' j : ℤ, lam^j * (ctent (V j + ((b^j*u:ℝ):PhaseCircle)) - ctent (V j))

theorem torusHeight_of_real (b lam : ℝ) (V : ℤ → ℝ) (u : ℝ) :
    torusHeight b lam (fun j => (V j : PhaseCircle)) u = height tent b lam V u := by
  apply tsum_congr; intro j
  simp only [← AddCircle.coe_add, ctent_coe, incrementTerm]

theorem continuous_tent_height_phase {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam)
    (h1 : lam < 1) (u : ℝ) : Continuous (fun V : ℤ → ℝ => height tent b lam V u) := by
  have hb0 := zero_lt_one.trans hb
  apply continuous_tsum (u := envelope b lam u)
  · intro j
    exact continuous_const.mul ((tent_lipschitz.continuous.comp
      ((continuous_apply j).add continuous_const)).sub (tent_lipschitz.continuous.comp (continuous_apply j)))
  · exact summable_envelope hb hs h1 u
  · intro j V
    have := circle_increment_bound hb0 ((inv_pos.mpr hb0).trans hs) ((V j : ℝ) : PhaseCircle) u j
    simpa only [incrementTerm, ← AddCircle.coe_add, ctent_coe] using this

/-- A single bound for all phases and all displacements in the unit window. -/
theorem tent_height_unit_bound {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (V : ℤ → ℝ) (u : ℝ), |u| ≤ 1 → |height tent b lam V u| ≤ B := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  let B := ∑' j, envelope b lam 1 j
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun V u hu => ?_⟩
  apply le_trans _ (le_max_right _ _)
  change ‖∑' j, incrementTerm tent b lam V j u‖ ≤ B
  apply tsum_of_norm_bounded (summable_envelope hb hs h1 1).hasSum
  intro j
  have := circle_increment_bound hb0 hl ((V j : ℝ) : PhaseCircle) u j
  simp only [← AddCircle.coe_add, ctent_coe] at this
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · simp only [incrementTerm]
  · unfold envelope
    rw [abs_one]
    gcongr

theorem continuous_torusHeight_window {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    Continuous (fun z : PhaseSpace × Set.Icc (-1:ℝ) 1 => torusHeight b lam z.1 z.2) := by
  have hb₀ := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb₀).trans hs
  apply continuous_tsum (u := envelope b lam 1)
  · intro j
    have hc : Continuous (fun z : PhaseSpace × Set.Icc (-1:ℝ) 1 => z.1 j) :=
      (continuous_apply j).comp continuous_fst
    have hu : Continuous (fun z : PhaseSpace × Set.Icc (-1:ℝ) 1 => (z.2:ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_const.mul ((continuous_ctent.comp (hc.add ((AddCircle.continuous_mk' 1).comp
      (continuous_const.mul hu)))).sub (continuous_ctent.comp hc))
  · exact summable_envelope hb hs h1 1
  · intro j z
    apply (circle_increment_bound hb₀ hl (z.1 j) z.2 j).trans
    have hu : |(z.2:ℝ)| ≤ 1 := abs_le.mpr z.2.property
    unfold envelope
    rw [abs_one]
    gcongr

/-- Joint Borel measurability on the full real input line. -/
theorem measurable_torusHeight {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    Measurable (fun z : PhaseSpace × ℝ => torusHeight b lam z.1 z.2) := by
  let f (j : ℤ) (z : PhaseSpace × ℝ) :=
    lam^j * (ctent (z.1 j + ((b^j*z.2:ℝ):PhaseCircle)) - ctent (z.1 j))
  have hc (j : ℤ) : Continuous (f j) := by
    have coord : Continuous (fun z : PhaseSpace × ℝ => z.1 j) := (continuous_apply j).comp continuous_fst
    exact continuous_const.mul ((continuous_ctent.comp (coord.add ((AddCircle.continuous_mk' 1).comp
      (continuous_const.mul continuous_snd)))).sub (continuous_ctent.comp coord))
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ))
    (f := fun I z => ∑ j ∈ I, f j z) _ (tendsto_pi_nhds.2 (fun z => ?_))
  · intro I; exact (continuous_finset_sum I (fun j _ => hc j)).measurable
  · have h := zero_lt_one.trans hb
    exact (Summable.of_norm_bounded (f := fun j => f j z) _ (summable_envelope hb hs h1 z.2)
      (fun j => circle_increment_bound h ((inv_pos.mpr h).trans hs) (z.1 j) z.2 j)).hasSum

end Takagi.Prof
