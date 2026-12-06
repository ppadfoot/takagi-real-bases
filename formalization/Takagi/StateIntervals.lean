import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! Noncollapse of the conditional input intervals. The endpoint variables
at different depths may be dependent. A slab at depth h has width
proportional to b⁻ʰ, so the union over the entire past has linear cost. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
variable {X J : Type*} [MeasurableSpace X] [Fintype J]

/-- Quantitative endpoint estimate for a finite set of cuts at each past
depth. Uniform marginals on the unit interval are dominated by length. -/
theorem past_endpoint_bound (μ : Measure X) (u : ℕ → J → X → ℝ) (a : ℕ → J → ℝ)
    (mu : ∀ h j, Measurable (u h j)) (law : ∀ h j, μ.map (u h j)≤volume)
    {q : ℝ} (hq : 0≤q) (h1 : q<1) {r : ℝ} (hr : 0≤r) :
    μ {x | ∃ h j, |u h j x-a h j|≤r*q^h} ≤
      ENNReal.ofReal ((Fintype.card J:ℝ)*(2*r)*(1-q)⁻¹) := by
  let B (h : ℕ) (j : J) := u h j ⁻¹' closedBall (a h j) (r*q^h)
  have bound (h : ℕ) (j : J) : μ (B h j) ≤ ENNReal.ofReal ((2*r)*q^h) := by
    change μ (u h j ⁻¹' _) ≤ _
    rw [←Measure.map_apply (mu h j) isClosed_closedBall.measurableSet]
    exact ((law h j) _).trans_eq (by rw [Real.volume_closedBall,mul_assoc])
  let C := (Fintype.card J:ℝ)*(2*r)
  have cpos : 0≤C := by dsimp [C]; positivity
  have E : {x | ∃ h j, |u h j x-a h j|≤r*q^h}=⋃ h, ⋃ j, B h j := by
    ext x; simp [B,mem_closedBall,Real.dist_eq]
  rw [E]
  calc
    _ ≤ ∑' h, μ (⋃ j, B h j) := measure_iUnion_le _
    _ ≤ ∑' h : ℕ, ENNReal.ofReal (C*q^h) := ENNReal.tsum_le_tsum (fun h => by
      calc
        _ ≤ ∑' j, μ (B h j) := measure_iUnion_le _
        _ ≤ ∑' _ : J, ENNReal.ofReal ((2*r)*q^h) := ENNReal.tsum_le_tsum (bound h)
        _ = _ := by
          rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          simp [C,mul_assoc,ENNReal.ofReal_mul,hr,hq])
    _ = _ := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun h => mul_nonneg cpos (pow_nonneg hq h))
        ((summable_geometric_of_lt_one hq h1).mul_left C),tsum_mul_left,tsum_geometric_of_lt_one hq h1]

/-- Almost every realized point admits a single open neighbourhood on
which all its past affine cut comparisons keep their values. -/
theorem past_affine_cuts_stable (μ : Measure X) (u : ℕ → J → X → ℝ) (a : ℕ → J → ℝ)
    (mu : ∀ h j, Measurable (u h j)) (law : ∀ h j, μ.map (u h j)≤volume)
    {q C : ℝ} (hq : 0≤q) (h1 : q<1) (hC : 0<C) (v : ℕ → J → X → ℝ)
    (speed : ∀ h j x, |v h j x|≤C*q^h) :
    ∀ᵐ x ∂μ, ∃ d : ℝ, 0<d ∧ ∀ t, |t|<d → ∀ h j,
      (u h j x+v h j x*t<a h j ↔ u h j x<a h j) ∧ u h j x+v h j x*t≠a h j := by
  let good (x : X) := ∃ r : ℝ, 0<r ∧ ∀ h j, r*q^h < |u h j x-a h j|
  have bad (r : ℝ) (hr : 0<r) : μ {x | ¬good x} ≤ ENNReal.ofReal ((Fintype.card J:ℝ)*(2*r)*(1-q)⁻¹) := by
    apply (measure_mono ?_).trans (past_endpoint_bound μ u a mu law hq h1 hr.le)
    intro x hx
    by_contra! no
    apply hx
    exact ⟨r,hr,fun h j => lt_of_not_ge (fun contra => no ⟨h,j,contra⟩)⟩
  have g : ∀ᵐ x ∂μ, good x := by
    apply ae_iff.2
    have lim : Tendsto (fun r : ℝ => ENNReal.ofReal ((Fintype.card J:ℝ)*(2*r)*(1-q)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      have cont : Continuous (fun r : ℝ => ENNReal.ofReal ((Fintype.card J:ℝ)*(2*r)*(1-q)⁻¹)) := ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have positive : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
    exact le_bot_iff.1 (ge_of_tendsto lim (positive.mono fun r hr => bad r hr))
  filter_upwards [g] with x hx
  obtain ⟨r,hr,H⟩ := hx
  refine ⟨r/C,div_pos hr hC,?_⟩
  intro t ht h j
  have small : |v h j x*t| < |u h j x-a h j| := by
    rw [abs_mul]
    apply lt_of_le_of_lt _ (H h j)
    calc
      _ ≤ C*q^h*|t| := mul_le_mul_of_nonneg_right (speed h j x) (abs_nonneg t)
      _ = (|t| * C)*q^h := by ring
      _ ≤ r*q^h := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC).1 ht).le (pow_nonneg hq h)
  by_cases lt : u h j x<a h j
  · rw [abs_of_neg (sub_neg.2 lt)] at small
    have H' : u h j x+v h j x*t<a h j := by linarith [le_abs_self (v h j x*t)]
    exact ⟨iff_of_true H' lt,H'.ne⟩
  · rw [abs_of_nonneg (sub_nonneg.2 (le_of_not_gt lt))] at small
    have H' : a h j<u h j x+v h j x*t := by linarith [neg_abs_le (v h j x*t)]
    exact ⟨iff_of_false (not_lt_of_ge H'.le) lt,H'.ne'⟩

end Takagi
