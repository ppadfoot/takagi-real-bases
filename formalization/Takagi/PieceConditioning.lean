import Takagi.MarkedDyadicWindows
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Uniform recovery of a measurable piece after conditioning on a fine
cell and arbitrary additional prefix data (§3, projected entropy bound). -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- After a measurable piece is resolved by a filtration, adding arbitrary
data to a deep level preserves recovery, uniformly in the added data. -/
theorem piece_conditioning_uniform {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (D : Filtration ℕ m)
    {f : Ω → ℝ} (hf : Integrable f μ) (mf : StronglyMeasurable[⨆ k, D k] f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ B : MeasurableSpace Ω, D k ≤ B → B ≤ m →
      (∫ x, |f x - (μ[f|B]) x| ∂μ) < ε := by
  have limit := hf.tendsto_eLpNorm_condExp (ℱ := D) mf
  have realLimit := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp limit
  have small : ∀ᶠ k in atTop, (eLpNorm (μ[f|D k] - f) 1 μ).toReal < ε/2 := by
    exact (tendsto_order.1 realLimit).2 _ (by simpa using half_pos hε)
  filter_upwards [small] with k hk
  intro B hDB hBm
  let g := μ[f|D k]
  have ig : Integrable g μ := integrable_condExp
  have e : μ[g|B] = g := condExp_of_stronglyMeasurable hBm (stronglyMeasurable_condExp.mono hDB) ig
  have same := condExp_sub hf ig B
  rw [e] at same
  have cost : (∫ x, |f x - g x| ∂μ) = (eLpNorm (g-f) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ←integral_norm_eq_lintegral_enorm (ig.sub hf).aestronglyMeasurable]
    apply integral_congr_ae; exact Eventually.of_forall fun x => (abs_sub_comm _ _)
  have bd := integral_abs_condExp_le (μ := μ) (m := B) (f - g)
  have key : (∫ x, |f x - (μ[f|B]) x| ∂μ) ≤
      (∫ x, |f x - g x| ∂μ) + ∫ x, |(μ[f-g|B]) x| ∂μ := by
    have t : Integrable (fun x => |f x - g x|) μ := (hf.sub ig).abs
    have q : Integrable (fun x => |(μ[f-g|B]) x|) μ := integrable_condExp.abs
    rw [←integral_add t q]
    apply integral_mono_ae (hf.sub integrable_condExp).abs (t.add q)
    filter_upwards [same] with x hx
    change |f x - (μ[f|B]) x| ≤ |f x - g x| + |(μ[f-g|B]) x|
    rw [hx]; change _ ≤ _ + |(μ[f|B]) x - g x|
    simpa only [abs_sub_comm (g x) ((μ[f|B]) x)] using (abs_sub_le (f x) (g x) ((μ[f|B]) x))
  change (∫ x, |(μ[f-g|B]) x| ∂μ) ≤ ∫ x, |f x - g x| ∂μ at bd
  rw [←cost] at hk
  linarith

/-- A piece specified by any measurable event in the state, grid shift
and input point is recovered by the actual conditional fields of the
translated dyadic windows. Recovery is uniform over depths and prefixes. -/
theorem translated_window_piece_recovery {Ω S T : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} {s : Ω → S} {a u : Ω → Fin d → ℝ}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u)
    {A : Set ((S × (Fin d → ℝ)) × (Fin d → ℝ))} (mA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    let f (x : Ω) := A.indicator (fun _ => (1:ℝ)) ((s x,a x),u x)
    ∀ᶠ n in atTop, ∀ (w : Ω → T) (r : Ω → ℕ), Measurable w → Measurable r → (∀ x, n ≤ r x) →
      let B := MeasurableSpace.comap (dyadicWindowData s a u w r) inferInstance
      (∫ x, |f x - (μ[f|B]) x| ∂μ) < ε := by
  intro f
  obtain ⟨D,mz,deep⟩ := translated_cell_filtration ms ma mu
  have mh : Measurable (A.indicator (fun _ => (1:ℝ))) := measurable_const.indicator mA
  have mf : Measurable[⨆ k, D k] f := mh.comp mz
  have it : Integrable f μ := (integrable_const (1:ℝ)).mono'
    (mf.mono (iSup_le D.le) le_rfl).aestronglyMeasurable (Eventually.of_forall fun x => by
      by_cases h : ((s x,a x),u x) ∈ A <;> simp [f,h])
  filter_upwards [piece_conditioning_uniform μ D it mf.stronglyMeasurable hε] with n hn
  intro w r mw mr nr B
  apply hn B (deep w r n nr)
  apply Measurable.comap_le
  letI : MeasurableSpace Ω := m
  have mc := measurable_translatedCell_at_depth ma mu mr
  exact (ms.prodMk ma).prodMk ((mr.prodMk mc).prodMk mw)

end Takagi
