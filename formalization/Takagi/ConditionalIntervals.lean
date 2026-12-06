import Takagi.StateIntervals
import Mathlib.Probability.Martingale.Convergence

/-! Identification of a conditional input measure after including the
whole past. The law at finite depth is normalized length on a nested
interval. The limiting conditional probabilities are derived using
Lévy's upward theorem and continuity of length from above. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem length_ratio_limit (I : ℕ → Set ℝ) (nested : Antitone I)
    (mI : ∀ n, MeasurableSet (I n)) (fin : volume (I 0)≠⊤)
    (pos : 0<volume (⋂ n, I n)) (A : Set ℝ) (mA : MeasurableSet A) :
    Tendsto (fun n => (volume (I n ∩ A)).toReal/(volume (I n)).toReal) atTop
      (𝓝 ((volume ((⋂ n, I n) ∩ A)).toReal/(volume (⋂ n, I n)).toReal)) := by
  have H := tendsto_measure_iInter_atTop (μ := volume) (fun n => (mI n).nullMeasurableSet) nested ⟨0,fin⟩
  have H' := tendsto_measure_iInter_atTop (μ := volume) (s := fun n => I n ∩ A)
    (fun n => ((mI n).inter mA).nullMeasurableSet)
    (fun _ _ h => inter_subset_inter_left A (nested h))
    ⟨0,ne_top_of_le_ne_top fin (measure_mono inter_subset_left)⟩
  rw [←iInter_inter] at H'
  have fi := ne_top_of_le_ne_top fin (measure_mono (iInter_subset I 0))
  exact ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top fi (measure_mono inter_subset_left))).comp H').div
    ((ENNReal.tendsto_toReal fi).comp H) (ENNReal.toReal_pos pos.ne' fi).ne'

/-- The state conditional probability of an input event, for the full
infinite past, from its finite-past conditional probabilities. -/
theorem conditional_interval_limit {X : Type*} [mX : MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mX) (y : X → ℝ) (I : ℕ → X → Set ℝ)
    (geometry : ∀ᵐ x ∂μ, Antitone (fun n => I n x) ∧ (∀ n, MeasurableSet (I n x)) ∧
      volume (I 0 x) ≠ ⊤ ∧ 0 < volume (⋂ n, I n x)) (A : Set ℝ) (mA : MeasurableSet A)
    (finite_past : ∀ n, ∀ᵐ x ∂μ, (μ[(y ⁻¹' A).indicator (fun _ => (1:ℝ))|ℱ n]) x =
      (volume (I n x ∩ A)).toReal/(volume (I n x)).toReal) :
    ∀ᵐ x ∂μ, (μ[(y ⁻¹' A).indicator (fun _ => (1:ℝ))|⨆ n, ℱ n]) x =
      (volume ((⋂ n, I n x) ∩ A)).toReal/(volume (⋂ n, I n x)).toReal := by
  filter_upwards [geometry,ae_all_iff.2 finite_past,
    tendsto_ae_condExp (μ := μ) (ℱ := ℱ) ((y ⁻¹' A).indicator (fun _ => (1:ℝ)))] with x geo agree lim
  exact tendsto_nhds_unique (lim.congr agree)
    (length_ratio_limit (fun n => I n x) geo.1 geo.2.1 geo.2.2.1 geo.2.2.2 A mA)

end Takagi
