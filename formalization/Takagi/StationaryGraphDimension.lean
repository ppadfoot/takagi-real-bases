import Takagi.GraphShearDimension

/-! Formula (L) for both stationary graph measures on all bounded
intervals at once, from stationarity and ergodicity of the phase law. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

/-- At almost every phase, simultaneously for every bounded nondegenerate
interval, the one-sided graph and the two-sided height graph have exact
dimension 1+(1−α)t. Here t is the exact dimension of the height of uniform
input at almost every phase of this same law. -/
theorem ergodic_phase_exact_graphs {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ∈stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam μ t ∧ ExactStationaryHeight hb hs h1 μ t ∧
      ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ I : Set ℝ, I.OrdConnected → (interior I).Nonempty → Bornology.IsBounded I →
        let D := 1+(1+Real.log lam/Real.log b)*t
        ExactDimensional (functionGraphMeasure (torusHeight b lam V) I) D ∧
          ExactDimensional (graphMeasure b lam (fun n => phaseLift (V n)) I) D := by
  obtain ⟨t,tp,t1,lower,exactH,raw⟩ := stationary_graph_square_rate hb hs h1 μ hμ erg
  refine ⟨t,tp,t1,lower,exactH,?_⟩
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  have eval : (Real.log b+t*Real.log (b*lam))/(-Real.log b⁻¹)=1+(1+Real.log lam/Real.log b)*t := by
    rw [Real.log_inv,neg_neg,Real.log_mul b0.ne' l0.ne']
    field_simp [(Real.log_pos hb).ne']; ring
  filter_upwards [raw] with V H
  intro I hc hi bd D
  obtain ⟨⟨K,shear⟩,cf⟩ := height_shear hb hs h1 V
  have zero : LipschitzWith 0 (fun x => torusHeight b lam V x-torusHeight b lam V x) := by
    simpa only [sub_self] using (LipschitzWith.const (α := ℝ) (0:ℝ))
  have C := continuous_series l0.le h1 b (fun n => phaseLift (V n))
  dsimp only [D]
  rw [←eval]
  exact ⟨exact_graph_of_square_rate cf cf zero (inv_pos.2 b0) (inv_lt_one_of_one_lt₀ hb) H hc hi bd,
    exact_graph_of_square_rate cf C shear (inv_pos.2 b0) (inv_lt_one_of_one_lt₀ hb) H hc hi bd⟩

end Takagi
