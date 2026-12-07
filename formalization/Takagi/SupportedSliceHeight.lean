import Takagi.SupportedHeightOne
import Takagi.SliceHeightOne
import Takagi.SliceMarks
import Takagi.CPErgodicDecomposition

/-! # Height one at a single mark without projection theorems

A dyadic CP law with mean one bit and vanishing realized slice deficit,
together with a direction law with Fourier moments whose projections obey the
pointwise score bound, has height dimension one. The direction law need not be
selected measurably as a function of the mark. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

theorem height_one_at_supported_mark_fourier (P : Measure PlanarPair) (cp : DyadicCP P)
    {t : ℝ} (t0 : 0<t) (t1 : t≤1)
    (realized : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, ∫ p, sliceDeficit t (l + 1) p ∂P ≤ ε)
    (mean : Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.1 ∂P)
    (ω : Measure ℝ) [IsProbabilityMeasure ω] (fm : FourierMoments ω)
    (bound : ∀ᵐ a ∂ω, ∃ K : ℝ, ∀ n, markProjectionScore n a P ≤ t*depthCost n+K) : t=1 := by
  letI := cp.1
  obtain ⟨ν,C,mC,same,erg⟩ := planarCPErgodicDecomposition P cp
  letI := mC
  have slices := slices_of_realized_deficit (ν : Measure PlanarPair) C (erg.mono fun _ h => h.1) t0.le
    (by rw [same]; exact realized)
  apply height_one_of_slice_projection (ν : Measure PlanarPair) C (Kernel.const _ ω)
    (by filter_upwards [erg] with e h; exact ⟨h.1,h.2,by simpa only [Kernel.const_apply] using fm⟩) t0 t1
    slices (same ▸ mean)
  intro ε ep
  simpa only [constant_direction_average (ν : Measure PlanarPair) C P same ω] using
    supported_mean_rate P ω t0.le bound ε ep

end Takagi
