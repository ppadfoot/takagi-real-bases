import Takagi.Prof.PLBasic
import Takagi.LiftedExternal
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindow
import Takagi.Prof.PastWindowMass
import Takagi.Prof.FiniteStateLaw
import Takagi.Prof.FullPastLaw
import Takagi.Prof.PastEndpoints
import Takagi.Prof.ParentSampling
import Takagi.Prof.LabelledSampling
import Takagi.Prof.HeightEntropy
import Takagi.Prof.StationaryCoding
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.StripMass
import Takagi.Prof.WitnessGrid
import Takagi.Prof.DyadicTransfer
import Takagi.Prof.WindowSquare
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.Prof.TransferDensity
import Takagi.Prof.SharpTransfer
import Takagi.Prof.HeightPower
import Takagi.Prof.IntervalHeightBound
import Takagi.Prof.TrajectoryEntropy
import Takagi.Prof.PrefixGraphLaw
import Takagi.Prof.HeightWindowSampling
import Takagi.Prof.PhaseHeightDimension
import Takagi.Prof.HeightGridEntropy
import Takagi.Prof.HorizontalGridEntropy
import Takagi.Prof.PlanarEntropyWindow
import Takagi.Prof.PrefixEntropyWindow
import Takagi.Prof.RandomPrefixInformation
import Takagi.Prof.LongPlanarWindow
import Takagi.Prof.PlanarCP
import Takagi.Prof.VerticalRefinement
import Takagi.Prof.ComponentDeficit
import Takagi.Prof.PlanarCPLower
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.MarkedFlip
import Takagi.Prof.ExponentialPieceModel
import Takagi.Prof.ConjugateLocalHeight
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ConjugateDirectionLaw
import Takagi.Prof.ConjugateSampling
import Takagi.Prof.ConjugateFullDerivative
import Takagi.Prof.ColumnHeightWindows
import Takagi.Prof.ExternalEventHeight
import Takagi.ClassAverage

/-! # External heights on a source with any independent grid

The exact-dimension statement for the external height after recording a
countable label, on the interval source together with an independent random
grid in any dimension. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

set_option maxHeartbeats 1000000 in
/-- **External heights after a countable label, on any independent grid.** -/
theorem grid_external_event_rate {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1) [NoCancel b lam]
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (er : Ergodic phaseShift (η : Measure PhaseSpace)) (d : ℕ) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam η t ∧
      (∀ᵐ z ∂intervalSourceLaw (η : Measure PhaseSpace), Tendsto (fun r : ℝ =>
        Real.log ((parentHeightKernel hb hs hl (parentObservation b 0 z)).real (ball (sampledHeight b lam z) r))/Real.log r)
          (𝓝[>] 0) (𝓝 t)) ∧
      ∀ (T : PhaseSpace), T ∈ orbitGroup b → ∀ (label : IntervalSource × (Fin d → PhaseCircle) → ℕ), Measurable label →
        let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw d)
        let s (p : IntervalSource × (Fin d → PhaseCircle)) := parentObservation b 0 p.1
        let st p := (s p, label p)
        let Y (p : IntervalSource × (Fin d → PhaseCircle)) := torusHeight b lam ((s p).1.1+T) (timeInput 0 p.1)
        ∀ᵐ p ∂P, Tendsto (fun r : ℝ => Real.log ((condDistrib Y st P (st p)).real (ball (Y p) r))/Real.log r)
          (𝓝[>] 0) (𝓝 t) := by
  obtain ⟨t,t0,t1,lower,parent,typ⟩ := ergodic_phase_paired_exact_height hb hs hl η stat er
  refine ⟨t,t0,t1,lower,parent,?_⟩
  intro T phys label ml P s st Y
  let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
  let s₀ := parentObservation b 0
  let Y₀ (z : IntervalSource) := torusHeight b lam ((s₀ z).1.1+T) (timeInput 0 z)
  have ms₀ : Measurable s₀ := measurable_parentObservation b 0
  have mphase : Measurable (fun z : IntervalSource => (s₀ z).1.1 + T) := ms₀.fst.fst.add_const T
  have my0 := (measurable_torusHeight hb hs hl).comp (mphase.prodMk (timeInput_measurable 0))
  have mY₀ : Measurable Y₀ := my0
  -- the planar statement
  have base := physical_external_scalar_rate hb hs hl η stat T phys typ
  set P2 := P₀.prod (gridShiftLaw 2)
  have e2 := condDistrib_fst_prod P₀ (gridShiftLaw 2) ms₀ mY₀
  have ed := condDistrib_fst_prod P₀ (gridShiftLaw d) ms₀ mY₀
  have m2 : P2.map (s₀ ∘ Prod.fst) = P₀.map s₀ := by
    rw [← Measure.map_map ms₀ measurable_fst, Measure.map_fst_prod]; simp [P₀]
  have md : P.map (s₀ ∘ Prod.fst) = P₀.map s₀ := by
    rw [← Measure.map_map ms₀ measurable_fst, Measure.map_fst_prod]; simp [P₀, P]
  have rate0 : ∀ᵐ σ ∂P₀.map s₀, localProjectionRate (condDistrib Y₀ s₀ P₀ σ) t := by
    have r2 : ∀ᵐ σ ∂P₀.map s₀, localProjectionRate (condDistrib (Y₀ ∘ Prod.fst) (s₀ ∘ Prod.fst) P2 σ) t := by
      rw [← m2]
      exact (ae_map_iff (ms₀.comp measurable_fst).aemeasurable
        (measurableSet_localProjectionRate _ t)).2 base
    filter_upwards [r2, e2] with σ h e
    rw [e]; exact h
  have rated : ∀ᵐ p ∂P, localProjectionRate (condDistrib Y s P (s p)) t := by
    have : ∀ᵐ σ ∂P.map (s₀ ∘ Prod.fst), localProjectionRate (condDistrib Y s P σ) t := by
      rw [md]
      filter_upwards [rate0, ed] with σ h e
      show localProjectionRate (condDistrib (Y₀ ∘ Prod.fst) (s₀ ∘ Prod.fst) (P₀.prod (gridShiftLaw d)) σ) t
      rw [← e]; exact h
    exact ae_of_ae_map (ms₀.comp measurable_fst).aemeasurable this
  -- conditioning on the label
  have ms : Measurable s := ms₀.comp measurable_fst
  have mS : Measurable st := ms.prodMk ml
  have my : Measurable Y := mY₀.comp measurable_fst
  let K' := condDistrib Y st P
  have joint : P.map (fun p => (st p,Y p))=P.map st ⊗ₘ K' := (compProd_map_condDistrib my.aemeasurable).symm
  have ac := conditional_piece_ac P ms ml my
  have localRate : ∀ᵐ p ∂P, localProjectionRate (K' (st p)) t := by
    filter_upwards [rated,ac] with p hp ha
    exact localProjectionRate_of_absolutelyContinuous _ _ ha hp
  have typical : ∀ᵐ z ∂P.map st, localProjectionRate (K' z) t :=
    (ae_map_iff mS.aemeasurable (measurableSet_localProjectionRate K' t)).2 localRate
  filter_upwards [sample_of_scalar_dimension P mS my K' joint typical] with p hp
  exact hp.2

end Takagi.Prof