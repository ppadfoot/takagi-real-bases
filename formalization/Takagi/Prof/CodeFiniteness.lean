import Takagi.Prof.PLBasic
import Takagi.CodeFiniteness
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ComplexPlacement
import Takagi.Prof.ComplexRescaling
import Takagi.Prof.ComplexChildren
import Takagi.Prof.ComplexCantorCoding
import Takagi.Prof.ComplexCantorGeometry
import Takagi.Prof.ComplexDirectionMeasure
import Takagi.Prof.GoodScales
import Takagi.Prof.ComplexPhysicalDirections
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
import Takagi.Prof.ConjugateLocalHeight
import Takagi.Prof.ConjugateDirectionLaw
import Takagi.Prof.ComplexHeightPieces
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindow
import Takagi.Prof.FiniteStateLaw
import Takagi.Prof.FullPastLaw
import Takagi.Prof.PastEndpoints
import Takagi.Prof.ParentPastCells
import Takagi.Prof.ParentPieces
import Takagi.Prof.ParentSampling
import Takagi.Prof.LabelledSampling
import Takagi.Prof.HeightEntropy
import Takagi.Prof.StationaryCoding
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
import Takagi.Prof.MarkedFlip
import Takagi.Prof.ExponentialPieceModel
import Takagi.Prof.ConjugateSampling
import Takagi.Prof.ConjugateFullDerivative
import Takagi.Prof.ExternalEventHeight
import Takagi.Prof.LiftedSample
import Takagi.Prof.ColumnHeightWindows
import Takagi.Prof.LiftedPieces
import Takagi.StationaryReturns
import Takagi.Prof.PastWindowMass

/-! # Codes are eventually trivial at the sampled input

At almost every sample, only finitely many future levels are crossed by the
perturbation and only finitely many past levels of the perturbed or the
unperturbed phase cross a half-integer over the unit interval. Hence the
label of the sampled piece is positive. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- Finitely many past levels cross a half-integer over the unit interval. -/
theorem stationary_past_crossings_finite {b : ℝ} (hb : 1 < b) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ W ∂(μ : Measure PhaseSpace), ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, x ∈ Icc (0:ℝ) 1 →
      pidx (phaseLift (W (Int.negSucc k)) + b^(Int.negSucc k)*x) = pidx (phaseLift (W (Int.negSucc k))) := by
  have bp := zero_lt_one.trans hb
  have bi : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  obtain ⟨q, hq, q1⟩ := exists_between bi
  have qp : 0 < q := (inv_pos.2 bp).trans hq
  have clear := stationary_scaled_avoids_knots bp.ne' qp.le q1 μ inv (fun k => Int.negSucc k)
    (fun k => q^k) (fun k => (abs_of_pos (pow_pos qp k)).le)
  filter_upwards [clear] with W h
  obtain ⟨d, hd, H⟩ := h
  have r0 : 0 ≤ b⁻¹ / q := div_nonneg (inv_pos.2 bp).le qp.le
  have r1 : b⁻¹ / q < 1 := (div_lt_one qp).2 hq
  have lim : Tendsto (fun k : ℕ => b⁻¹ * (b⁻¹ / q)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul b⁻¹
  filter_upwards [lim.eventually_lt_const hd] with k hk x hx
  have zs : b^(Int.negSucc k) = (b⁻¹)^(k+1) := by rw [zpow_negSucc, inv_pow]
  set t := (b⁻¹)^(k+1) * x / q^k
  have qk : 0 < q^k := pow_pos qp k
  have ht : |t| < d := by
    have nn : 0 ≤ t := div_nonneg (mul_nonneg (pow_nonneg (inv_pos.2 bp).le _) hx.1) qk.le
    rw [abs_of_nonneg nn]
    calc t ≤ (b⁻¹)^(k+1) / q^k := by
          apply div_le_div_of_nonneg_right _ qk.le
          exact mul_le_of_le_one_right (pow_nonneg (inv_pos.2 bp).le _) hx.2
      _ = b⁻¹ * (b⁻¹ / q)^k := by rw [div_pow, pow_succ]; field_simp; ring
      _ < d := hk
  have e : q^k * t = b^(Int.negSucc k) * x := by rw [zs]; simp only [t]; field_simp; ring
  have := H t ht k
  simpa only [e] using this

/-- **Positive labels at almost every sample.** -/
theorem sample_code_finite {b : ℝ} {c : ℂ} (hb : 1<b) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (w : ℂ) (hw : ‖w‖ ≤ 1)
    (phys : conjTranslation c w ∈ orbitGroup b) :
    ∀ᵐ z ∂intervalSourceLaw (η : Measure PhaseSpace),
      EventuallyConst fullDefault (fullCode b c w (timePhase b 0 z) (timeInput 0 z)) := by
  have bp := zero_lt_one.trans hb
  let ν := (volume.restrict (Ico (0:ℝ) 1) : Measure ℝ)
  haveI : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have gp := trajectory_phase_input η stat 0
  apply gp.quasiMeasurePreserving.ae (p := fun q : PhaseSpace × ℝ =>
    EventuallyConst fullDefault (fullCode b c w q.1 q.2))
  have fstP : MeasurePreserving Prod.fst ((η : Measure PhaseSpace).prod ν) (η : Measure PhaseSpace) :=
    ⟨measurable_fst, by simp⟩
  have pastR := fstP.quasiMeasurePreserving.ae (stationary_past_crossings_finite hb η stat.2)
  have pastS := fstP.quasiMeasurePreserving.ae ((stat.2 ⟨_, phys⟩).quasiMeasurePreserving.ae
    (stationary_past_crossings_finite hb η stat.2))
  have fut := (translated_phase_sampling b η stat ν).quasiMeasurePreserving.ae
    (complex_future_crossings_finite bp.ne' hc η stat.2)
  have unit : ∀ᵐ q ∂(η : Measure PhaseSpace).prod ν, q.2 ∈ Ico (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := (η : Measure PhaseSpace)) (ν := ν)).ae
      (ae_restrict_mem measurableSet_Ico)
  filter_upwards [pastR, pastS, fut, unit] with q hR hS hF hu
  obtain ⟨V, x⟩ := q
  have xi : x ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.le⟩
  obtain ⟨N1, h1⟩ := eventually_atTop.1 hR
  obtain ⟨N2, h2⟩ := eventually_atTop.1 hS
  obtain ⟨N3, h3⟩ := eventually_atTop.1 hF
  refine ⟨max N1 (max N2 N3), fun k hk => ?_⟩
  have k1 : N1 ≤ k := le_of_max_le_left hk
  have k2 : N2 ≤ k := le_of_max_le_left (le_of_max_le_right hk)
  have k3 : N3 ≤ k := le_of_max_le_right (le_of_max_le_right hk)
  simp only [fullCode, fullDefault, pieceDefault, pieceCode, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- future crossings
    have F := h3 k k3 w hw
    change (if pidx (futureLift V k+b^k*x)=pidx (futureLift V k+b^k*x+(c^k*w).re) then Sum.inl () else _) = _
    have circ : ((futureLift V k + b^k*x : ℝ) : PhaseCircle) = (phaseLift ((V + translationOrbit b x) (k:ℤ)) : PhaseCircle) := by
      rw [(phaseLift_spec _).2]
      simp [futureLift, AddCircle.coe_add, (phaseLift_spec _).2, translationOrbit]
    obtain ⟨m, hm⟩ := circle_lifts_int circ
    have e1 : futureLift V k+b^k*x+(c^k*w).re = (phaseLift ((V + translationOrbit b x) (k:ℤ)) + (c^k*w).re) + m := by
      rw [hm]; ring
    have eqf : pidx (futureLift V k+b^k*x)=pidx (futureLift V k+b^k*x+(c^k*w).re) := by
      rw [e1, hm, floor_two_add_int, floor_two_add_int, F]
    rw [if_pos eqf]
  · -- past half-cells of the perturbed phase
    have G := h2 k k2 x xi
    have circ : (perturbedLift c w V (Int.negSucc k) : PhaseCircle) =
        (phaseLift ((V + conjTranslation c w) (Int.negSucc k)) : PhaseCircle) := by
      rw [(phaseLift_spec _).2]
      simp [perturbedLift, AddCircle.coe_add, (phaseLift_spec _).2, conjTranslation]
    obtain ⟨m, hm⟩ := circle_lifts_int circ
    simp only [perturbedPastCode]
    rw [hm, show phaseLift ((V + conjTranslation c w) (Int.negSucc k)) + m + b^(Int.negSucc k)*x =
      (phaseLift ((V + conjTranslation c w) (Int.negSucc k)) + b^(Int.negSucc k)*x) + m by ring,
      floor_two_add_int, floor_two_add_int]
    change pidx (phaseLift ((fun z => z + (⟨conjTranslation c w, phys⟩ : orbitGroup b).val) V (Int.negSucc k)) +
      b^(Int.negSucc k)*x) + _ - _ = _ at *
    rw [G]; ring
  · -- past half-cells of the phase
    have G := h1 k k1 x xi
    simp only [unperturbedPastCode]
    rw [G]; ring

end Takagi.Prof