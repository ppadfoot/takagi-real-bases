import Takagi.ErgodicHeightTransfer
import Takagi.Prof.Series
import Takagi.Prof.GoodScales
import Takagi.Prof.ZeroPhaseLaw
import Takagi.Prof.StationaryWindows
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
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.Prof.TransferDensity
import Takagi.ExtremePhaseLaws
import Takagi.HeightDifferentiation
import Takagi.Prof.SharpTransfer
import Takagi.Prof.OrbitHarmonic

/-! Transfer from shift-ergodic phase laws. The lower height test is Borel in
the phase and input. Positive compact witnesses eliminate the need for an
external decomposition theorem for the phase shift. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private def intervalHeightMass (b lam r : ℝ) (z : ℝ × PhaseSpace) :=
  volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam z.2 y-torusHeight b lam z.2 z.1|≤r}

private lemma heightMass_measurable {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (r : ℝ) :
    Measurable (intervalHeightMass b lam r) := by
  let m := measurable_torusHeight hb hs h1
  let S : Set ((ℝ × PhaseSpace) × ℝ) := {v | v.2 ∈ Icc (-1) 2 ∧
    |torusHeight b lam v.1.2 v.2-torusHeight b lam v.1.2 v.1.1|≤r}
  have mS : MeasurableSet S := (measurable_snd measurableSet_Icc).inter
    (measurableSet_le (continuous_abs.measurable.comp ((m.comp (measurable_fst.snd.prodMk measurable_snd)).sub
      (m.comp (measurable_fst.snd.prodMk measurable_fst.fst)))) measurable_const)
  exact measurable_measure_prodMk_left mS

/-- All strictly subcritical lower height exponents form one Borel test on
the actual interval input and phase. -/
theorem measurable_height_lower_test {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (t : ℝ) :
    MeasurableSet {z : ℝ × PhaseSpace | ∀ a : ℝ, 0<a → a<t → ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam z.2 y-torusHeight b lam z.2 z.1|≤r}
        ≤ ENNReal.ofReal (r^a)} := by
  let m := intervalHeightMass b lam
  have mono (z : ℝ × PhaseSpace) : Monotone (fun r => m r z) := fun _ _ h =>
    measure_mono (fun _ hy => ⟨hy.1,hy.2.trans h⟩)
  let G := {z : ℝ × PhaseSpace | ∀ q : ℚ, 0<(q:ℝ) → (q:ℝ)<t →
    ∀ᶠ r : ℝ in 𝓝[>] 0, m r z ≤ ENNReal.ofReal (r^(q:ℝ))}
  have mg : MeasurableSet G := by
    simp only [G,setOf_forall]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun pos => MeasurableSet.iInter fun _ =>
      measurable_window_test m (fun r => heightMass_measurable hb hs h1 r) mono (le_of_lt pos)
  convert mg using 1
  ext z
  constructor
  · exact fun H q => H (q:ℝ)
  · intro H a ha ht
    obtain ⟨q,aq,qt⟩ := exists_rat_btwn ht
    filter_upwards [H q (ha.trans aq) qt,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with r small hr
    exact small.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le aq.le))

/-- The height bound on all shift-ergodic stationary laws implies the
same bound on every jointly stationary law in the family. -/
theorem height_lower_of_ergodic_laws {b lam t : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    {Y : Set PhaseSpace} (hc : IsClosed Y) (height : ∀ μ ∈ stationaryLawsOn b Y,
      Ergodic phaseShift (μ : Measure PhaseSpace) → HeightLowerForLaw b lam μ t)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLawsOn b Y) : HeightLowerForLaw b lam μ t := by
  let ρ := volume.restrict (Ioc (0:ℝ) 1)
  let B := {z : ℝ × PhaseSpace | ∀ a : ℝ, 0<a → a<t → ∀ᶠ r : ℝ in 𝓝[>] 0,
    intervalHeightMass b lam r z ≤ ENNReal.ofReal (r^a)}
  have mb : MeasurableSet B := measurable_height_lower_test hb hs h1 t
  let G := {V : PhaseSpace | ρ ((fun x : ℝ => (x,V)) ⁻¹' Bᶜ)=0}
  have mg : MeasurableSet G := (measurable_measure_prodMk_right (μ := ρ) mb.compl) (measurableSet_singleton 0)
  have equiv (ν : ProbabilityMeasure PhaseSpace) : HeightLowerForLaw b lam ν t ↔ ∀ᵐ V ∂(ν : Measure PhaseSpace), V ∈ G := by
    change (∀ᵐ z ∂ρ.prod (ν : Measure PhaseSpace), z ∈ B) ↔ _
    rw [Measure.ae_prod_mem_iff_ae_ae_mem mb,Measure.ae_ae_comm (p := fun x V => (x,V) ∈ B) mb]
    simp only [ae_iff,G,mem_setOf_eq]
    rfl
  exact (equiv μ).2 (stationary_ae_of_ergodic hb hc mg (fun ν hν e => (equiv ν).1 (height ν hν e)) μ hμ)

end Takagi.Prof