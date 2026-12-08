import Takagi.Prof.PLBasic
import Takagi.ParentSampling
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

/-! A parent is specified by its phase, cut and nondegenerate interval.
Its joint law with the input uses the normalized length kernel. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

private theorem conditional_sampling {Ω S : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m≤mΩ)
    (s : Ω → S) (ms : Measurable[m] s) (y : Ω → ℝ) (my : Measurable y) (K : Kernel S ℝ) [IsMarkovKernel K]
    (law : ∀ A : Set ℝ, MeasurableSet A → ∀ᵐ z ∂P,
      (P[(y ⁻¹' A).indicator (fun _ => (1:ℝ))|m]) z=(K (s z) A).toReal) :
    P.map (fun z => (s z,y z))=P.map s ⊗ₘ K := by
  have sm := ms.mono hm le_rfl
  haveI : IsProbabilityMeasure (P.map s) := isProbabilityMeasure_map sm.aemeasurable
  haveI : IsProbabilityMeasure (P.map (fun z => (s z,y z))) := isProbabilityMeasure_map (sm.prodMk my).aemeasurable
  apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod _ (by simp)
  rintro _ ⟨B,mB,A,mA,rfl⟩
  change MeasurableSet B at mB
  change MeasurableSet A at mA
  have inte := setIntegral_condExp (μ := P) hm ((integrable_const (1:ℝ)).indicator (my mA)) (ms mB)
  have changeIntegral := integral_congr_ae (ae_restrict_of_ae (s := s ⁻¹' B) (law A mA))
  rw [changeIntegral,integral_indicator_const _ (my mA),measureReal_restrict_apply (my mA),
    smul_eq_mul,mul_one,measureReal_def,inter_comm] at inte
  have mk : Measurable (fun z => K (s z) A) := (K.measurable_coe mA).comp sm
  rw [integral_toReal (μ := P.restrict (s ⁻¹' B)) (f := fun z => K (s z) A) mk.aemeasurable (Eventually.of_forall fun z => measure_lt_top _ _)] at inte
  have rect : (fun z => (s z,y z)) ⁻¹' (B ×ˢ A)=s ⁻¹' B ∩ y ⁻¹' A := rfl
  rw [Measure.map_apply (sm.prodMk my) (mB.prod mA),rect,Measure.compProd_apply_prod mB mA,
    setLIntegral_map mB (K.measurable_coe mA) sm]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).1 inte.symm
  exact ne_top_of_le_ne_top (by simp : (∫⁻ _ in s ⁻¹' B, (1:ℝ≥0∞) ∂P)≠⊤)
    (lintegral_mono fun z => prob_le_one)

noncomputable def parentObservation (b : ℝ) (j : ℤ) (z : IntervalSource) : ParentObservation :=
  ((timePhase b j z,timeCut b j z),makeInterval (pastLeft b j z,pastRight b j z))

theorem parentObservation_wholePast (b : ℝ) (j : ℤ) : Measurable[wholePast b j] (parentObservation b j) := by
  have m0 : Measurable[wholePast b j] (finiteObservation b j 0) :=
    Measurable.of_comap_le (show pastFiltration b j 0 ≤wholePast b j from le_iSup _ _)
  have V := (measurable_fst.comp measurable_fst).comp m0
  have C := unitRep_preserving.measurable.comp
    ((measurable_pi_apply 0).comp ((measurable_snd.comp measurable_fst).comp m0))
  have cut (z : IntervalSource) : unitRep ((finiteObservation b j 0 z).1.2 0)=timeCut b j z := by
    simpa [finiteObservation,wordParameter] using futureDrivers_cut b j z 0
  have c : Measurable[wholePast b j] (timeCut b j) := (funext cut) ▸ C
  have E := pastEndpoints_measurable b j
  exact (V.prodMk c).prodMk (measurable_makeInterval.comp (E.1.prodMk E.2))

private theorem parentKernel_conditional {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) (A : Set ℝ) (mA : MeasurableSet A) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    ∀ᵐ z ∂P, (P[((timeInput j) ⁻¹' A).indicator (fun _ => (1:ℝ))|wholePast b j]) z =
      (parentKernel (parentObservation b j z) A).toReal := by
  intro P
  filter_upwards [fullPast_conditional_length hb μ hμ j A mA,pastEndpoints_positive hb μ hμ j] with z eq hp
  rw [eq]
  let L := pastLeft b j z
  let R := pastRight b j z
  have h := pastEndpoints_geometry (zero_lt_one.trans hb) j z
  have good : 0≤L ∧ L<R ∧ R≤1 := ⟨h.1,hp,h.2.1⟩
  have eqset := survivingInterval_ae_closed (zero_lt_one.trans hb) j z
  change (volume (survivingInterval b j z ∩ A)).toReal/(volume (survivingInterval b j z)).toReal=_
  rw [measure_congr (eqset.inter (EventuallyEq.rfl (f := A))),measure_congr eqset,Real.volume_Icc]
  change _=((ENNReal.ofReal ((makeInterval (L,R)).val.2-(makeInterval (L,R)).val.1))⁻¹ *
    (volume.restrict (Icc (makeInterval (L,R)).val.1 (makeInterval (L,R)).val.2)) A).toReal
  simp only [makeInterval,dif_pos good,Measure.restrict_apply mA,ENNReal.toReal_mul,ENNReal.toReal_inv,
    div_eq_inv_mul,inter_comm A,L,R]

theorem parentObservation_joint {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let s := parentObservation b j
    P.map (fun z => (s z,timeInput j z)) = P.map s ⊗ₘ parentKernel := by
  intro P s
  exact conditional_sampling P (wholePast_le b j) s (parentObservation_wholePast b j) _ (timeInput_measurable j)
    parentKernel (parentKernel_conditional hb μ hμ j)

/-- Recording an additional observable of the labelled past preserves the
terminal conditional input kernel. -/
theorem parentObservation_marked_joint {S : Type*} [MeasurableSpace S] {b : ℝ} (hb : 1<b)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (j : ℤ)
    (m : IntervalSource → S) (hm : Measurable[wholePast b j] m) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let s z := (parentObservation b j z,m z)
    P.map (fun z => (s z,timeInput j z)) = P.map s ⊗ₘ parentKernel.comap Prod.fst measurable_fst := by
  intro P s
  exact conditional_sampling P (wholePast_le b j) s ((parentObservation_wholePast b j).prodMk hm)
    _ (timeInput_measurable j) _ (parentKernel_conditional hb μ hμ j)

end Takagi.Prof