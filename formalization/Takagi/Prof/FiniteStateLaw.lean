import Takagi.Prof.PLBasic
import Takagi.FiniteStateLaw
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindow
import Takagi.LabelConditioning
import Takagi.Prof.PastWindowMass

/-! Regular conditional law of the actual input given the finite past.
The observed state retains the phase, all cuts from the start of the
window onwards, and every digit and half-period label in the window. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

def finiteObservation (b : ℝ) (j : ℤ) (n : ℕ) (z : IntervalSource) : FiniteObservation n :=
  (wordParameter b j (j-n) z,fun i => trajectoryLabel b (j-n+i.val) z)

theorem measurable_finiteObservation (b : ℝ) (j : ℤ) (n : ℕ) : Measurable (finiteObservation b j n) := by
  apply Measurable.prodMk
  · exact (timePhase_measurable _ _).prodMk (measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply (i+1)).comp (futureDrivers_law b (j-n)).measurable).comp measurable_snd)
  · exact measurable_pi_lambda _ fun i => (timeDigit_measurable _ _).prodMk (timePiece_measurable _ _)

def observedInterval (b : ℝ) {n : ℕ} (s : FiniteObservation n) :=
  terminalInterval b s.1 (labelExtension s.2) n

private theorem wordInterval_unit (b : ℝ) (V : PhaseSpace) (w : List CutLabel) :
    wordInterval b V w ⊆ Ico 0 1 := by
  cases w with
  | nil => exact Subset.rfl
  | cons c w => exact fun x hx => ⟨(le_max_left _ _).trans hx.1,hx.2.trans_le (min_le_left _ _)⟩

private theorem measurable_observed_membership (b : ℝ) (n : ℕ) :
    MeasurableSet {v : FiniteObservation n × ℝ | v.2 ∈ observedInterval b v.1} := by
  let L (s : FiniteObservation n) := (wordBounds b s.1.1 (parameterWord s.1 (labelExtension s.2) n)).1
  let R (s : FiniteObservation n) := (wordBounds b s.1.1 (parameterWord s.1 (labelExtension s.2) n)).2
  have mL : Measurable L := measurable_from_prod_countable fun d => (measurable_terminal_bounds b (labelExtension d) n).1
  have mR : Measurable R := measurable_from_prod_countable fun d => (measurable_terminal_bounds b (labelExtension d) n).2
  exact (measurableSet_le (mL.comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (mR.comp measurable_fst))

def observedLengthKernel (b : ℝ) (n : ℕ) : Kernel (FiniteObservation n) ℝ where
  toFun s := volume.restrict (observedInterval b s)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A mA => ?_
    have test := (measurable_snd mA).inter (measurable_observed_membership b n)
    have h := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) test
    simpa only [Measure.restrict_apply mA] using h

instance observedLengthKernel_finite (b : ℝ) (n : ℕ) : IsFiniteKernel (observedLengthKernel b n) := by
  refine ⟨1,by simp,fun s => ?_⟩
  change (volume.restrict (observedInterval b s)) univ ≤ 1
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (wordInterval_unit _ _ _)).trans (by simp)

private theorem cutStack_congr (a : ℕ → ℝ) (d e : ℕ → ℤ × ℤ) (n : ℕ) (h : ∀ i<n, d i=e i) :
    cutStack a d n=cutStack a e n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cutStack, h n (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

theorem observedInterval_trajectory (b : ℝ) (j : ℤ) (n : ℕ) (z : IntervalSource) :
    observedInterval b (finiteObservation b j n z)=pastInterval b j z n := by
  let l := j-(n:ℤ)
  have last : l+n=j := by dsimp [l]; omega
  have cuts : (fun i => unitRep ((finiteObservation b j n z).1.2 i))=(fun i : ℕ => timeCut b (l+i) z) := funext (futureDrivers_cut b l z)
  have rec := pastStack_chronological b z l n
  rw [last] at rec
  change wordInterval b (timePhase b j z) (cutStack _ _ n)=wordInterval b (timePhase b j z) _
  rw [rec,cuts]
  apply congrArg; apply cutStack_congr
  intro i hi
  simp only [finiteObservation,labelExtension,dif_pos hi]; rfl

/-- At fixed finite history, normalized Lebesgue measure on the explicit
interval is a version of the conditional distribution of the input. -/
theorem finiteObservation_condDistrib {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) (n : ℕ) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let X := finiteObservation b j n
    ∀ᵐ s ∂P.map X, normalizedKernel (observedLengthKernel b n) s=condDistrib (timeInput j) X P s := by
  intro P X
  let l := j-(n:ℤ)
  let m := (μ : Measure PhaseSpace).prod cutPathLaw
  let c := (ENNReal.ofReal b⁻¹)^n
  let κ := observedLengthKernel b n
  let M := Measure.sum (fun i : FiniteLabel n => m.map (fun v => (v,i)))
  have mX := measurable_finiteObservation b j n
  have h := countable_label_joint P m (fun z => (X z).1) (measurable_fst.comp mX)
    (fun z => (X z).2) (measurable_snd.comp mX) (timeInput j) (timeInput_measurable j) κ c
  have joint : P.map (fun z => (X z,timeInput j z))=(c • M) ⊗ₘ κ := by
    apply h
    intro d H mH
    have old := finite_past_disintegration hb μ hμ l (labelExtension d) n H mH
    dsimp only at old
    rw [show l+n=j by dsimp [l]; omega] at old
    have labels : {z | (X z).2=d}=matchesAt b l (labelExtension d) n := by
      ext z; change ((X z).2=d) ↔ _
      constructor
      · intro same i hi
        simpa [labelExtension,hi] using congrFun same ⟨i,hi⟩
      · intro all
        funext i
        simpa [labelExtension,i.isLt] using all i i.isLt
    rw [labels]
    convert old using 1
    congr 1
    apply lintegral_congr; intro p
    change (volume.restrict (terminalInterval b p (labelExtension d) n)) (Prod.mk p ⁻¹' H)=_
    rw [Measure.restrict_apply (measurable_prodMk_left mH),inter_comm]
  apply condDistrib_ae_eq_of_measure_eq_compProd mX (timeInput_measurable j)
  have norm := normalize_compProd (c • M) κ
  rw [←joint,Measure.fst_map_prodMk (timeInput_measurable j)] at norm
  exact norm

theorem finiteObservation_condExp {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) (n : ℕ) (A : Set ℝ) (mA : MeasurableSet A) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let X := finiteObservation b j n
    ∀ᵐ z ∂P, (P[(timeInput j ⁻¹' A).indicator (fun _ => (1:ℝ))|MeasurableSpace.comap X inferInstance]) z =
      (volume (pastInterval b j z n ∩ A)).toReal/(volume (pastInterval b j z n)).toReal := by
  intro P X
  have mX := measurable_finiteObservation b j n
  have h := (ae_of_ae_map mX.aemeasurable (finiteObservation_condDistrib hb μ hμ j n))
  have g := condDistrib_ae_eq_condExp (μ := P) mX (timeInput_measurable j) mA
  filter_upwards [h,g] with z eq exp
  rw [←exp,←eq]
  change (((volume.restrict (observedInterval b (X z))) univ)⁻¹ *
    (volume.restrict (observedInterval b (X z))) A).toReal=_
  rw [Measure.restrict_apply_univ,Measure.restrict_apply mA,observedInterval_trajectory,inter_comm,
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
end Takagi.Prof