import Takagi.Prof.PLBasic
import Takagi.WordDisintegration
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling

/-! The finite-past conditional interval law on the actual stationary
trajectory, tested jointly against the terminal phase, all future cuts
and the terminal input. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem measurable_stack_tests {Z : Type*} [MeasurableSpace Z] (b : ℝ)
    (a : ℕ → Z → ℝ) (ma : ∀ i, Measurable (a i)) (d : ℕ → ℤ × ℤ)
    (V : Z → PhaseSpace) (mV : Measurable V) (t : Z → ℝ) (mt : Measurable t) (n : ℕ) :
    let w := fun z => cutStack (fun i => a i z) d n
    Measurable (fun z => wordInput b (w z) (t z)) ∧ MeasurableSet {z | t z ∈ wordEvent b (V z) (w z)} ∧
      Measurable (fun z => (wordBounds b (V z) (w z)).1) ∧ Measurable (fun z => (wordBounds b (V z) (w z)).2) := by
  induction n generalizing V with
  | zero => exact ⟨mt,mt measurableSet_Ico,measurable_const,measurable_const⟩
  | succ n ih =>
    let W (z : Z) := branchParentPhase b ⟨a n z,(d n).1,(d n).2⟩ (V z)
    let o (z : Z) := ((d n).1:ℝ)-a n z
    have mo : Measurable o := measurable_const.sub (ma n)
    have mW : Measurable W := by
      apply measurable_pi_lambda; intro i
      exact ((measurable_pi_apply (i-1)).comp mV).sub
        ((AddCircle.continuous_mk' 1).measurable.comp (measurable_const.mul mo))
    let w (z : Z) := cutStack (fun i => a i z) d n
    let x (z : Z) := wordInput b (w z) (t z)
    let v (z : Z) := unitRep (W z 0)
    have mv : Measurable v := unitRep_preserving.measurable.comp ((measurable_pi_apply 0).comp mW)
    obtain ⟨mx,mE,mL,mR⟩ := ih W mW
    have first : Measurable (fun z => b*x z+a n z) := (measurable_const.mul mx).add (ma n)
    have second : Measurable (fun z => pidx (v z+x z)) := measurable_pidx.comp (mv.add mx)
    exact ⟨first.fract,mE.inter ((measurableSet_eq_fun first.floor measurable_const).inter
      (measurableSet_eq_fun second measurable_const)),
      measurable_const.max ((measurable_const.mul (mL.max ((measurable_const (a := pieceStart (d n).2)).sub mv))).sub mo),
      measurable_const.min ((measurable_const.mul (mR.min ((measurable_const (a := pieceStart ((d n).2+1))).sub mv))).sub mo)⟩

def terminalInterval (b : ℝ) (p : WordParameter) (d : ℕ → ℤ × ℤ) (n : ℕ) :=
  wordInterval b p.1 (parameterWord p d n)

theorem measurable_terminal_bounds (b : ℝ) (d : ℕ → ℤ × ℤ) (n : ℕ) :
    Measurable (fun p : WordParameter => (wordBounds b p.1 (parameterWord p d n)).1) ∧
    Measurable (fun p : WordParameter => (wordBounds b p.1 (parameterWord p d n)).2) :=
  (measurable_stack_tests b (fun i (p : WordParameter) => unitRep (p.2 i))
    (fun i => unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
    d Prod.fst measurable_fst (fun _ => 0) measurable_const n).2.2

private theorem word_seed_range (b : ℝ) (V : PhaseSpace) (w : List CutLabel) :
    wordEvent b V w ⊆ Ico 0 1 := by
  induction w generalizing V with
  | nil => exact Subset.rfl
  | cons c w ih => exact fun _ h => ih _ h.1

def matchesAt (b : ℝ) (l : ℤ) (d : ℕ → ℤ × ℤ) (n : ℕ) :=
  {z : IntervalSource | ∀ i<n, trajectoryLabel b (l+i) z=d i}

private theorem parameterWord_length (p : WordParameter) (d : ℕ → ℤ × ℤ) (n : ℕ) :
    (parameterWord p d n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- Full joint finite-window identity. The test H is an arbitrary Borel
set in (terminal phase, whole future cut sequence, terminal input). -/
theorem finite_past_disintegration {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (l : ℤ) (d : ℕ → ℤ × ℤ) (n : ℕ)
    (H : Set (WordParameter × ℝ)) (mH : MeasurableSet H) :
    let j := l+(n:ℤ)
    intervalSourceLaw (μ : Measure PhaseSpace)
      (matchesAt b l d n ∩ (fun z => (wordParameter b j l z,timeInput j z)) ⁻¹' H) =
      (ENNReal.ofReal b⁻¹)^n * ∫⁻ p, volume (terminalInterval b p d n ∩ Prod.mk p ⁻¹' H)
        ∂(μ : Measure PhaseSpace).prod cutPathLaw := by
  intro j
  let P := (μ : Measure PhaseSpace).prod cutPathLaw
  let Q := {v : WordParameter × ℝ | v.2 ∈ wordEvent b v.1.1 (parameterWord v.1 d n) ∧
    (v.1,wordInput b (parameterWord v.1 d n) v.2) ∈ H}
  have T := measurable_stack_tests b (fun i (v : WordParameter × ℝ) => unitRep (v.1.2 i))
    (fun i => unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
    d (fun v => v.1.1) (measurable_fst.comp measurable_fst) Prod.snd measurable_snd n
  have mQ : MeasurableSet Q := T.2.1.inter ((measurable_fst.prodMk T.1) mH)
  have pres := parameter_seed_law μ hμ j l
  have b0 := zero_lt_one.trans hb
  have eq : (matchesAt b l d n ∩ (fun z => (wordParameter b j l z,timeInput j z)) ⁻¹' H) =
      (fun z => (wordParameter b j l z,timeInput l z)) ⁻¹' Q := by
    ext z
    let p := wordParameter b j l z
    have w : parameterWord p d n=cutStack (fun i => timeCut b (l+i) z) d n := by
      have all : (fun i => unitRep (p.2 i))=(fun i : ℕ => timeCut b (l+i) z) := funext (futureDrivers_cut b l z)
      unfold parameterWord; rw [all]
    change ((_ ∧ (p,timeInput j z) ∈ H) ↔ (_ ∧ (p,wordInput b (parameterWord p d n) _) ∈ H))
    rw [w,wordInput_trajectory b0.ne']
    exact and_congr (labels_iff_wordEvent b0.ne' l z d n).symm Iff.rfl
  rw [eq,pres.measure_preimage mQ.nullMeasurableSet,Measure.prod_apply mQ]
  have fibre (p : WordParameter) : (volume.restrict (Ico (0:ℝ) 1)) (Prod.mk p ⁻¹' Q) =
      (ENNReal.ofReal b⁻¹)^n * volume (terminalInterval b p d n ∩ Prod.mk p ⁻¹' H) := by
    rw [Measure.restrict_apply (measurable_prodMk_left mQ),inter_eq_left.2
      (show Prod.mk p ⁻¹' Q ⊆ Ico (0:ℝ) 1 from fun _ h => word_seed_range b _ _ h.1)]
    simpa only [parameterWord_length] using finite_word_mass b0 p.1 (parameterWord p d n) (Prod.mk p ⁻¹' H)
  simp_rw [fibre]
  exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

end Takagi.Prof