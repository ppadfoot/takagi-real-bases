import Takagi.Prof.PLBasic
import Takagi.PastEndpoints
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

/-! Measurable endpoints of the surviving interval and its exact
parent-to-child recursion. The use of closed endpoints in kernels is
legitimate even when the half-open cells have a closed limit. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory

noncomputable abbrev wholePast (b : ℝ) (j : ℤ) := ⨆ n, pastFiltration b j n

theorem wholePast_le (b : ℝ) (j : ℤ) : wholePast b j ≤ (inferInstance : MeasurableSpace IntervalSource) :=
  iSup_le (pastFiltration b j).le

noncomputable def finiteBounds (b : ℝ) {n : ℕ} (a : FiniteObservation n) :=
  wordBounds b a.1.1 (parameterWord a.1 (labelExtension a.2) n)

theorem measurable_finiteBounds (b : ℝ) (n : ℕ) : Measurable (finiteBounds b (n := n)) :=
  (measurable_from_prod_countable fun d => (measurable_terminal_bounds b (labelExtension d) n).1).prodMk
    (measurable_from_prod_countable fun d => (measurable_terminal_bounds b (labelExtension d) n).2)

def timeBounds (b : ℝ) (j : ℤ) (z : IntervalSource) (n : ℕ) :=
  finiteBounds b (finiteObservation b j n z)

def pastLeft (b : ℝ) (j : ℤ) (z : IntervalSource) := ⨆ n, (timeBounds b j z n).1
def pastRight (b : ℝ) (j : ℤ) (z : IntervalSource) := ⨅ n, (timeBounds b j z n).2
def survivingInterval (b : ℝ) (j : ℤ) (z : IntervalSource) := ⋂ n, pastInterval b j z n

theorem pastEndpoints_measurable (b : ℝ) (j : ℤ) :
    Measurable[wholePast b j] (pastLeft b j) ∧ Measurable[wholePast b j] (pastRight b j) := by
  have H (n : ℕ) : Measurable[wholePast b j] (fun z => timeBounds b j z n) :=
    ((measurable_finiteBounds b n).comp (Measurable.of_comap_le (show pastFiltration b j n ≤wholePast b j from le_iSup _ _)))
  exact ⟨Measurable.iSup fun n => (H n).fst,Measurable.iInf fun n => (H n).snd⟩

theorem pastInterval_as_Ico (b : ℝ) (j : ℤ) (z : IntervalSource) (n : ℕ) :
    pastInterval b j z n=Ico (timeBounds b j z n).1 (timeBounds b j z n).2 :=
  (observedInterval_trajectory b j n z).symm

theorem timeInput_mem_past {b : ℝ} (hb : 0<b) (j : ℤ) (z : IntervalSource) (n : ℕ) :
    timeInput j z ∈ pastInterval b j z n := by
  simpa only [add_zero] using (pastInterval_iff hb j z n 0).2 (by
    simp only [mul_zero,add_zero]
    exact ⟨fun h _ => (unitRep_spec _).1,fun _ _ _ => rfl⟩)

theorem pastEndpoints_geometry {b : ℝ} (hb : 0<b) (j : ℤ) (z : IntervalSource) :
    0≤pastLeft b j z ∧ pastRight b j z≤1 ∧
    Ioo (pastLeft b j z) (pastRight b j z) ⊆ survivingInterval b j z ∧
    survivingInterval b j z ⊆ Icc (pastLeft b j z) (pastRight b j z) := by
  let L (n : ℕ) := (timeBounds b j z n).1
  let R (n : ℕ) := (timeBounds b j z n).2
  have P (n : ℕ) : L n ≤ timeInput j z ∧ timeInput j z < R n := by
    have mem := timeInput_mem_past hb j z n
    rwa [pastInterval_as_Ico] at mem
  have ub : BddAbove (range L) := ⟨_,forall_mem_range.2 fun i => (P i).1⟩
  have lb : BddBelow (range R) := ⟨_,forall_mem_range.2 fun i => (P i).2.le⟩
  refine ⟨le_ciSup ub 0,ciInf_le lb 0,?_,?_⟩
  · intro y hy
    apply mem_iInter.2; intro n
    rw [pastInterval_as_Ico]; exact ⟨(le_ciSup ub n).trans hy.1.le,hy.2.trans_le (ciInf_le lb n)⟩
  · intro y hy
    have H (n : ℕ) : L n≤y ∧ y<R n := by
      have h := mem_iInter.1 hy n; rwa [pastInterval_as_Ico] at h
    exact ⟨ciSup_le fun n => (H n).1,le_ciInf fun n => (H n).2.le⟩

theorem survivingInterval_ae_closed {b : ℝ} (hb : 0<b) (j : ℤ) (z : IntervalSource) :
    survivingInterval b j z =ᵐ[(volume : Measure ℝ)] Icc (pastLeft b j z) (pastRight b j z) := by
  obtain ⟨_,_,a,c⟩ := pastEndpoints_geometry hb j z
  filter_upwards [Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := pastLeft b j z) (b := pastRight b j z)] with y h
  exact propext ⟨fun hy => c hy,fun hy => a (Eq.mpr h hy)⟩

theorem pastEndpoints_positive {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) : ∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace),
    pastLeft b j z < pastRight b j z := by
  filter_upwards [pastInterval_positive_length hb μ hμ j] with z h
  change 0<volume (survivingInterval b j z) at h
  rw [measure_congr (survivingInterval_ae_closed (zero_lt_one.trans hb) j z),Real.volume_Icc,ENNReal.ofReal_pos] at h
  linarith

/-- Entire past at j+1 pulled back to the input at j. The new digit and
piece tests are exactly the two coordinate cuts of the branch. -/
theorem survivingInterval_child {b : ℝ} (hb : 0<b) (j : ℤ) (z : IntervalSource) (x : ℝ) :
    b*x-timeOffset b j z ∈ survivingInterval b (j+1) z ↔ x ∈ survivingInterval b j z ∧
      ⌊b*x+timeCut b j z⌋=timeDigit b j z ∧
      pidx (unitRep (timePhase b j z 0)+x)=timePiece b j z := by
  let u := b*(x-timeInput j z)
  have nx := (time_branch hb.ne' j z).1
  have y : timeInput (j+1) z+u=b*x-timeOffset b j z := by dsimp [u]; rw [nx]; ring
  have px : timeInput j z+u/b=x := by dsimp [u]; field_simp
  have digit : (b*x-timeOffset b j z ∈ Ico 0 1) ↔ ⌊b*x+timeCut b j z⌋=timeDigit b j z := by
    rw [Int.floor_eq_iff]; change _ ≤ _ ∧ _ < _ ↔ _
    dsimp [timeOffset]; constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith
  have step (n : ℕ) := pastInterval_step hb (j+1) z n u
  simp only [add_sub_cancel_right,y,px,digit] at step
  constructor
  · intro h
    have S (n : ℕ) := (step n).1 (mem_iInter.1 h (n+1))
    exact ⟨mem_iInter.2 fun n => (S n).2.1,(S 0).1,(S 0).2.2⟩
  · rintro ⟨h,d,k⟩
    apply mem_iInter.2; intro n
    cases n with
    | zero => exact digit.2 d
    | succ n => exact (step n).2 ⟨d,mem_iInter.1 h n,k⟩

end Takagi.Prof