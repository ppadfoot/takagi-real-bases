import Takagi.Prof.PLBasic
import Takagi.StationaryCoding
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

/-! Construction of the stationary interval coding from the phase law
itself, including the affine relation between the two conditional cells
at successive times. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

theorem finiteObservation_shift (b : ℝ) (j : ℤ) (n : ℕ) (z : IntervalSource) :
    finiteObservation b j n (intervalShift z)=finiteObservation b (j+1) n z := by
  have cut (k : ℤ) : timeCut b k (intervalShift z)=timeCut b (k+1) z := rfl
  have digit (k : ℤ) : timeDigit b k (intervalShift z)=timeDigit b (k+1) z := rfl
  have piece (k : ℤ) : timePiece b k (intervalShift z)=timePiece b (k+1) z := by
    unfold timePiece; rw [timePhase_translates]; rfl
  refine Prod.ext (Prod.ext (timePhase_translates b j z) (funext fun i => ?_)) (funext fun i => ?_)
  · change futureDrivers b (j-n) (intervalShift z).2 (i+1)=futureDrivers b (j+1-n) z.2 (i+1)
    rw [←(unitRep_spec (futureDrivers b (j-n) _ _)).2,←(unitRep_spec (futureDrivers b (j+1-n) _ _)).2]
    congr 1; rw [futureDrivers_cut,futureDrivers_cut,cut]; congr 1; omega
  · change trajectoryLabel b (j-n+i.val) (intervalShift z)=trajectoryLabel b (j+1-n+i.val) z
    unfold trajectoryLabel; rw [digit,piece,show j-n+(i.val:ℤ)+1=j+1-n+i.val by ring]

theorem parentObservation_shift (b : ℝ) (j : ℤ) (z : IntervalSource) :
    parentObservation b j (intervalShift z)=parentObservation b (j+1) z := by
  have E (n) : timeBounds b j (intervalShift z) n=timeBounds b (j+1) z n :=
    congrArg (finiteBounds b) (finiteObservation_shift b j n z)
  unfold parentObservation pastLeft pastRight
  simp only [timePhase_translates,E]; rfl

def parentLeft {b : ℝ} (s : LabelledParent b) := s.1.2.val.1
def parentRight {b : ℝ} (s : LabelledParent b) := s.1.2.val.2
def branchOffset {b : ℝ} (s : LabelledParent b) := (s.2.val.1:ℝ)-s.1.1.2
def parentPhase {b : ℝ} (s : LabelledParent b) := s.1.1.1

theorem labelledKernel_cell {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let s := labelledObservation hb j
    ∀ᵐ z ∂P, labelledKernel b (s z)=(ENNReal.ofReal (parentRight (s z)-parentLeft (s z)))⁻¹ •
      volume.restrict (Icc ((parentLeft (s (intervalShift z))+branchOffset (s z))/b)
        ((parentRight (s (intervalShift z))+branchOffset (s z))/b)) := by
  intro P s
  filter_upwards [pastEndpoints_positive hb μ hμ j,pastEndpoints_positive hb μ hμ (j+1)] with z p q
  let d := timeOffset b j z
  let K := {x : ℝ | labelTest b (parentObservation b j z) x=trajectoryLabel b j z}
  have mK : MeasurableSet K :=
    measurableSet_eq_fun ((measurable_labelTest b).comp measurable_prodMk_left) measurable_const
  have E (k : ℤ) (h : pastLeft b k z<pastRight b k z) :
      (parentObservation b k z).2.val=(pastLeft b k z,pastRight b k z) := by
    obtain ⟨hl,hr,_⟩ := pastEndpoints_geometry (zero_lt_one.trans hb) k z
    change (makeInterval _).val=_
    simp only [makeInterval,dif_pos (show 0≤pastLeft b k z ∧ pastLeft b k z<pastRight b k z ∧ pastRight b k z≤1 from ⟨hl,h,hr⟩)]
  let L := pastLeft b j z
  let R := pastRight b j z
  let L' := pastLeft b (j+1) z
  let R' := pastRight b (j+1) z
  have eq : (K ∩ Icc L R : Set ℝ) =ᵐ[(volume : Measure ℝ)] Icc ((L'+d)/b) ((R'+d)/b) := by
    have mp : Measure.QuasiMeasurePreserving (fun x : ℝ => b*x-d) volume volume :=
      (measurePreserving_add_right (volume : Measure ℝ) (-d)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (zero_lt_one.trans hb).ne')
    filter_upwards [survivingInterval_ae_closed (zero_lt_one.trans hb) j z,
      mp.ae (survivingInterval_ae_closed (zero_lt_one.trans hb) (j+1) z)] with x a c
    have step := survivingInterval_child (zero_lt_one.trans hb) j z x
    change (x ∈ survivingInterval b j z)=(x ∈ Icc L R) at a
    change (b*x-d ∈ survivingInterval b (j+1) z)=(b*x-d ∈ Icc L' R') at c
    have test : x∈K ↔ ⌊b*x+timeCut b j z⌋=timeDigit b j z ∧
        pidx (unitRep (timePhase b j z 0)+x)=timePiece b j z := Prod.ext_iff
    have aff : b*x-d ∈ Icc L' R' ↔ x ∈ Icc ((L'+d)/b) ((R'+d)/b) := by
      simp only [mem_Icc,div_le_iff₀ (zero_lt_one.trans hb),le_div_iff₀ (zero_lt_one.trans hb)]
      rw [mul_comm x b]; constructor <;> rintro ⟨f,g⟩ <;> constructor <;> linarith
    apply propext
    change x∈K ∧ x∈Icc L R ↔ x∈Icc ((L'+d)/b) ((R'+d)/b)
    rw [←aff,←c,←a,test,step,and_comm]
  change ((ENNReal.ofReal (_-_) )⁻¹ • (volume.restrict
    (Icc (parentObservation b j z).2.val.1 (parentObservation b j z).2.val.2))).restrict K =
    (ENNReal.ofReal (_-_))⁻¹ • volume.restrict
      (Icc (((parentObservation b j (intervalShift z)).2.val.1+d)/b)
        (((parentObservation b j (intervalShift z)).2.val.2+d)/b))
  rw [parentObservation_shift,E j p,E (j+1) q,Measure.restrict_smul,Measure.restrict_restrict mK,
    Measure.restrict_congr_set eq]
  rfl

/-- All input data of the entropy formula, constructed from any
stationary phase probability and the random-cut dynamics. -/
def trajectoryCoding {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    StationaryIntervalCoding P intervalShift (labelReference b (P.map (parentObservation b 0)))
      (labelledKernel b) (unlabelledKernel b) (labelledObservation hb 0) (timeInput 0) parentPhase b where
  ms := measurable_labelledObservation _ _
  my := timeInput_measurable _
  mV := measurable_fst.comp (measurable_fst.comp measurable_fst)
  joint := labelledObservation_joint hb μ hμ 0
  dominated := labelledKernel_dominated b
  left := parentLeft
  right := parentRight
  mleft := measurable_fst.comp (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
  mright := measurable_snd.comp (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
  endpoints a := a.1.2.property
  parent _ := rfl
  offset := branchOffset
  next := Eventually.of_forall fun z => by
    have N := time_branch (zero_lt_one.trans hb).ne' 0 z
    exact ⟨(timePhase_translates b 0 z).trans N.2,N.1⟩
  cell := labelledKernel_cell hb μ hμ 0

end Takagi.Prof