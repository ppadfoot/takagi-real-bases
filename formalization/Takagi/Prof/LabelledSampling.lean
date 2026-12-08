import Takagi.Prof.PLBasic
import Takagi.LabelledSampling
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

/-! The finite digit and half-period labels split the parent length
kernel. Its labelled joint law is still a finite measure. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

def labelSet (b : ℝ) := (Finset.Icc (0:ℤ) ⌈b⌉).product (Finset.Icc (-(PLProfile.N:ℤ)) PLProfile.N)
abbrev IntervalLabel (b : ℝ) := ↥(labelSet b)
abbrev LabelledParent (b : ℝ) := ParentObservation × IntervalLabel b

noncomputable def sampleLabel {b : ℝ} (hb : 1<b) (j : ℤ) (z : IntervalSource) : IntervalLabel b :=
  ⟨trajectoryLabel b j z,by
    obtain ⟨d,D,k,K⟩ := timeLabel_bounds hb j z
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨d,D⟩,Finset.mem_Icc.2 ⟨k,K⟩⟩⟩

theorem measurable_sampleLabel {b : ℝ} (hb : 1<b) (j : ℤ) : Measurable (sampleLabel hb j) :=
  ((timeDigit_measurable _ _).prodMk (timePiece_measurable _ _)).subtype_mk

def labelTest (b : ℝ) (p : ParentObservation) (x : ℝ) : ℤ × ℤ :=
  (⌊b*x+p.1.2⌋,pidx (unitRep (p.1.1 0)+x))

theorem measurable_labelTest (b : ℝ) : Measurable (fun z : ParentObservation × ℝ => labelTest b z.1 z.2) := by
  have P : Measurable (fun z : ParentObservation × ℝ => z.1.1.1 0) :=
    (measurable_pi_apply 0).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have C : Measurable (fun z : ParentObservation × ℝ => z.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  exact (((measurable_const.mul measurable_snd).add C).floor).prodMk
    (measurable_pidx.comp ((unitRep_preserving.measurable.comp P).add measurable_snd))

noncomputable def labelledObservation {b : ℝ} (hb : 1<b) (j : ℤ) (z : IntervalSource) : LabelledParent b :=
  (parentObservation b j z,sampleLabel hb j z)

theorem measurable_labelledObservation {b : ℝ} (hb : 1<b) (j : ℤ) : Measurable (labelledObservation hb j) :=
  ((parentObservation_wholePast b j).mono (wholePast_le b j) le_rfl).prodMk (measurable_sampleLabel hb j)

noncomputable def unlabelledKernel (b : ℝ) : Kernel (LabelledParent b) ℝ := parentKernel.comap Prod.fst measurable_fst
instance (b : ℝ) : IsMarkovKernel (unlabelledKernel b) := by unfold unlabelledKernel; infer_instance

noncomputable def labelledKernel (b : ℝ) : Kernel (LabelledParent b) ℝ where
  toFun s := (unlabelledKernel b s).restrict {x | labelTest b s.1 x=s.2.val}
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A mA => ?_
    have test : MeasurableSet {z : LabelledParent b × ℝ | z.2∈A ∧ labelTest b z.1.1 z.2=z.1.2.val} :=
      (measurable_snd mA).inter (measurableSet_eq_fun
        ((measurable_labelTest b).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))
    simpa only [Measure.restrict_apply mA] using (Kernel.measurable_kernel_prodMk_left (κ := unlabelledKernel b) test)

theorem labelledKernel_dominated (b : ℝ) (s : LabelledParent b) : labelledKernel b s≤unlabelledKernel b s :=
  Measure.restrict_le_self

instance (b : ℝ) : IsFiniteKernel (labelledKernel b) := by
  refine ⟨1,by simp,fun s => ?_⟩
  exact ((labelledKernel_dominated b s) univ).trans prob_le_one

noncomputable def labelReference (b : ℝ) (m : Measure ParentObservation) : Measure (LabelledParent b) :=
  Measure.sum (fun i : IntervalLabel b => m.map (fun v => (v,i)))

instance (b : ℝ) (m : Measure ParentObservation) [IsFiniteMeasure m] : IsFiniteMeasure (labelReference b m) := by
  unfold labelReference; infer_instance

theorem labelledObservation_joint {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let m := P.map (parentObservation b j)
    P.map (fun z => (labelledObservation hb j z,timeInput j z)) = labelReference b m ⊗ₘ labelledKernel b := by
  intro P m
  let p := parentObservation b j
  let d := sampleLabel hb j
  let y := timeInput j
  have mp := (parentObservation_wholePast b j).mono (wholePast_le b j) le_rfl
  have my := timeInput_measurable j
  have J := parentObservation_joint hb μ hμ j
  change P.map (fun z => (p z,y z))=m ⊗ₘ parentKernel at J
  have law := countable_label_joint P m p mp d (measurable_sampleLabel hb j) y my (labelledKernel b) 1
  simp only [one_smul,one_mul] at law
  apply law
  intro i H mH
  let E := {v : ParentObservation × ℝ | labelTest b v.1 v.2=i.val} ∩ H
  have mE : MeasurableSet E := (measurableSet_eq_fun (measurable_labelTest b) measurable_const).inter mH
  have eq : {z | d z=i} ∩ (fun z => (p z,y z)) ⁻¹' H=(fun z => (p z,y z)) ⁻¹' E := by
    ext z; change ((d z=i) ∧ _) ↔ (labelTest b (p z) (y z)=i.val ∧ _)
    exact and_congr Subtype.ext_iff Iff.rfl
  rw [eq,←Measure.map_apply (mp.prodMk my) mE,J,Measure.compProd_apply mE]
  apply lintegral_congr; intro v
  change parentKernel v (Prod.mk v ⁻¹' E)=(parentKernel v).restrict _ (Prod.mk v ⁻¹' H)
  rw [Measure.restrict_apply (measurable_prodMk_left mH),inter_comm]; rfl

end Takagi.Prof