import Takagi.StationaryInformation
import Takagi.DiagonalAverages
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The law of a realized branch is the state measure times its subprobability
kernel. The finite label may be recorded in the state: use counting measure
on labels with the unlabelled state law, and the weighted branch kernel.
This retains the correct weights in both conditional entropies. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

variable {X S E : Type*} [MeasurableSpace X] [MeasurableSpace S] [MetricSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [HasBesicovitchCovering E]

def scaleInfo (ρ ν : Kernel S E) (s : X → S) (Z : X → E) (r : ℕ → ℝ) (n : ℕ) (x : X) :=
  branchBallInfo (ρ (s x)) (ν (s x)) (Z x) (r n)

def limitingInfo (ρ ν : Kernel S E) (s : X → S) (Z : X → E) (r : ℕ → ℝ) (x : X) :=
  liminf (fun n => scaleInfo ρ ν s Z r n x) atTop

/-- At the joint state and observation law, the limiting information equals
the negative log of the conditional branch probability at the observed point. -/
theorem limitingInfo_eq_posterior (ρ ν : Kernel S E) [IsFiniteKernel ρ] [IsMarkovKernel ν]
    (dom : ∀ s, ρ s≤ν s) {r : ℕ → ℝ} (small : Tendsto r atTop (𝓝[>] 0)) (s : S) :
    ∀ᵐ y ∂ρ s, liminf (fun n => branchBallInfo (ρ s) (ν s) y (r n)) atTop =
      -Real.log (((ρ s).rnDeriv (ν s) y).toReal) := by
  filter_upwards [branchBallInfo_tendsto (Measure.absolutelyContinuous_of_le (dom s))] with y H
  exact (H.comp small).liminf_eq

set_option maxHeartbeats 850000 in
/-- Both the pointwise convergence and the integrable domination are deduced
from the actual branch law and differentiation of measures. -/
theorem realized_branch_information {μ : Measure X} [IsProbabilityMeasure μ] (m : Measure S) [IsFiniteMeasure m]
    (ρ ν : Kernel S E) [IsFiniteKernel ρ] [IsMarkovKernel ν] (dom : ∀ s, ρ s≤ν s)
    (s : X → S) (Z : X → E) (ms : Measurable s) (mz : Measurable Z)
    (joint : μ.map (fun x => (s x,Z x))=m ⊗ₘ ρ)
    {R : ℝ} (r : ℕ → ℝ) (hr : ∀ n, 0<r n ∧ r n≤R) (small : Tendsto r atTop (𝓝[>] 0)) :
    let F := scaleInfo ρ ν s Z r
    let g := limitingInfo ρ ν s Z r
    (∀ n, Measurable (F n)) ∧ Measurable g ∧
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) ∧
    ∃ D : X → ℝ, Measurable D ∧ Integrable D μ ∧ ∀ᵐ x ∂μ, ∀ n, |F n x|≤D x := by
  intro F g
  let obs (x : X) := (s x,Z x)
  let J (n : ℕ) (z : S × E) := branchBallInfo (ρ z.1) (ν z.1) z.2 (r n)
  have mo : Measurable obs := ms.prodMk mz
  have mj (n : ℕ) : Measurable (J n) := measurable_branchBallInfo ρ ν (r n)
  have mf (n : ℕ) : Measurable (F n) := (mj n).comp mo
  refine ⟨mf,Measurable.liminf mf,?_,?_⟩
  · have each (a : S) : ∀ᵐ y ∂ρ a, ∃ l : ℝ, Tendsto (fun n => J n (a,y)) atTop (𝓝 l) :=
      (branchBallInfo_tendsto (Measure.absolutelyContinuous_of_le (dom a))).mono (fun y h => ⟨_,h.comp small⟩)
    have mconv := measurableSet_exists_tendsto (l := atTop) mj
    have H := Measure.ae_compProd_of_ae_ae (μ := m) mconv (Eventually.of_forall each)
    rw [←joint,ae_map_iff mo.aemeasurable mconv] at H
    filter_upwards [H] with x hx
    obtain ⟨l,lim⟩ := hx
    change Tendsto (fun n => F n x) atTop (𝓝 (liminf (fun n => F n x) atTop))
    change Tendsto (fun n => F n x) atTop (𝓝 l) at lim
    rwa [lim.liminf_eq]
  · obtain ⟨D,mD,iD,bound⟩ := branchBallInfo_dominated m ρ ν dom r hr
    have mb : MeasurableSet {z | ∀ n, |J n z|≤D z} := by
      simp only [setOf_forall]; exact MeasurableSet.iInter fun n => measurableSet_le
        (continuous_abs.measurable.comp (mj n)) mD
    rw [←joint] at iD bound
    rw [ae_map_iff mo.aemeasurable mb] at bound
    exact ⟨D ∘ obs,mD.comp mo,(integrable_map_measure mD.aestronglyMeasurable mo.aemeasurable).1 iD,bound⟩

end Takagi
