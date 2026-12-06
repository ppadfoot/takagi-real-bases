import Takagi.SimilarityEntropy

/-! Mapping the conditional input simultaneously with its state. This
transports both the sampling law and each branch mass to a new observable. -/
noncomputable section
namespace Takagi
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
variable {S Y E : Type*} [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace E]

def observableKernel (κ : Kernel S Y) [IsSFiniteKernel κ]
    (F : S × Y → E) (mf : Measurable F) : Kernel S E where
  toFun s := (κ s).map (fun y => F (s,y))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun U mU => ?_
    have eq (s : S) := Measure.map_apply (μ := κ s) (mf.comp (measurable_prodMk_left (x := s))) mU
    change Measurable (fun s => (Measure.map (fun y => F (s,y)) (κ s)) U)
    convert Kernel.measurable_kernel_prodMk_left (κ := κ) (mf mU) using 1
    funext s
    exact eq s

instance observableKernel_finite (κ : Kernel S Y) [IsFiniteKernel κ] (F : S × Y → E) (mf : Measurable F) :
    IsFiniteKernel (observableKernel κ F mf) := by
  obtain ⟨C,c,bdd⟩ := IsFiniteKernel.exists_univ_le (κ := κ)
  refine ⟨C,c,fun s => ?_⟩
  exact (Measure.map_apply (mf.comp (measurable_prodMk_left (x := s))) MeasurableSet.univ).le.trans (bdd s)

instance observableKernel_markov (κ : Kernel S Y) [IsMarkovKernel κ] (F : S × Y → E) (mf : Measurable F) :
    IsMarkovKernel (observableKernel κ F mf) :=
  ⟨fun s => isProbabilityMeasure_map (mf.comp measurable_prodMk_left).aemeasurable⟩

theorem observableKernel_mono (κ ν : Kernel S Y) [IsSFiniteKernel κ] [IsSFiniteKernel ν]
    (dom : ∀ s, κ s≤ν s) (F : S × Y → E) (mf : Measurable F) (s : S) :
    observableKernel κ F mf s ≤ observableKernel ν F mf s := by
  apply Measure.le_iff.2
  intro U mU
  exact (Measure.map_apply (mf.comp (measurable_prodMk_left (x := s))) mU).le.trans
    ((dom s _).trans (Measure.map_apply (mf.comp (measurable_prodMk_left (x := s))) mU).ge)

theorem observableKernel_univ (κ : Kernel S Y) [IsSFiniteKernel κ] (F : S × Y → E) (mf : Measurable F) (s : S) :
    observableKernel κ F mf s univ=κ s univ := by
  exact Measure.map_apply_of_aemeasurable (mf.comp measurable_prodMk_left).aemeasurable MeasurableSet.univ

theorem observableKernel_joint {X : Type*} [MeasurableSpace X] (μ : Measure X) (m : Measure S) [SFinite m]
    (κ : Kernel S Y) [IsFiniteKernel κ] (s : X → S) (y : X → Y) (ms : Measurable s) (my : Measurable y)
    (joint : μ.map (fun x => (s x,y x))=m ⊗ₘ κ) (F : S × Y → E) (mf : Measurable F) :
    μ.map (fun x => (s x,F (s x,y x)))=m ⊗ₘ observableKernel κ F mf := by
  let G (z : S × Y) := (z.1,F z)
  have mg : Measurable G := measurable_fst.prodMk mf
  change μ.map (G ∘ (fun x => (s x,y x)))=_
  rw [←Measure.map_map mg (ms.prodMk my),joint]
  ext U mU
  rw [Measure.map_apply mg mU,Measure.compProd_apply (mg mU),Measure.compProd_apply mU]
  apply lintegral_congr
  intro a
  exact (Measure.map_apply (mf.comp measurable_prodMk_left) (measurable_prodMk_left mU)).symm

end Takagi
