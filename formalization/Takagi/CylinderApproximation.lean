import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! Approximation of events on a measured base times a path space by
events using the base and only finitely many path coordinates. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff

variable {B I E : Type*} [mB : MeasurableSpace B] [mE : MeasurableSpace E]

private def finiteObservation : Set (Set (B × (I → E))) :=
  {A | MeasurableSet A ∧ ∃ s : Finset I, ∀ (u : B) (v w : I → E),
    (∀ i ∈ s, v i=w i) → ((u,v) ∈ A ↔ (u,w) ∈ A)}

private theorem finiteObservation_dense (μ : Measure (B × (I → E))) [IsFiniteMeasure μ] :
    μ.MeasureDense finiteObservation := by
  classical
  apply Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
  · constructor
    · exact ⟨MeasurableSet.empty,∅,fun _ _ _ _ => Iff.rfl⟩
    · rintro a ⟨ha,s,H⟩
      exact ⟨ha.compl,s,fun u v w e => not_congr (H u v w e)⟩
    · rintro a b ⟨ha,s,H⟩ ⟨hb,t,K⟩
      refine ⟨ha.union hb,s∪t,fun u v w e => or_congr (H u v w ?_) (K u v w ?_)⟩
      · exact fun i hi => e i (Finset.mem_union_left _ hi)
      · exact fun i hi => e i (Finset.mem_union_right _ hi)
  · apply le_antisymm
    · apply sup_le
      · rintro _ ⟨a,ma,rfl⟩
        exact measurableSet_generateFrom ⟨measurable_fst ma,∅,fun _ _ _ _ => Iff.rfl⟩
      · rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup]
        apply iSup_le
        intro i
        rw [MeasurableSpace.comap_comp]
        rintro _ ⟨a,ma,rfl⟩
        refine measurableSet_generateFrom ⟨((measurable_pi_apply i).comp measurable_snd) ma,{i},?_⟩
        intro u v w e
        change v i ∈ a ↔ w i ∈ a
        rw [e i (Finset.mem_singleton_self _)]
    · exact generateFrom_le fun _ h => h.1

/-- Two coupled observations give the same answer to an event when they
can be replaced, without changing that answer, by copies with the same
law agreeing on any specified finite group of input coordinates. -/
theorem ae_agree_of_finite_observations {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Measure (B × (I → E))) [IsFiniteMeasure μ] (A : Set (B × (I → E))) (mA : MeasurableSet A)
    (p q : Ω → B × (I → E))
    (couple : ∀ s : Finset I, ∃ f g : Ω → B × (I → E),
      MeasurePreserving f P μ ∧ MeasurePreserving g P μ ∧
      (p ⁻¹' A =ᵐ[P] f ⁻¹' A) ∧ (q ⁻¹' A =ᵐ[P] g ⁻¹' A) ∧
      ∀ w, (f w).1=(g w).1 ∧ ∀ i ∈ s, (f w).2 i=(g w).2 i) :
    p ⁻¹' A =ᵐ[P] q ⁻¹' A := by
  classical
  apply measure_symmDiff_eq_zero_iff.mp
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos _
  obtain ⟨C,⟨mC,s,depends⟩,small⟩ := (finiteObservation_dense μ).approx A mA
    (measure_ne_top μ _) ((ε:ℝ)/2) (by positivity)
  obtain ⟨f,g,pf,pg,hp,hq,eq⟩ := couple s
  have same : f ⁻¹' C=g ⁻¹' C := by
    ext w
    have H := depends (f w).1 (f w).2 (g w).2 (eq w).2
    change f w ∈ C ↔ g w ∈ C
    simpa only [Prod.mk.eta,show ((f w).1,(g w).2)=g w from Prod.ext (eq w).1 rfl] using H
  have error := measure_symmDiff_le (μ := P) (f ⁻¹' A) (f ⁻¹' C) (g ⁻¹' A)
  rw [←preimage_symmDiff,pf.measure_preimage (mA.symmDiff mC).nullMeasurableSet,same,
    ←preimage_symmDiff,pg.measure_preimage (mC.symmDiff mA).nullMeasurableSet,symmDiff_comm C A] at error
  rw [measure_congr (ae_eq_set_symmDiff hp hq)]
  simp only [bot_eq_zero,zero_add]
  apply error.trans
  calc
    _ ≤ ENNReal.ofReal ((ε:ℝ)/2)+ENNReal.ofReal ((ε:ℝ)/2) := add_le_add small.le small.le
    _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity),add_halves,ENNReal.ofReal_coe_nnreal]

end Takagi
