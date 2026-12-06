import Takagi.CylinderApproximation
import Mathlib.Probability.ProductMeasure
import Mathlib.Dynamics.Ergodic.Ergodic

/-! Ergodicity of a measured system after adjoining a bilateral sequence
of independent drivers. Two independent paths can exchange any finite
set of coordinates. After shifting forward these changes leave every
fixed observation window, so they cannot affect an invariant event. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Function
open scoped ENNReal

def pathShift {E : Type*} (w : ℤ → E) (i : ℤ) := w (i+1)

theorem iid_shift_preserving {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving pathShift (Measure.infinitePi (fun _ : ℤ => ν)) (Measure.infinitePi (fun _ : ℤ => ν)) := by
  let e := Equiv.addRight (-1:ℤ)
  have he : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => E) e : (ℤ → E) → (ℤ → E))=pathShift := by
    funext w i
    have id : e (i+1)=i := by change i+1+(-1)=i; omega
    simpa only [id,pathShift] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℤ => E) e w (i+1)
  rw [←he]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ : ℤ => E) e).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => ν) e⟩

private def splice {E : Type*} (s : Finset ℤ) (p : (ℤ → E) × (ℤ → E)) (i : ℤ) := if i ∈ s then p.2 i else p.1 i

private theorem splice_law {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (s : Finset ℤ) :
    let η := Measure.infinitePi (fun _ : ℤ => ν)
    MeasurePreserving (splice s) (η.prod η) η := by
  classical
  intro η
  have ms : Measurable (splice (E := E) s) := measurable_pi_lambda _ fun i => by
    by_cases h : i ∈ s
    · simpa only [splice,if_pos h] using (measurable_pi_apply i (X := fun _ : ℤ => E)).comp
        (measurable_snd (α := ℤ → E))
    · simpa only [splice,if_neg h] using (measurable_pi_apply i (X := fun _ : ℤ => E)).comp
        (measurable_fst (β := ℤ → E))
  refine ⟨ms,Measure.eq_infinitePi _ fun D t mt => ?_⟩
  let L := D.filter (· ∉ s)
  let R := D.filter (· ∈ s)
  have eq : splice s ⁻¹' Set.pi (↑D) t = Set.pi (↑L) t ×ˢ Set.pi (↑R) t := by
    ext z
    constructor
    · intro h
      constructor
      · intro i hi
        have m := Finset.mem_filter.1 hi
        simpa [splice,m.2] using h i m.1
      · intro i hi
        have m := Finset.mem_filter.1 hi
        simpa [splice,m.2] using h i m.1
    · rintro ⟨l,r⟩ i hi
      by_cases m : i ∈ s
      · simpa [splice,m] using r i (Finset.mem_filter.2 ⟨hi,m⟩)
      · simpa [splice,m] using l i (Finset.mem_filter.2 ⟨hi,m⟩)
  rw [Measure.map_apply ms (.pi D.countable_toSet mt),eq,Measure.prod_prod]
  rw [Measure.infinitePi_pi _ (s := L) (fun i hi => mt i (Finset.mem_filter.1 hi).1),
    Measure.infinitePi_pi _ (s := R) (fun i hi => mt i (Finset.mem_filter.1 hi).1)]
  exact Finset.prod_filter_not_mul_prod_filter _ _ _

theorem pathShift_iterate {E : Type*} (w : ℤ → E) (n : ℕ) (i : ℤ) :
    (pathShift^[n] w) i=w (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (pathShift^[n] w) (i+1)=_
    rw [ih]; congr 1; omega

private theorem measurable_agreement {X : Type*} [MeasurableSpace X] {C D : Set X}
    (mc : MeasurableSet C) (md : MeasurableSet D) : MeasurableSet {z | z ∈ C ↔ z ∈ D} := by
  have eq : {z | z ∈ C ↔ z ∈ D} = (symmDiff C D)ᶜ := by
    ext z
    change (z ∈ C ↔ z ∈ D) ↔ ¬((z ∈ C ∧ z ∉ D) ∨ (z ∈ D ∧ z ∉ C))
    tauto
  rw [eq]; exact (mc.symmDiff md).compl

/-- An ergodic base remains ergodic in product with independent
two-sided noise, for an arbitrary probability alphabet. -/
theorem ergodic_prod_iid_shift {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    {μ : Measure B} [IsProbabilityMeasure μ] {S : B → B} (erg : Ergodic S μ)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    Ergodic (Prod.map S pathShift) (μ.prod (Measure.infinitePi (fun _ : ℤ => ν))) := by
  classical
  let η := Measure.infinitePi (fun _ : ℤ => ν)
  let M := μ.prod η
  let P := M.prod η
  let T := Prod.map S (pathShift (E := E))
  have stat : MeasurePreserving T M M := erg.toMeasurePreserving.prod (iid_shift_preserving ν)
  refine ⟨stat,⟨fun A mA fixed => ?_⟩⟩
  change T ⁻¹' A=A at fixed
  let p (z : (B × (ℤ → E)) × (ℤ → E)) := z.1
  let q (z : (B × (ℤ → E)) × (ℤ → E)) := (z.1.1,z.2)
  let r (s : Finset ℤ) (z : (B × (ℤ → E)) × (ℤ → E)) := (z.1.1,splice s (z.1.2,z.2))
  have pp : MeasurePreserving p P M := ⟨measurable_fst,by simp [P,p]⟩
  have assoc := measurePreserving_prodAssoc μ η η
  have second : MeasurePreserving Prod.snd (η.prod η) η := ⟨measurable_snd,by simp⟩
  have pq : MeasurePreserving q P M := ((MeasurePreserving.id μ).prod second).comp assoc
  have pr (s) : MeasurePreserving (r s) P M := ((MeasurePreserving.id μ).prod (splice_law ν s)).comp assoc
  have fixn (n : ℕ) : (T^[n]) ⁻¹' A=A := IsFixedPt.preimage_iterate fixed n
  have finite (d : Finset ℤ) : p ⁻¹' A =ᵐ[P] (r d) ⁻¹' A := by
    apply ae_agree_of_finite_observations P M A mA
    intro s
    let n := (s∪d).sup Int.natAbs * 2 + 1
    have away (i : ℤ) (hi : i ∈ s) : i+(n:ℤ) ∉ d := by
      intro hd
      have lo := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left d hi)
      have hi' := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_right s hd)
      dsimp only [n] at *
      omega
    refine ⟨T^[n] ∘ p,T^[n] ∘ r d,(stat.iterate n).comp pp,(stat.iterate n).comp (pr d),
      ?_,?_,?_⟩
    · rw [preimage_comp,fixn]
    · rw [preimage_comp,fixn]
    · intro w
      dsimp only [Function.comp_apply,T]
      rw [Prod.map_iterate]
      refine ⟨rfl,fun i hi => ?_⟩
      change (pathShift^[n] w.1.2) i=(pathShift^[n] (splice d (w.1.2,w.2))) i
      simp only [pathShift_iterate,splice,if_neg (away i hi)]
  have joint : p ⁻¹' A =ᵐ[P] q ⁻¹' A := by
    apply ae_agree_of_finite_observations P M A mA
    intro d
    exact ⟨r d,q,pr d,pq,finite d,EventuallyEq.rfl,fun w => ⟨rfl,fun i hi => by simp [r,q,splice,hi]⟩⟩
  have together : ∀ᵐ y ∂η, ∀ᵐ z ∂M, z ∈ A ↔ (z.1,y) ∈ A := by
    apply (Measure.ae_ae_comm (p := fun (z : B × (ℤ → E)) (y : ℤ → E) => z ∈ A ↔ (z.1,y) ∈ A)
      (measurable_agreement (pp.measurable mA) (pq.measurable mA))).1
    exact Measure.ae_ae_of_ae_prod (joint.mono fun _ eq => iff_of_eq eq)
  obtain ⟨w,hw⟩ := together.exists
  let C := (fun u : B => (u,w)) ⁻¹' A
  have mC : MeasurableSet C := measurable_prodMk_right mA
  have eqA : A =ᵐ[M] Prod.fst ⁻¹' C := hw.mono fun _ h => propext h
  have project : MeasurePreserving Prod.fst M μ := ⟨measurable_fst,by simp [M]⟩
  have inv : S ⁻¹' C =ᵐ[μ] C := by
    have H : ∀ᵐ z ∂M, S z.1 ∈ C ↔ z.1 ∈ C := by
      filter_upwards [eqA,stat.quasiMeasurePreserving.ae eqA] with z h hT
      have step : T z ∈ A ↔ z ∈ A := Set.ext_iff.1 fixed z
      exact (iff_of_eq hT).symm.trans (step.trans (iff_of_eq h))
    have ans := (ae_map_iff project.measurable.aemeasurable (measurable_agreement (erg.measurable mC) mC)).2 H
    rw [project.map_eq] at ans
    exact ans.mono fun _ h => propext h
  rcases erg.quasiErgodic.ae_mem_or_ae_nmem₀ mC.nullMeasurableSet inv with all | none
  · apply eventuallyConst_set.2 (Or.inl ?_)
    filter_upwards [eqA,project.quasiMeasurePreserving.ae all] with z eq inz
    exact (iff_of_eq eq).2 inz
  · apply eventuallyConst_set.2 (Or.inr ?_)
    filter_upwards [eqA,project.quasiMeasurePreserving.ae none] with z eq out
    exact fun h => out ((iff_of_eq eq).1 h)

end Takagi
