import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Conditional probabilities from disintegration on each countable
label. The reference law is allowed to give a state zero mass. -/
noncomputable section
namespace Takagi
open Function Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
variable {S Y B D Ω : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace D] [MeasurableSpace Ω]

def normalizedKernel (κ : Kernel S Y) : Kernel S Y where
  toFun s := (κ s univ)⁻¹ • κ s
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A mA => ?_
    exact ((κ.measurable_coe MeasurableSet.univ).inv.mul (κ.measurable_coe mA))

instance normalizedKernel_finite (κ : Kernel S Y) [IsFiniteKernel κ] : IsFiniteKernel (normalizedKernel κ) := by
  refine ⟨1,by simp,fun s => ?_⟩
  change (κ s univ)⁻¹*(κ s univ)≤1
  by_cases z : κ s univ=0
  · simp [z]
  · rw [ENNReal.inv_mul_cancel z (measure_ne_top _ _)]

/-- Normalize the finite conditional measures by the marginal mass
that they assign to each observed state. -/
theorem normalize_compProd (m : Measure S) [SFinite m] (κ : Kernel S Y) [IsFiniteKernel κ] :
    m ⊗ₘ κ=(m ⊗ₘ κ).fst ⊗ₘ normalizedKernel κ := by
  let w := fun s => κ s univ
  have mw : Measurable w := κ.measurable_coe MeasurableSet.univ
  have marg : (m ⊗ₘ κ).fst=m.withDensity w := by
    ext A mA
    rw [Measure.fst_apply mA,←prod_univ,Measure.compProd_apply_prod mA MeasurableSet.univ,withDensity_apply _ mA]
  rw [marg]
  ext H mH
  rw [Measure.compProd_apply mH,Measure.compProd_apply mH,lintegral_withDensity_eq_lintegral_mul _ mw
    (Kernel.measurable_kernel_prodMk_left mH)]
  apply lintegral_congr; intro s
  change κ s (Prod.mk s ⁻¹' H)=w s*((w s)⁻¹*(κ s (Prod.mk s ⁻¹' H)))
  by_cases z : w s=0
  · have zero := measure_mono (μ := κ s) (subset_univ (Prod.mk s ⁻¹' H))
    change _≤w s at zero; rw [z] at zero ⊢
    simp [le_bot_iff.1 zero]
  · rw [←mul_assoc,ENNReal.mul_inv_cancel z (measure_ne_top _ _),one_mul]

/-- Assemble the exact identities on individual label fibres into the
joint sampling law. The reference law counts each available label. -/
theorem countable_label_joint [Countable D] [MeasurableSingletonClass D]
    (P : Measure Ω) (m : Measure B) [IsFiniteMeasure m]
    (p : Ω → B) (mp : Measurable p) (d : Ω → D) (md : Measurable d) (y : Ω → Y) (my : Measurable y)
    (κ : Kernel (B × D) Y) [IsFiniteKernel κ] (c : ℝ≥0∞)
    (given : ∀ i : D, ∀ H : Set (B × Y), MeasurableSet H →
      P ({z | d z=i} ∩ (fun z => (p z,y z)) ⁻¹' H) =
        c * ∫⁻ v, κ (v,i) (Prod.mk v ⁻¹' H) ∂m) :
    let M := Measure.sum (fun i : D => m.map (fun v => (v,i)))
    P.map (fun z => ((p z,d z),y z))=(c • M) ⊗ₘ κ := by
  classical
  intro M
  ext H mH
  have ms := (mp.prodMk md).prodMk my
  let H' (i : D) : Set (B × Y) := (fun z : B × Y => ((z.1,i),z.2)) ⁻¹' H
  have mH' (i) : MeasurableSet (H' i) := ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) mH
  let E (i : D) := {z | d z=i} ∩ (fun z => (p z,y z)) ⁻¹' H' i
  have mE (i) : MeasurableSet (E i) := (md (measurableSet_singleton i)).inter ((mp.prodMk my) (mH' i))
  have part : (fun z => ((p z,d z),y z)) ⁻¹' H=⋃ i, E i := by
    ext z; constructor
    · intro hz; exact mem_iUnion.2 ⟨d z,rfl,hz⟩
    · intro hz; obtain ⟨i,hi,h⟩ := mem_iUnion.1 hz
      change d z=i at hi; simpa only [mem_preimage,hi] using h
  have dis : Pairwise (Disjoint on E) := by
    intro i j ne
    exact disjoint_left.2 fun z hz hy => ne (hz.1.symm.trans hy.1)
  have f (i : D) : P (E i)=c*∫⁻ v, κ (v,i) (Prod.mk (v,i) ⁻¹' H) ∂m := given i (H' i) (mH' i)
  rw [Measure.map_apply ms mH,part,measure_iUnion dis mE,Measure.compProd_smul_left,Measure.smul_apply,
    Measure.compProd_apply mH]
  simp_rw [f]
  rw [ENNReal.tsum_mul_left]
  congr 1
  change _=∫⁻ v, κ v (Prod.mk v ⁻¹' H) ∂(Measure.sum _)
  rw [lintegral_sum_measure]
  apply tsum_congr; intro i
  exact (lintegral_map (Kernel.measurable_kernel_prodMk_left mH) (measurable_id.prodMk measurable_const)).symm

end Takagi
