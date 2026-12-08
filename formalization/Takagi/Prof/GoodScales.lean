import Takagi.Prof.PLBasic
import Takagi.GoodScales
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Indicator

/-! Openness and finite selection of the return-length tests in phase transfer. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set MeasureTheory Filter
open scoped Topology ENNReal

/-- Closed vertical constraints are important when a return level has positive
mass. Its strict length test is open even at such levels. -/
def returnPhases (b lam r : ℝ) (cap : ℝ≥0∞) : Set PhaseSpace :=
  {V | volume {u : ℝ | |u| ≤ 1 ∧ |torusHeight b lam V u| ≤ r} < cap}

theorem mem_returnPhases_of_real (b lam r : ℝ) (cap : ℝ≥0∞) (V : ℤ → ℝ) :
    (fun j => (V j : PhaseCircle)) ∈ returnPhases b lam r cap ↔
      volume (returnSet tent b lam V r) < cap := by
  simp only [returnPhases,mem_setOf_eq,torusHeight_of_real,returnSet]

theorem isOpen_returnPhases {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (r : ℝ) (cap : ℝ≥0∞) : IsOpen (returnPhases b lam r cap) := by
  apply isOpen_iff_mem_nhds.mpr
  intro V hV
  let A (w : PhaseSpace) := {u : ℝ | |u| ≤ 1 ∧ |torusHeight b lam w u| ≤ r}
  obtain ⟨O,hAO,hO,ho⟩ := (A V).exists_isOpen_lt_of_lt cap
    (show volume (A V) < cap from hV)
  let W := Icc (-1:ℝ) 1
  let U := {z : PhaseSpace × W | (z.2:ℝ) ∈ O ∨ r < |torusHeight b lam z.1 z.2|}
  have hU : IsOpen U := (hO.preimage (continuous_subtype_val.comp continuous_snd)).union
    (isOpen_lt continuous_const (continuous_torusHeight_window hb hs h1).abs)
  have covers : ({V} : Set PhaseSpace) ×ˢ (univ : Set W) ⊆ U := by
    rintro ⟨v,u⟩ ⟨(rfl : v = V),_⟩
    change (u:ℝ) ∈ O ∨ r < |torusHeight b lam v u|
    exact or_iff_not_imp_right.mpr (fun h => hAO ⟨abs_le.mpr u.property,le_of_not_gt h⟩)
  obtain ⟨u,w,hu,_,hv,hw,prod⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hU covers
  apply Filter.mem_of_superset (hu.mem_nhds (singleton_subset_iff.mp hv))
  intro z hz
  apply lt_of_le_of_lt (measure_mono (t := O) ?_) ho
  intro t ht
  let t' : W := ⟨t,abs_le.mp ht.1⟩
  have H := prod (mk_mem_prod hz (hw (mem_univ t')))
  exact H.resolve_right (not_lt.mpr ht.2)

/-- The return length is exactly the mass of a horizontal window tested
against the height at its centre. Enlarging that window to [-1,2] compares it
directly to the sublevel mass in the stationary height estimate. -/
theorem translated_return_length {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (V : ℤ → ℝ) (x r : ℝ) :
    volume (returnSet tent b lam (physical V b x) r) =
      volume {y : ℝ | |y-x| ≤ 1 ∧ |height tent b lam V y - height tent b lam V x| ≤ r} := by
  let A := {y : ℝ | |y-x| ≤ 1 ∧ |height tent b lam V y - height tent b lam V x| ≤ r}
  have eq : returnSet tent b lam (physical V b x) r = (fun t : ℝ => t+x) ⁻¹' A := by
    ext t
    change (|t| ≤ 1 ∧ _) ↔ (|t+x-x| ≤ 1 ∧ _)
    rw [add_sub_cancel_right,height_translate tent_lipschitz tent_norm_le hb hs h1,
      add_comm x t]
  rw [eq,measure_preimage_add_right]

theorem return_length_le_height_window {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam)
    (h1 : lam < 1) (V : ℤ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) (r : ℝ) :
    volume (returnSet tent b lam (physical V b x) r) ≤
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |height tent b lam V y-height tent b lam V x| ≤ r} := by
  rw [translated_return_length hb hs h1]
  apply measure_mono
  rintro y ⟨hy,hf⟩
  exact ⟨⟨by linarith [(abs_le.mp hy).1,hx.1],by linarith [(abs_le.mp hy).2,hx.2]⟩,hf⟩

/-- Stationary height control is tested on [-1,2] at a random centre.
Physical translation of a stationary phase preserves its law, so the mass of
the corresponding open return tests tends to one. -/
theorem stationary_good_scale_mass {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (μ : Measure PhaseSpace) [IsProbabilityMeasure μ]
    (unitWindow : ∀ᵐ x ∂ρ, x ∈ Icc 0 1) (r : ℕ → ℝ) (cap : ℕ → ℝ≥0∞)
    (invariant : ∀ x : ℝ, MeasurePreserving (fun V : PhaseSpace => V+translationOrbit b x) μ μ)
    (localMass : ∀ᵐ z ∂ρ.prod μ, ∀ᶠ n in atTop,
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam z.2 y-torusHeight b lam z.2 z.1| ≤ r n}
        < cap n) :
    Tendsto (fun n => μ (returnPhases b lam (r n) (cap n))) atTop (𝓝 1) := by
  let T (z : ℝ × PhaseSpace) := z.2 + translationOrbit b z.1
  have ct : Continuous (translationOrbit b) := continuous_pi fun j =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  have mT : Measurable T := (continuous_snd.add (ct.comp continuous_fst)).measurable
  have pres : Measure.map T (ρ.prod μ) = μ := by
    ext E he
    rw [Measure.map_apply mT he,Measure.prod_apply (mT he)]
    have inside (x : ℝ) : μ (Prod.mk x ⁻¹' (T ⁻¹' E)) = μ E :=
      (invariant x).measure_preimage he.nullMeasurableSet
    simp only [inside,lintegral_const,measure_univ,mul_one]
  let G (n : ℕ) := returnPhases b lam (r n) (cap n)
  have hm (n : ℕ) : MeasurableSet (G n) := (isOpen_returnPhases hb hs h1 _ _).measurableSet
  have hunit : ∀ᵐ z ∂ρ.prod μ, z.1 ∈ Icc 0 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := μ)).tendsto_ae unitWindow
  have hgood : ∀ᵐ z ∂ρ.prod μ, ∀ᶠ n in atTop, T z ∈ G n := by
    filter_upwards [hunit,localMass] with z hx hlocal
    have lifts (j : ℤ) : ∃ t : ℝ, (t:PhaseCircle) = z.2 j := QuotientAddGroup.mk_surjective _
    choose V hV using lifts
    have reps : (fun j => (V j : PhaseCircle)) = z.2 := funext hV
    have tv : (fun j => ((physical V b z.1 j : ℝ):PhaseCircle)) = T z := by
      funext j; change ((V j+b^j*z.1:ℝ):PhaseCircle) = z.2 j + _
      rw [AddCircle.coe_add,hV]
      rfl
    filter_upwards [hlocal] with n hn
    rw [← tv]; apply (mem_returnPhases_of_real ..).mpr
    apply (return_length_le_height_window hb hs h1 V hx _).trans_lt
    simpa only [← reps,torusHeight_of_real] using hn
  have key := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := ρ.prod μ) (As := fun n => T ⁻¹' G n) atTop MeasurableSet.univ
    (fun n => mT (hm n)) (by simpa only [mem_preimage,mem_univ,iff_true] using hgood)
  have eq (n : ℕ) : (ρ.prod μ) (T ⁻¹' G n) = μ (G n) := by
    rw [← Measure.map_apply mT (hm n),pres]
  simpa only [eq,measure_univ] using key

end Takagi.Prof