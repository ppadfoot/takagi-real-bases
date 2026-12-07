import Takagi.ZeroPhaseLaw
import Takagi.StateIntervals
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.AddCircle

/-! Marginals of a physically translation-invariant phase law and
simultaneous clearance of the negative-coordinate tent knots. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology
attribute [local instance] Real.fact_zero_lt_one

theorem stationary_phase_coordinate_uniform {b : ℝ} (hb : b≠0) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ)
    (j : ℤ) : MeasurePreserving (fun V : PhaseSpace => V j) (μ : Measure PhaseSpace) volume := by
  let f (z : PhaseSpace) := z j
  have mf : Measurable f := (continuous_apply j).measurable
  let ν := (μ : Measure PhaseSpace).map f
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map mf.aemeasurable
  haveI : ν.IsAddLeftInvariant := by
    constructor; intro u
    obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective u
    let W := translationOrbit b (t/b^j)
    have mem : W ∈ orbitGroup b := (translationOrbit b).range.le_topologicalClosure ⟨_,rfl⟩
    have ej : W j=u := by change ((b^j*(t/b^j):ℝ):PhaseCircle)=u; rw [show b^j*(t/b^j)=t by field_simp [zpow_ne_zero j hb]]; exact ht
    have tr := inv ⟨W,mem⟩
    let F (z : PhaseSpace) := z+W
    have eq : ((u+·) ∘ f)=f ∘ F := by funext z; change u+z j=z j+W j; rw [ej,add_comm]
    change ((μ : Measure PhaseSpace).map f).map (u+·) = _
    rw [Measure.map_map (measurable_const_add u) mf,eq,←Measure.map_map mf tr.measurable,tr.map_eq]
  haveI : IsProbabilityMeasure (volume : Measure PhaseCircle) := ⟨UnitAddCircle.measure_univ⟩
  haveI : ν.IsAddHaarMeasure := isAddHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
    (by simp) (by simp) (by simp)
  exact ⟨mf,isAddHaarMeasure_eq_of_isProbabilityMeasure ν volume⟩

/-- Canonical real lifts with values in (0,1]. -/
def phaseLift (z : PhaseCircle) : ℝ := ((AddCircle.measurableEquivIoc 1 0) z).val

theorem phaseLift_spec (z : PhaseCircle) :
    phaseLift z ∈ Ioc (0:ℝ) 1 ∧ (phaseLift z : PhaseCircle)=z := by
  let e := AddCircle.measurableEquivIoc 1 0
  exact ⟨by simpa only [zero_add] using (e z).property,e.symm_apply_apply z⟩

theorem measurePreserving_phaseLift : MeasurePreserving phaseLift volume (volume.restrict (Ioc (0:ℝ) 1)) := by
  let e := AddCircle.measurableEquivIoc 1 0
  have ml : Measurable phaseLift := measurable_subtype_coe.comp e.measurable
  refine ⟨ml,?_⟩
  have pres := UnitAddCircle.measurePreserving_mk (0:ℝ)
  rw [←pres.map_eq,Measure.map_map ml pres.measurable]
  have same : (phaseLift ∘ ((↑) : ℝ → PhaseCircle)) =ᵐ[volume.restrict (Ioc 0 (0+1))] id := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 0+1))] with x hx
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  rw [Measure.map_congr same,Measure.map_id,zero_add]

/-- A common clearance for a sequence of circle coordinates with uniform
marginals. Geometrically shrinking speeds may be attached to either past
or future indices; independence is not needed. -/
theorem stationary_scaled_avoids_knots {b q : ℝ} (hb : b ≠ 0) (hq : 0 ≤ q) (h1 : q < 1)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ)
    (index : ℕ → ℤ) (speedAt : ℕ → ℝ) (bound : ∀ n : ℕ, |speedAt n| ≤ q^n) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ d : ℝ, 0<d ∧ ∀ t, |t|<d → ∀ n : ℕ,
      ⌊2*(phaseLift (V (index n))+speedAt n*t)⌋ = ⌊2*phaseLift (V (index n))⌋ := by
  let u (n : ℕ) (_ : Fin 3) (V : PhaseSpace) := phaseLift (V (index n))
  let a (_ : ℕ) (j : Fin 3) := (j.val:ℝ)/2
  let v (n : ℕ) (_ : Fin 3) (_ : PhaseSpace) := speedAt n
  have pres (n : ℕ) := measurePreserving_phaseLift.comp (stationary_phase_coordinate_uniform hb μ inv (index n))
  have speed (n : ℕ) (j : Fin 3) (V : PhaseSpace) : |v n j V|≤1*q^n := by
    simpa [v] using bound n
  have data := past_affine_cuts_stable (μ : Measure PhaseSpace) u a (fun n _ => (pres n).measurable)
    (fun n _ => (pres n).map_eq.le.trans Measure.restrict_le_self) hq h1 zero_lt_one v speed
  filter_upwards [data] with V g
  obtain ⟨d,pos,H⟩ := g
  refine ⟨d,pos,?_⟩
  intro t ht n
  let z := phaseLift (V (index n))
  let w := z+speedAt n*t
  have h (j : Fin 3) : (w<a n j ↔ z<a n j) ∧ w≠a n j := H t ht n j
  have zbd : z∈Ioc (0:ℝ) 1 := (phaseLift_spec _).1
  have nz : z≠1 := by
    have ex := (H 0 (by simpa using pos) n 2).2
    simpa [u,v,a,z] using ex
  have c0 : w<0 ↔ z<0 := by simpa [a] using (h 0).1
  have c1 : w<1/2 ↔ z<1/2 := by simpa [a] using (h 1).1
  have c2 : w<1 ↔ z<1 := by simpa [a] using (h 2).1
  have low : 0≤w := le_of_not_gt (fun e => (not_lt_of_ge zbd.1.le) (c0.1 e))
  have high : w<1 := c2.2 (lt_of_le_of_ne zbd.2 nz)
  change ⌊2*w⌋=⌊2*z⌋
  have F0 (a : ℝ) (lo : 0≤a) (hi : a<1/2) : ⌊2*a⌋=0 := Int.floor_eq_iff.2 (by
    norm_num; constructor <;> linarith only [lo,hi])
  have F1 (a : ℝ) (lo : 1/2≤a) (hi : a<1) : ⌊2*a⌋=1 := Int.floor_eq_iff.2 (by
    norm_num; constructor <;> linarith only [lo,hi])
  by_cases Z : z<1/2
  · rw [F0 _ low (c1.2 Z),F0 _ zbd.1.le Z]
  · rw [F1 _ (le_of_not_gt (fun e => Z (c1.1 e))) high,F1 _ (le_of_not_gt Z) (lt_of_le_of_ne zbd.2 nz)]

/-- At almost every phase, all the past tent phases stay in their
original affine pieces throughout one neighbourhood of the origin.
No independence between coordinates is required. -/
theorem stationary_past_avoids_knots {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ d : ℝ, 0<d ∧ ∀ t, |t|<d → ∀ n : ℕ,
      ⌊2*(phaseLift (V (Int.negSucc n))+b^(Int.negSucc n)*t)⌋ =
        ⌊2*phaseLift (V (Int.negSucc n))⌋ := by
  have b0 := zero_lt_one.trans hb
  apply stationary_scaled_avoids_knots b0.ne' (inv_nonneg.mpr b0.le) (inv_lt_one_of_one_lt₀ hb) μ inv
  intro n
  simp only [zpow_negSucc,←inv_pow,abs_of_pos (pow_pos (inv_pos.mpr b0) _)]
  exact pow_le_pow_of_le_one (inv_nonneg.mpr b0.le) (inv_lt_one_of_one_lt₀ hb).le (by omega)

end Takagi
