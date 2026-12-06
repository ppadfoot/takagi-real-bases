import Takagi.MarkedBoundary
import Takagi.IntervalTrajectory

/-! A single independent uniform grid shift makes all normalized coordinates
uniform before the original mark is fixed. Adaptation then removes every
rational coordinate hyperplane, including all dyadic faces, from typical
conditional measures. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel
local instance : IsProbabilityMeasure (volume : Measure PhaseCircle) := ⟨UnitAddCircle.measure_univ⟩

private def cubeRep (z : PhaseCircle) : Icc (0:ℝ) 1 :=
  ⟨unitRep z,(unitRep_spec z).1.1,(unitRep_spec z).1.2.le⟩
private lemma cubeRep_measurable : Measurable cubeRep :=
  unitRep_preserving.measurable.subtype_mk

def gridShiftLaw (d : ℕ) : Measure (Fin d → PhaseCircle) :=
  Measure.pi (fun _ => volume)
instance (d : ℕ) : IsProbabilityMeasure (gridShiftLaw d) := by unfold gridShiftLaw; infer_instance

private def unitCoordinate : Measure (Icc (0:ℝ) 1) := volume.map cubeRep
private instance : IsProbabilityMeasure unitCoordinate := isProbabilityMeasure_map cubeRep_measurable.aemeasurable
def uniformObservationCube (d : ℕ) : Measure (ObservationCube d) := Measure.pi (fun _ => unitCoordinate)

private theorem zoom_uniform (u : ℝ) (k : ℕ) : MeasurePreserving
    (fun z : PhaseCircle => cubeRep (((2:ℤ)^k) • ((u : PhaseCircle) - z))) volume unitCoordinate :=
  (show MeasurePreserving cubeRep volume unitCoordinate from ⟨cubeRep_measurable,rfl⟩).comp
    ((Measure.measurePreserving_zsmul volume (n := (2:ℤ)^k) (by positivity)).comp
      (Measure.measurePreserving_sub_left volume (u : PhaseCircle)))

private theorem rep_zoom {d : ℕ} (u : Fin d → ℝ) (k : ℕ) (a : Fin d → PhaseCircle) (i : Fin d) :
    translatedCellPoint (fun j => unitRep (a j)) u k i =
      cubeRep (((2:ℤ)^k) • ((u i : PhaseCircle) - a i)) := by
  apply Subtype.ext
  change Int.fract ((2:ℝ)^k * (u i-unitRep (a i))) = unitRep _
  rw [← unitRep_coe]
  congr 1
  have E := AddCircle.coe_zsmul (1:ℝ) (n := (2:ℤ)^k) (x := u i-unitRep (a i))
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_ofNat,AddCircle.coe_sub,(unitRep_spec (a i)).2] using E

/-- The window depth and observation can be arbitrary jointly distributed
random variables independent of the one uniform grid shift. The normalized
point has uniform law on the whole cube at every such depth. -/
theorem random_grid_point_uniform {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {u : Ω → Fin d → ℝ} (mu : Measurable u)
    {k : Ω → ℕ} (mk : Measurable k) :
    MeasurePreserving (fun p : Ω × (Fin d → PhaseCircle) =>
      translatedCellPoint (fun i => unitRep (p.2 i)) (u p.1) (k p.1))
      (μ.prod (gridShiftLaw d)) (uniformObservationCube d) := by
  let G (p : Ω × (Fin d → PhaseCircle)) := translatedCellPoint (fun i => unitRep (p.2 i)) (u p.1) (k p.1)
  have mg : Measurable G := by
    apply measurable_pi_lambda; intro i
    apply Measurable.subtype_mk
    exact measurable_fract.comp (((measurable_of_countable (f := fun j : ℕ => (2:ℝ)^j)).comp
      (mk.comp measurable_fst)).mul ((((measurable_pi_apply i).comp mu).comp measurable_fst).sub
        (unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd))))
  refine ⟨mg,?_⟩
  ext E he
  rw [Measure.map_apply mg he, Measure.prod_apply (mg he)]
  have slices (x : Ω) : gridShiftLaw d (Prod.mk x ⁻¹' (G ⁻¹' E)) = uniformObservationCube d E := by
    have H := measurePreserving_pi (fun _ : Fin d => (volume : Measure PhaseCircle)) (fun _ => unitCoordinate)
      (fun i => zoom_uniform (u x i) (k x))
    have same : (fun a => G (x,a)) = (fun a i => cubeRep (((2:ℤ)^(k x)) • ((u x i : PhaseCircle)-a i))) :=
      funext fun a => funext (rep_zoom _ _ _)
    change gridShiftLaw d ((fun a => G (x,a)) ⁻¹' E) = _
    rw [same]
    exact H.measure_preimage he.nullMeasurableSet
  simp only [slices,lintegral_const,measure_univ,mul_one]

/-- Every dyadic face belongs to this countable union, including the two
outer faces in each coordinate. -/
def rationalCubeFaces (d : ℕ) : Set (ObservationCube d) :=
  ⋃ i, ⋃ q : ℚ, {v | (v i : ℝ) = (q:ℝ)}

theorem rationalCubeFaces_null (d : ℕ) : uniformObservationCube d (rationalCubeFaces d) = 0 := by
  apply measure_iUnion_null; intro i
  apply measure_iUnion_null; intro q
  apply Measure.pi_eval_preimage_null (fun _ : Fin d => unitCoordinate) (i := i)
    (s := {v : Icc (0:ℝ) 1 | (v:ℝ) = (q:ℝ)})
  have mb : MeasurableSet {v : Icc (0:ℝ) 1 | (v:ℝ) = (q:ℝ)} := measurableSet_eq_fun measurable_subtype_coe measurable_const
  rw [unitCoordinate,Measure.map_apply cubeRep_measurable mb]
  change volume (unitRep ⁻¹' {(q:ℝ)})=0
  rw [unitRep_preserving.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  simp

/-- For one independent uniform shift, the actual marked windows have an
adapted stable limit. Almost surely both the point and its displayed measure
avoid the union of all rational coordinate faces. The Borel joint law in
each such fiber is its first marginal followed by resampling. -/
theorem random_grid_conditional_limit {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Ω → S} (ms : Measurable s) {u : Ω → Fin d → ℝ} (mu : Measurable u)
    (r : ℕ → Ω → ℕ) (mr : ∀ n, Measurable (r n)) (nr : ∀ n x, n ≤ r n x)
    {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)]
    (w : (n : ℕ) → Ω × (Fin d → PhaseCircle) → T n) (mw : ∀ n, Measurable (w n)) :
    let M := μ.prod (gridShiftLaw d)
    let A (p : Ω × (Fin d → PhaseCircle)) := fun i => unitRep (p.2 i)
    let Z p := ((s p.1,A p),u p.1)
    let Y (n : ℕ) := conditionalWindowPair M
      (dyadicWindowData (s ∘ Prod.fst) A (u ∘ Prod.fst) (w n) (r n ∘ Prod.fst))
      (fun p => translatedCellPoint (A p) (u p.1) (r n p.1))
    ∃ (k : ℕ → ℕ) (Q : Kernel _ (ProbabilityMeasure (ObservationCube d) × ObservationCube d)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
        ∀ᵐ z ∂M.map Z, AdaptedPairLaw (Q z) ∧ (Q z = (Q z).fst ⊗ₘ resampleLaw) ∧
          ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces d ∧ p.1.val (rationalCubeFaces d) = 0 := by
  intro M A Z Y
  have ma : Measurable A := measurable_pi_lambda _ fun i =>
    unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have mz : Measurable Z := ((ms.comp measurable_fst).prodMk ma).prodMk (mu.comp measurable_fst)
  letI : IsProbabilityMeasure (M.map Z) := isProbabilityMeasure_map mz.aemeasurable
  obtain ⟨k,Q,mono,mk,lim,adapt⟩ := translated_dyadic_window_adaptation M
    (ms.comp measurable_fst) ma (mu.comp measurable_fst) (fun n => r n ∘ Prod.fst)
    (fun n => (mr n).comp measurable_fst) (fun n p => nr n p.1) w mw
  letI : IsMarkovKernel Q := mk
  change MarkedSampleLimit M Z Y k Q at lim
  let point : C(ProbabilityMeasure (ObservationCube d) × ObservationCube d,ObservationCube d) :=
    ⟨Prod.snd,continuous_snd⟩
  have marg := lim.point_marginal M point (uniformObservationCube d) (fun n => random_grid_point_uniform μ mu (mr n))
  have points : ∀ᵐ z ∂M.map Z, ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces d := by
    apply Measure.ae_ae_of_ae_compProd (μ := M.map Z) (κ := Q) (p := fun p => p.2.2 ∉ rationalCubeFaces d)
    apply ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable
      (p := fun x => x ∉ rationalCubeFaces d)
    rw [show (M.map Z ⊗ₘ Q).map (Prod.snd ∘ Prod.snd) = uniformObservationCube d from marg]
    exact measure_zero_iff_ae_nmem.mp (rationalCubeFaces_null d)
  refine ⟨k,Q,mono,mk,lim,?_⟩
  filter_upwards [adapt,points] with z h hp
  exact ⟨h,h.disintegrate,hp.and (h.null_set _ hp)⟩

end Takagi
