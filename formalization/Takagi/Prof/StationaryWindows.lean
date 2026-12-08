import Takagi.StationaryWindows
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.ZeroPhaseLaw
import Takagi.CompactLaws

/-! Stationary laws in a closed phase family and the finite selection used
to transfer stationary height estimates to every prescribed phase in it. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory
open scoped ENNReal Topology

private lemma closed_concentrated {Y : Set PhaseSpace} (hc : IsClosed Y) :
    IsClosed {μ : ProbabilityMeasure PhaseSpace | (μ : Measure PhaseSpace) Yᶜ = 0} := by
  letI : MetricSpace PhaseSpace := TopologicalSpace.metrizableSpaceMetric PhaseSpace
  rw [←isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro μ h
  have pos : 0 < (μ : Measure PhaseSpace) Yᶜ := pos_iff_ne_zero.mpr h
  have ev := eventually_lt_of_lt_liminf (pos.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_id (x := 𝓝 μ)) hc.isOpen_compl))
  exact ev.mono (fun _ hx => hx.ne')

private lemma physical_phase_mem {b : ℝ} {Y : Set PhaseSpace}
    (sh : MapsTo phaseShift Y Y)
    (tr : ∀ w : orbitGroup b, MapsTo (fun z : PhaseSpace => z+w.val) Y Y)
    {V : PhaseSpace} (hV : V ∈ Y) (x : ℝ) (j : ℕ) : physicalPhase b V x j ∈ Y := by
  let a (n : ℕ) (k : ℤ) := V (k+n)
  have inside (n : ℕ) : a n ∈ Y := by
    induction n with
    | zero => simpa [a] using hV
    | succ n ih =>
      have eq : a (n+1) = phaseShift (a n) := by
        funext k
        change V (k+((n+1:ℕ):ℤ))=V (k+1+n)
        push_cast; congr 1; omega
      exact eq ▸ sh ih
  exact tr ⟨translationOrbit b (b^j*x),(translationOrbit b).range.le_topologicalClosure ⟨_,rfl⟩⟩ (inside j)

open scoped Classical in
private lemma samplePhase_mass (S : Finset ℕ) (h : S.Nonempty) (θ : ℕ → PhaseSpace)
    {G : Set PhaseSpace} (hm : MeasurableSet G) :
    (samplePhase S θ : Measure PhaseSpace) G =
      (((S.filter (fun j => θ j ∈ G)).card : ℝ≥0∞) / S.card) := by
  simp only [samplePhase,dif_pos h]
  change (Measure.map θ (PMF.uniformOfFinset S h).toMeasure) G = _
  rw [Measure.map_apply (measurable_of_countable (f := θ)) hm,
      PMF.toMeasure_uniformOfFinset_apply h _ ((measurable_of_countable (f := θ)) hm)]
  rfl

open scoped Classical in
/-- If every jointly stationary law in the closed family satisfies the local
height estimate, one finite set of positive block lengths works for every
prescribed phase in that family. The successful length may depend on the
window. The conclusion counts actual visits along the input orbit. -/
theorem stationary_family_window_transfer {b lam A B : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (hB : 0<B) (hBA : B<A) {Y : Set PhaseSpace} (hc : IsClosed Y)
    (sh : MapsTo phaseShift Y Y)
    (tr : ∀ w : orbitGroup b, MapsTo (fun z : PhaseSpace => z+w.val) Y Y)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (unit : ∀ᵐ x ∂ρ, x ∈ Icc 0 1)
    (radii : ℕ → ℝ) (cap : ℕ → ℝ≥0∞)
    (localMass : ∀ μ ∈ stationaryLawsOn b Y, ∀ᵐ z ∂ρ.prod (μ : Measure PhaseSpace), ∀ᶠ n in atTop,
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam z.2 y-torusHeight b lam z.2 z.1| ≤ radii n}
        < cap n) (p : ℝ≥0∞) (hp : p<1) :
    ∃ ms : Finset ℕ, (∀ m ∈ ms, 0<m) ∧ ∀ V ∈ Y, ∀ v : ℝ,
      ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ᶠ k in atTop,
      let S := Finset.Ico (windowStart A k) (windowStop B k)
      ∃ m ∈ ms, p < (((S.filter (fun j =>
        physicalPhase b V x j ∈ returnPhases b lam (radii m) (cap m))).card : ℝ≥0∞) / S.card) := by
  classical
  letI : MetricSpace PhaseSpace := TopologicalSpace.metrizableSpaceMetric PhaseSpace
  let G (j : ℕ) := returnPhases b lam (radii (j+1)) (cap (j+1))
  have op (j : ℕ) : IsOpen (G j) := isOpen_returnPhases hb hs h1 _ _
  have covers (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLawsOn b Y) :
      ∃ j, p < (μ : Measure PhaseSpace) (G j) := by
    have H := stationary_good_scale_mass hb hs h1 ρ (μ : Measure PhaseSpace) unit radii cap
      (fun x => hμ.1.2 ⟨translationOrbit b x,(translationOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩)
      (localMass μ hμ)
    exact ((H.comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds hp)).exists
  obtain ⟨ms,good⟩ := empirical_finite_good_scales (stationaryLawsOn b Y) univ
    (compact_stationary_laws_on b hc) (compact_probability_laws PhaseSpace) G op p covers
  refine ⟨ms.image (·+1),?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    omega
  · intro V hV v
    filter_upwards [physical_window_cluster_on hb hB hBA hc sh tr hV v] with x cluster
    obtain ⟨_,_,order,_⟩ := physical_window_rates hB hBA
    filter_upwards [good (physicalWindowLaw b A B V x) (fun _ => mem_univ _) cluster,order] with k hk horder
    obtain ⟨j,hj,H⟩ := hk
    refine ⟨j+1,Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
    change p < (samplePhase _ _ : Measure PhaseSpace) (G j) at H
    exact (samplePhase_mass _ (Finset.nonempty_Ico.mpr horder) _ (op j).measurableSet) ▸ H

end Takagi.Prof