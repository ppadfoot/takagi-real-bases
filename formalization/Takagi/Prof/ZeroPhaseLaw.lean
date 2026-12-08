import Takagi.ZeroPhaseLaw
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.EmpiricalPhase

/-! At zero phase and, more generally, for a starting phase in the physical
group, the whole sequence of empirical probabilities converges to Haar.
Open return tests therefore give actual lower bounds on visit frequencies. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

local instance phaseGroupMeasurable (b : ℝ) : MeasurableSpace (orbitGroup b) := borel _
local instance (b : ℝ) : BorelSpace (orbitGroup b) := ⟨rfl⟩
local instance (b : ℝ) : (orbitHaar b).IsAddHaarMeasure := by unfold orbitHaar; infer_instance
local instance (b : ℝ) : IsProbabilityMeasure (orbitHaar b) := ⟨Measure.addHaarMeasure_self⟩

open scoped Classical in
open scoped Classical in
/-- For starts in the physical group, a stationary return estimate selects
one positive block length for almost every input and all sufficiently large
physical windows. The block length does not depend on the input. -/
theorem haar_stationary_window_transfer {b lam A B : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (hB : 0<B) (hBA : B<A) {V : PhaseSpace} (hV : V ∈ orbitGroup b)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (unit : ∀ᵐ x ∂ρ, x ∈ Icc 0 1)
    (radii : ℕ → ℝ) (cap : ℕ → ℝ≥0∞)
    (localMass : ∀ᵐ z ∂ρ.prod (physicalHaar b : Measure PhaseSpace), ∀ᶠ n in atTop,
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam z.2 y-torusHeight b lam z.2 z.1| ≤ radii n}
        < cap n) (t : ℝ≥0∞) (ht : t<1) (v : ℝ) :
    ∃ m>0, ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ᶠ k in atTop,
      let S := Finset.Ico (windowStart A k) (windowStop B k)
      t < (((S.filter (fun j => physicalPhase b V x j ∈ returnPhases b lam (radii m) (cap m))).card : ℝ≥0∞) /
        S.card) := by
  have inv := (physicalHaar_stationary hb).2
  have rate := stationary_good_scale_mass hb hs h1 ρ (physicalHaar b) unit radii cap
    (fun x => inv ⟨translationOrbit b x,(translationOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩) localMass
  obtain ⟨m,hm,mass⟩ := ((eventually_gt_atTop 0).and (rate.eventually (lt_mem_nhds ht))).exists
  refine ⟨m,hm,?_⟩
  filter_upwards [physical_window_open_visits hb hB hBA hV v] with x test
  exact test _ (isOpen_returnPhases hb hs h1 _ _) t mass

end Takagi.Prof