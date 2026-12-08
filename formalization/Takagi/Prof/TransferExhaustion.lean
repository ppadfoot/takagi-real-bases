import Takagi.TransferExhaustion
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.StripMass
import Takagi.Prof.WitnessGrid
import Takagi.Prof.GoodScales
import Takagi.Prof.DyadicTransfer
import Takagi.Prof.ZeroPhaseLaw
import Takagi.Prof.WindowSquare
import Takagi.Prof.StationaryWindows

/-! The physical square estimate on an increasing Borel exhaustion of
almost every horizontal input. The sets are uniform across all test squares. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory
open scoped ENNReal Topology

open scoped Classical in
private lemma open_visit_test {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (S : Finset ℕ) {θ : X → ℕ → Z} (ct : ∀ j, Continuous (fun x => θ x j))
    {G : Set Z} (op : IsOpen G) (p : ℝ≥0∞) :
    IsOpen {x | p < (((S.filter (fun j => θ x j ∈ G)).card:ℝ≥0∞)/S.card)} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let T := S.filter (fun j => θ x j ∈ G)
  have keep : ∀ᶠ y in 𝓝 x, ∀ j ∈ T, θ y j ∈ G :=
    (eventually_all_finset T).2 (fun j hj => (ct j).continuousAt
      (op.mem_nhds (Finset.mem_filter.mp hj).2))
  filter_upwards [keep] with y H
  apply lt_of_lt_of_le hx
  apply ENNReal.div_le_div_right
  exact_mod_cast Finset.card_le_card (show T ⊆ S.filter (fun j => θ y j ∈ G) from
    fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,H j hj⟩)

private lemma transfer_logs {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    0 < Real.logb 2 lam⁻¹ ∧ Real.logb 2 lam⁻¹ < Real.logb 2 b := by
  have bl := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bl).trans hs
  refine ⟨Real.logb_pos (by norm_num) ((one_lt_inv₀ lp).2 h1),?_⟩
  apply (Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<2) (inv_pos.mpr lp) bl).2
  exact (inv_lt_comm₀ lp bl).2 hs

/-- On each bounded unit window the stationary height estimate gives an
increasing Borel exhaustion of full input mass. Each member satisfies a
common bound on all sufficiently fine squares, uniformly in their centers. -/
theorem tent_stationary_square_exhaustion {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ B>0, ∀ (β p : ℝ), 0<β → β≤1 → 0≤p → p<1 →
    ∀ (Y : Set PhaseSpace), IsClosed Y → MapsTo phaseShift Y Y →
    (∀ w : orbitGroup b, MapsTo (fun z : PhaseSpace => z+w.val) Y Y) →
    ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ Icc 0 1) →
    (∀ μ ∈ stationaryLawsOn b Y, ∀ᵐ z ∂ρ.prod (μ : Measure PhaseSpace), ∀ᶠ n in atTop,
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam z.2 y-torusHeight b lam z.2 z.1| ≤ (B+1)*lam^n}
        < ENNReal.ofReal (β^n/2)) →
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ (V : ℤ → ℝ), (fun i => (V i:PhaseCircle)) ∈ Y → ∀ u : ℝ,
      ∃ E : ℕ → Set ℝ, Monotone E ∧ (∀ N, MeasurableSet (E N)) ∧
      (∀ᵐ x ∂volume.restrict (Ioc u (u+1)), ∃ N, x ∈ E N) ∧
      ∀ N, ∀ᶠ K : ℕ in atTop, ∀ a v : ℝ,
        let s := ((2:ℝ)^(K+1))⁻¹
        let M := windowStop (Real.logb 2 lam⁻¹) K - windowStart (Real.logb 2 b) K
        volume {x ∈ E N | x ∈ Ico a (a+s) ∧ height tent b lam V x ∈ Ico v (v+s)} ≤
          C*ENNReal.ofReal (s*β^(p*(M:ℝ))) := by
  classical
  obtain ⟨B,hB,square⟩ := tent_window_square_decay hb hs h1
  refine ⟨B,hB,?_⟩
  intro β p hβ hβ1 hp hp1 Y hc sh tr ρ _ unit localMass
  let A := Real.logb 2 b
  let D := Real.logb 2 lam⁻¹
  obtain ⟨hD,hDA⟩ := transfer_logs hb hs h1
  have hp' : ENNReal.ofReal p < 1 := by exact_mod_cast (ENNReal.ofReal_lt_one.mpr hp1)
  obtain ⟨ms,positive,valid⟩ := stationary_family_window_transfer hb hs h1 hD hDA hc sh tr ρ unit
    (fun n => (B+1)*lam^n) (fun n => ENNReal.ofReal (β^n/2)) localMass (ENNReal.ofReal p) hp'
  let C := ∑ m ∈ ms, (m:ℝ≥0∞)*ENNReal.ofReal (β^(-(2*p+1)*m))
  refine ⟨C,ENNReal.sum_ne_top.2 (fun m _ => ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),?_⟩
  intro V hV u
  let θ (x : ℝ) := physicalPhase b (fun i => (V i:PhaseCircle)) x
  let S (K : ℕ) := Finset.Ico (windowStart A K) (windowStop D K)
  let G (m : ℕ) := returnPhases b lam ((B+1)*lam^m) (ENNReal.ofReal (β^m/2))
  let good (K : ℕ) (m : ℕ) := {x : ℝ | ENNReal.ofReal p <
    (((S K).filter (fun j => θ x j ∈ G m)).card:ℝ≥0∞)/(S K).card}
  have ct (j : ℕ) : Continuous (fun x => θ x j) := by
    apply continuous_const.add
    apply continuous_pi; intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_const.mul (continuous_const.mul continuous_id))
  have op (K m : ℕ) : IsOpen (good K m) := open_visit_test (S K) ct (isOpen_returnPhases hb hs h1 _ _) _
  let E (N : ℕ) := ⋂ K ≥ N, ⋃ m ∈ ms, good K m
  have iffE (x : ℝ) (N : ℕ) : x ∈ E N ↔ ∀ K≥N, ∃ m ∈ ms, x ∈ good K m := by simp [E]
  refine ⟨E,fun i j hij x hx => (iffE x j).2 (fun K hK => (iffE x i).1 hx K (hij.trans hK)),
    fun N => MeasurableSet.iInter (fun K => MeasurableSet.iInter (fun _ =>
      ms.measurableSet_biUnion (fun m _ => (op K m).measurableSet))),?_,?_⟩
  · filter_upwards [valid _ hV u] with x H
    obtain ⟨N,hN⟩ := eventually_atTop.mp H
    exact ⟨N,(iffE x N).2 hN⟩
  · intro N
    have grow := (physical_window_rates hD hDA).2.2.2.1
    have fits : ∀ᶠ K : ℕ in atTop, ∀ m ∈ ms, m≤windowStop D K-windowStart A K :=
      (eventually_all_finset ms).2 (fun m _ => grow.eventually_ge_atTop m)
    filter_upwards [eventually_ge_atTop N,fits] with K hK length
    intro a v
    exact square V ms β p hβ hβ1 hp positive K a v _ length (fun _ hx => hx.2)
      (fun x hx => (iffE x N).1 hx.1 K hK)

end Takagi.Prof