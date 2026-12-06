import Takagi.PrefixGraphLaw
import Takagi.PlanarEntropyWindow

/-! Endpoint entropy bounds in the original coordinates of the graph,
conditional on the fixed prefix at every depth of the window. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- Conditional probability of the original graph point at a prefix,
with its terminal parent state and horizontal translation. The sampling
identity with any additional past mark is in prefix_graph_marked_joint. -/
def prefixGraphMeasure (b lam : ℝ) (N : ℕ) (s : PrefixGraphState) : Measure (ℝ × ℝ) :=
  (parentKernel s.1).map (fun u => prefixGraphPoint b lam N (s,u))

/-- The probability used by the endpoint entropies is the conditional
distribution of the actual initial point, including after any extra
past-measurable mark is retained. -/
theorem prefix_graph_condDistrib {S : Type*} [MeasurableSpace S] {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (N : ℕ)
    (mark : IntervalSource → S) (hm : Measurable[wholePast b N] mark) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let s (z : IntervalSource) := (parentObservation b N z,(prefixInputOrigin b N z,mark z))
    let point (z : IntervalSource) := (timeInput 0 z,sampledHeight b lam z)
    ∀ᵐ z ∂P, condDistrib point s P (s z) = prefixGraphMeasure b lam N (prefixGraphState b N z) := by
  intro P s point
  have ms : Measurable s := ((parentObservation_wholePast b N).prodMk ((prefixInputOrigin_wholePast b N).prodMk hm)).mono
    (wholePast_le b N) le_rfl
  have mp : Measurable point := (timeInput_measurable 0).prodMk (measurable_sampledHeight hb hs h1)
  have joint := prefix_graph_marked_joint hb hs h1 μ hμ N mark hm
  have eq := condDistrib_ae_eq_of_measure_eq_compProd ms mp _ joint
  exact (ae_of_ae_map ms.aemeasurable eq).mono fun _ e => e.symm

def prefixGridEntropy (b lam : ℝ) (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) (a c h : ℝ) : ℝ :=
  ∫ z, observationEntropy (prefixGraphMeasure b lam N (prefixGraphState b N z))
    (fun p => (scalarGridIndex a h p.1,scalarGridIndex c h p.2)) ∂intervalSourceLaw (μ : Measure PhaseSpace)

private theorem affine_grid_index (a d y : ℝ) {h s : ℝ} (hh : h≠0) (hs : s≠0) :
    scalarGridIndex a h (d+s*y) = scalarGridIndex ((a-d)/s) (h/s) y := by
  unfold scalarGridIndex; congr 1; field_simp; ring

/-- The same translated square grid becomes a pair of rectangular
grids in the terminal coordinates. The equality is exact at boundaries. -/
theorem prefix_grid_entropy_recenter {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) (a c : ℝ) {h : ℝ} (hh : 0<h) :
    let A z := (a-prefixInputOrigin b N z)/(b⁻¹)^N
    let C z := (c-prefixHeightOrigin b lam N (timePhase b N z) (prefixInputOrigin b N z))/lam^N
    prefixGridEntropy b lam μ N a c h =
      terminalGraphGridEntropy b lam μ N A C (h*b^N) (h/lam^N) := by
  intro A C; apply integral_congr_ae; apply Eventually.of_forall; intro z
  let s := prefixGraphState b N z
  let label (p : ℝ × ℝ) := (scalarGridIndex a h p.1,scalarGridIndex c h p.2)
  have ml : Measurable label := (Int.measurable_floor.comp ((measurable_fst.sub_const a).div_const h)).prodMk
    (Int.measurable_floor.comp ((measurable_snd.sub_const c).div_const h))
  have mp : Measurable (fun u => prefixGraphPoint b lam N (s,u)) := (measurable_prefixGraphPoint hb hs h1 N).comp (measurable_prodMk_left (x := s))
  change observationEntropy ((parentKernel s.1).map (fun u => prefixGraphPoint b lam N (s,u))) label = observationEntropy (parentKernel s.1) _
  rw [observationEntropy_map _ mp ml]
  congr 1; funext u
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  have dx := affine_grid_index a (prefixInputOrigin b N z) u hh.ne' (pow_pos (inv_pos.mpr bp) N).ne'
  apply Prod.ext
  · change scalarGridIndex a h (prefixInputOrigin b N z+(b⁻¹)^N*u) =
        scalarGridIndex ((a-prefixInputOrigin b N z)/(b⁻¹)^N) (h*b^N) u
    simpa only [inv_pow,div_inv_eq_mul] using dx
  · exact affine_grid_index _ _ _ hh.ne' (pow_pos lp N).ne'


theorem measurable_prefix_grid_origins {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (N : ℕ) (a c : ℝ) :
    Measurable (fun z => (a-prefixInputOrigin b N z)/(b⁻¹)^N) ∧
    Measurable (fun z => (c-prefixHeightOrigin b lam N (timePhase b N z) (prefixInputOrigin b N z))/lam^N) := by
  have md := (prefixInputOrigin_wholePast b N).mono (wholePast_le b N) le_rfl
  refine ⟨(measurable_const.sub md).div_const _,?_⟩
  let obs z := (timePhase b N z,-prefixInputOrigin b N z/(b⁻¹)^N)
  have m : Measurable obs := (timePhase_measurable b _).prodMk (md.neg.div_const _)
  have h := (measurable_torusHeight hb hs h1).comp (f := obs) m
  exact (measurable_const.sub (measurable_const.mul h).neg).div_const _

/-- Mean growth of the entropy of the actual initial graph, conditional
on the same prefix at both dyadic depths. Any fixed grid translation
works. Natural logarithms account for the factor log 2. -/
theorem takagi_prefix_window_entropy_lower {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam μ t ∧
    ∀ v : ℝ, 1<v → ∀ a c : ℝ,
      let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
      let L (n : ℕ) := ⌊v*n⌋₊
      let H (j n : ℕ) := prefixGridEntropy b lam μ (N n) a c (((2:ℝ)⁻¹)^j)
      ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
        t-ε ≤ (H (L n) n - H n n)/(((L n:ℝ)-n)*Real.log 2) := by
  obtain ⟨t,tp,t1,law,estimate⟩ := takagi_planar_window_entropy_lower hb hs h1 μ hμ erg
  refine ⟨t,tp,t1,law,?_⟩
  intro v hv a c N L H
  let A (n : ℕ) z := (a-prefixInputOrigin b (N n) z)/(b⁻¹)^(N n)
  let C (n : ℕ) z := (c-prefixHeightOrigin b lam (N n) (timePhase b (N n) z) (prefixInputOrigin b (N n) z))/lam^(N n)
  have mA n : Measurable (A n) := (measurable_prefix_grid_origins hb hs h1 (N n) a c).1
  have mC n : Measurable (C n) := (measurable_prefix_grid_origins hb hs h1 (N n) a c).2
  have bound := estimate v hv A C A C mA mC mA mC
  intro ε hp
  filter_upwards [bound ε hp] with n hn
  change t-ε ≤ (prefixGridEntropy .. - prefixGridEntropy ..) / _
  rw [prefix_grid_entropy_recenter hb hs h1 μ (N n) a c (pow_pos (by norm_num) (L n)),
      prefix_grid_entropy_recenter hb hs h1 μ (N n) a c (pow_pos (by norm_num) n)]
  exact hn

end Takagi
