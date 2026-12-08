import Takagi.RandomPrefixInformation
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.ZeroPhaseLaw
import Takagi.Prof.HeightBranch
import Takagi.Prof.HeightEntropy
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.StripMass
import Takagi.Prof.WitnessGrid
import Takagi.Prof.DyadicTransfer
import Takagi.Prof.WindowSquare
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.Prof.TransferDensity
import Takagi.Prof.SharpTransfer
import Takagi.Prof.HeightPower
import Takagi.Prof.IntervalHeightBound
import Takagi.Prof.TrajectoryEntropy
import Takagi.Prof.PrefixGraphLaw
import Takagi.Prof.HeightWindowSampling
import Takagi.Prof.PhaseHeightDimension
import Takagi.Prof.HeightGridEntropy
import Takagi.Prof.PlanarEntropyWindow
import Takagi.Prof.PrefixEntropyWindow
import Takagi.WindowInformation

/-! Conditional sampling of the planar graph after adjoining the independent
grid shift. Compute the mean information of the actual half-open cell
from the fixed-shift prefix entropies, retaining the original parent. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

def planarSample (b lam : ℝ) (z : IntervalSource) : Fin 2 → ℝ :=
  planarCoordinates (timeInput 0 z,sampledHeight b lam z)

/-- The shifted graph law remains valid after retaining any terminal-past observable. -/
theorem random_grid_mark_condDistrib {S : Type*} [MeasurableSpace S] {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (N : ℕ) (mark : IntervalSource → S) (hm : Measurable[wholePast b N] mark) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let data (p : IntervalSource × (Fin 2 → PhaseCircle)) := ((mark p.1,planarGridOrigin p.2),prefixGraphState b N p.1)
    let V (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarSample b lam p.1-planarGridOrigin p.2
    ∀ᵐ p ∂P, condDistrib V data P (data p) =
      (prefixGraphMeasure b lam N (prefixGraphState b N p.1)).map (fun q => planarCoordinates q-planarGridOrigin p.2) := by
  intro P data V
  let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
  let s (z : IntervalSource) := (parentObservation b N z,(prefixInputOrigin b N z,mark z))
  let point (z : IntervalSource) := (timeInput 0 z,sampledHeight b lam z)
  have joint := prefix_graph_marked_joint hb hs h1 μ hμ N _ hm
  let recd (q : (ParentObservation × (ℝ × S)) × (Fin 2 → PhaseCircle)) : (S × (Fin 2 → ℝ)) × PrefixGraphState :=
    ((q.1.2.2,planarGridOrigin q.2),(q.1.1,q.1.2.1))
  let back (q : (S × (Fin 2 → ℝ)) × PrefixGraphState) := (q.2.1,(q.2.2,q.1.1))
  let out (q : ((S × (Fin 2 → ℝ)) × PrefixGraphState) × (ℝ × ℝ)) := planarCoordinates q.2-q.1.1.2
  have mr : Measurable recd := (measurable_fst.snd.snd.prodMk (measurable_planarGridOrigin.comp measurable_snd)).prodMk
    (measurable_fst.fst.prodMk measurable_fst.snd.fst)
  have mb : Measurable back := measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst.fst)
  have mo : Measurable out := (measurable_planarCoordinates.comp measurable_snd).sub measurable_fst.fst.snd
  have mx : Measurable point := (timeInput_measurable 0).prodMk (measurable_sampledHeight hb hs h1)
  have ms : Measurable s := (measurable_parentObservation b N).prodMk
    (((prefixInputOrigin_wholePast b N).mono (wholePast_le b N) le_rfl).prodMk (hm.mono (wholePast_le b N) le_rfl))
  have J := independent_record_joint P₀ (gridShiftLaw 2) ms mx _ joint mr mb (fun _ => rfl) mo
  have md : Measurable data := mr.comp ((ms.comp measurable_fst).prodMk measurable_snd)
  have mv : Measurable V := mo.comp (md.prodMk (mx.comp measurable_fst))
  have eq := condDistrib_ae_eq_of_measure_eq_compProd md mv _ J
  exact (ae_of_ae_map md.aemeasurable eq).mono fun _ e => e.symm

/-- Conditional distribution of the very observation entering the random-grid
CP theorem, given the initial state, independent grid translation and prefix.
The only operation on the fixed-grid graph law is translation of coordinates. -/
theorem random_grid_prefix_condDistrib {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (N : ℕ) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let data := planarPrefixRecord b N
    let V (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarSample b lam p.1-planarGridOrigin p.2
    ∀ᵐ p ∂P, condDistrib V data P (data p) =
      (prefixGraphMeasure b lam N (prefixGraphState b N p.1)).map (fun q => planarCoordinates q-planarGridOrigin p.2) :=
  random_grid_mark_condDistrib hb hs h1 μ hμ N (parentObservation b 0)
    ((parentObservation_wholePast b 0).mono (wholePast_zero_le_prefix (zero_lt_one.trans hb).ne' N) le_rfl)

theorem measurable_planarSample {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    Measurable (planarSample b lam) := measurable_planarCoordinates.comp
  ((timeInput_measurable 0).prodMk (measurable_sampledHeight hb hs h1))

/-- At every endpoint the expected original-cell information under the
independent random grid equals the grid average of the fixed-shift prefix
entropies. The half-open cells are identified even at their boundaries. -/
theorem random_grid_prefix_information {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (N j : ℕ) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let v (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarSample b lam p.1-planarGridOrigin p.2
    let I := prefixCellInformation P (planarPrefixRecord b N) 0 v j
    let h := ((2:ℝ)⁻¹)^j
    let H (g : Fin 2 → PhaseCircle) := prefixGridEntropy b lam μ N (planarGridOrigin g 0) (planarGridOrigin g 1) h
    Integrable I P ∧ Integrable H (gridShiftLaw 2) ∧ (∫ p, I p ∂P) = ∫ g, H g ∂gridShiftLaw 2 := by
  intro P v I h H
  let data := planarPrefixRecord b N
  let f (y : Fin 2 → ℝ) := translatedCell 0 y j
  have md := measurable_planarPrefixRecord b N
  have mv : Measurable v := ((measurable_planarSample hb hs h1).comp measurable_fst).sub (measurable_planarGridOrigin.comp measurable_snd)
  have mf : Measurable f := (translated_cell_measurable (a := fun _ : Fin 2 → ℝ => 0) (u := id) measurable_const measurable_id j).1
  obtain ⟨R,Rp,bound⟩ := torus_unit_bound hb hs h1
  let A := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc ⌊(2:ℝ)^j*(-R-2)⌋ ⌊(2:ℝ)^j*(R+2)⌋)
  have vis (p : IntervalSource × (Fin 2 → PhaseCircle)) : f (v p) ∈ A := by
    apply Fintype.mem_piFinset.2; intro i
    have X := (unitRep_spec (p.1.2 0)).1
    change 0 ≤ timeInput 0 p.1 ∧ timeInput 0 p.1<1 at X
    have Y : |sampledHeight b lam p.1| ≤ R := bound _ _ ⟨X.1,X.2.le⟩
    have G := (unitRep_spec (p.2 i)).1
    change 0 ≤ planarGridOrigin p.2 i ∧ planarGridOrigin p.2 i < 1 at G
    have bb : -R-2 ≤ v p i ∧ v p i ≤ R+2 := by
      change _ ≤ (if i=0 then timeInput 0 p.1 else sampledHeight b lam p.1)-planarGridOrigin p.2 i ∧
        (if i=0 then timeInput 0 p.1 else sampledHeight b lam p.1)-planarGridOrigin p.2 i ≤ _
      rcases abs_le.1 Y with ⟨yl,yu⟩
      by_cases e : i=0
      · subst i; simp only [if_true]; constructor <;> linarith [X.1,X.2,G.1,G.2]
      · simp only [e,if_false]; constructor <;> linarith [G.1,G.2]
    have zp : 0 ≤ (2:ℝ)^j := by positivity
    change ⌊(2:ℝ)^j * (v p i-(0 : Fin 2 → ℝ) i)⌋ ∈ Finset.Icc _ _
    simp only [Pi.zero_apply,sub_zero]
    exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_left bb.1 zp),Int.floor_le_floor (mul_le_mul_of_nonneg_left bb.2 zp)⟩
  obtain ⟨ii,ie,av⟩ := finite_conditional_information P md mv mf A (Eventually.of_forall vis)
  let B (p : IntervalSource × (Fin 2 → PhaseCircle)) := observationEntropy
    (prefixGraphMeasure b lam N (prefixGraphState b N p.1))
    (fun q => (scalarGridIndex (planarGridOrigin p.2 0) h q.1,scalarGridIndex (planarGridOrigin p.2 1) h q.2))
  have eq := (random_grid_prefix_condDistrib hb hs h1 μ hμ N).mono (fun p law => show
      observationEntropy (condDistrib v data P (data p)) f = B p from by
    rw [law,observationEntropy_map _ (measurable_planarCoordinates.sub measurable_const) mf]
    apply integral_congr_ae; apply Eventually.of_forall; intro q
    have value (w : ℝ × ℝ) (i : Fin 2) :
        f (planarCoordinates w-planarGridOrigin p.2) i =
        scalarGridIndex (planarGridOrigin p.2 i) h (planarCoordinates w i) := by
      change ⌊(2:ℝ)^j*((planarCoordinates w i-planarGridOrigin p.2 i)-0)⌋ = ⌊_/((2:ℝ)⁻¹)^j⌋
      rw [inv_pow,div_inv_eq_mul,sub_zero,mul_comm]
    have cells : ((f ∘ fun w => planarCoordinates w-planarGridOrigin p.2) ⁻¹' {f (planarCoordinates q-planarGridOrigin p.2)}) =
        ((fun w : ℝ × ℝ => (scalarGridIndex (planarGridOrigin p.2 0) h w.1,scalarGridIndex (planarGridOrigin p.2 1) h w.2)) ⁻¹'
         {(scalarGridIndex (planarGridOrigin p.2 0) h q.1,scalarGridIndex (planarGridOrigin p.2 1) h q.2)}) := by
      ext w
      change f (planarCoordinates w-planarGridOrigin p.2)=f (planarCoordinates q-planarGridOrigin p.2) ↔ _
      constructor
      · intro same
        exact Prod.ext (by simpa [value,planarCoordinates] using congrFun same 0)
          (by simpa [value,planarCoordinates] using congrFun same 1)
      · intro same
        change (_,_) = (_,_) at same
        funext i; fin_cases i
        · simpa [value,planarCoordinates] using congrArg Prod.fst same
        · simpa [value,planarCoordinates] using congrArg Prod.snd same
    exact congrArg (fun U : Set (ℝ × ℝ) => -Real.log ((prefixGraphMeasure b lam N (prefixGraphState b N p.1)).real U)) cells)
  have ib : Integrable B P := ie.congr eq
  refine ⟨ii,ib.integral_prod_right,av.trans ((integral_congr_ae eq).trans ?_)⟩
  exact integral_prod_symm B ib

end Takagi.Prof