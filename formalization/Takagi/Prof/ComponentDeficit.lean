import Takagi.Prof.PLBasic
import Takagi.ComponentDeficit
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindow
import Takagi.Prof.PastWindowMass
import Takagi.Prof.FiniteStateLaw
import Takagi.Prof.FullPastLaw
import Takagi.Prof.PastEndpoints
import Takagi.Prof.ParentSampling
import Takagi.Prof.LabelledSampling
import Takagi.Prof.HeightEntropy
import Takagi.Prof.StationaryCoding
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
import Takagi.Prof.HorizontalGridEntropy
import Takagi.Prof.PlanarEntropyWindow
import Takagi.Prof.PrefixEntropyWindow
import Takagi.Prof.RandomPrefixInformation
import Takagi.BlockCells
import Takagi.Prof.VerticalRefinement
import Takagi.ConditionalLikelihood

/-! Removing the auxiliary vertical prefix from the realised block
estimate. All comparisons retain the same random grid and coarse cell. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem coarsen_block {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {h : Ω → T} {v : Ω → Fin d → ℝ}
    (ms : Measurable s) (mh : Measurable h) (mv : Measurable v) {read : T → S} (mr : Measurable read)
    (recover : ∀ x, read (h x)=s x) (k l : ℕ) (hl : 0<l) {L t : ℝ} (hL : 0<L) (ht : 0≤t) :
    let Y := cellWindowPair μ s (fun _ => 0) v k
    let B := cellWindowPair μ h (fun _ => 0) v k
    let D (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d) := max 0 (t-cellInformation (dyadicWord l) p/L)
    (∫ x, D (Y x) ∂μ) ≤ (∫ x, D (B x) ∂μ)+1/L := by
  intro Y B D
  let c (x : Ω) := translatedCell 0 (v x) k
  let pt (x : Ω) := translatedCellPoint 0 (v x) k
  let coarse (x : Ω) := (s x,c x)
  let fine (x : Ω) := (h x,c x)
  let R (p : T × (Fin d → ℤ)) := (read p.1,p.2)
  have mc : Measurable c := (translated_cell_measurable (a := fun _ => 0) measurable_const mv k).1
  have mp : Measurable pt := (translated_cell_measurable (a := fun _ => 0) measurable_const mv k).2
  have fr x : R (fine x)=coarse x := Prod.ext (recover x) rfl
  have mR : Measurable R := (mr.comp measurable_fst).prodMk measurable_snd
  have mword := measurable_dyadicWord d l
  let lab := dyadicWord (d := d) l ∘ pt
  let κ := observableKernel (condDistrib pt fine μ)
    (fun p : (T × (Fin d → ℤ)) × ObservationCube d => dyadicWord l p.2) (mword.comp measurable_snd)
  let α := observableKernel (condDistrib pt coarse μ)
    (fun p : (S × (Fin d → ℤ)) × ObservationCube d => dyadicWord l p.2) (mword.comp measurable_snd)
  let q := α.comap R mR
  have j0 : μ.map (fun x => (fine x,pt x))=μ.map fine ⊗ₘ condDistrib pt fine μ := (compProd_map_condDistrib mp.aemeasurable).symm
  have joint : μ.map (fun x => (fine x,lab x))=μ.map fine ⊗ₘ κ :=
    observableKernel_joint μ (μ.map fine) _ fine pt (mh.prodMk mc) mp j0 (fun p : (T × (Fin d → ℤ)) × ObservationCube d => dyadicWord l p.2) (mword.comp measurable_snd)
  have peq x : κ (fine x) {lab x} = (B x).1.val (dyadicWord l ⁻¹' {dyadicWord l (B x).2}) :=
    Measure.map_apply mword (measurableSet_singleton _)
  have qeq x : q (fine x) {lab x} = (Y x).1.val (dyadicWord l ⁻¹' {dyadicWord l (Y x).2}) := by
    change α (R (fine x)) {lab x} = _
    rw [fr]; exact Measure.map_apply mword (measurableSet_singleton _)
  have nz : ∀ᵐ x ∂μ, κ (fine x) {lab x}≠0 ∧ q (fine x) {lab x}≠0 := by
    filter_upwards [block_cell_information μ mh mv 0 k l hl,block_cell_information μ ms mv 0 k l hl] with x f g
    rw [peq,qeq]; exact ⟨f.1,g.1⟩
  have H := coarsened_information_deficit μ (mh.prodMk mc) (mword.comp mp) κ q joint nz hL ht
  change (∫ x, max 0 (t-(-Real.log (q (fine x) {lab x}).toReal)/L) ∂μ) ≤
    (∫ x, max 0 (t-(-Real.log (κ (fine x) {lab x}).toReal)/L) ∂μ)+1/L at H
  simp_rw [peq,qeq] at H; exact H

private theorem wholePast_nat_mono {b : ℝ} (hb : b≠0) : Monotone (fun n : ℕ => wholePast b (n:ℤ)) :=
  monotone_nat_of_le_succ (fun n => by simpa only [Nat.cast_succ] using wholePast_le_next hb (n:ℤ))

private theorem earlier_prefix_measurable {b : ℝ} (hb : 1<b) {n N : ℕ} (hn : n≤N) :
    Measurable[wholePast b N] (fun z => (parentObservation b 0 z,prefixGraphState b n z)) :=
  ((parentObservation_wholePast b 0).mono (wholePast_zero_le_prefix (zero_lt_one.trans hb).ne' N) le_rfl).prodMk
    (((parentObservation_wholePast b n).prodMk (prefixInputOrigin_wholePast b n)).mono (wholePast_nat_mono (zero_lt_one.trans hb).ne' hn) le_rfl)

private theorem ordinary_block_deficit {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) {n k l : ℕ}
    (hn : n≤heightPrefixDepth lam k) (hl : 0<l) {L t : ℝ} (hL : 0<L) (ht : 0≤t) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let Y := cellWindowPair P (planarPrefixRecord b n) (fun _ => 0) (shiftedPlanarPoint b lam) k
    let I := heightPrefixInformation b lam μ k
    (∫ p, max 0 (t-cellInformation (dyadicWord l) (Y p)/L) ∂P) ≤
      (∫ p, max 0 (t-(I (k+l) p-I k p)/L) ∂P)+1/L := by
  intro P Y I
  let N := heightPrefixDepth lam k
  let v := shiftedPlanarPoint b lam
  have mv : Measurable v := ((measurable_planarSample hb hs h1).comp measurable_fst).sub (measurable_planarGridOrigin.comp measurable_snd)
  let mark (z : IntervalSource) := (parentObservation b 0 z,prefixGraphState b n z)
  have mm : Measurable[wholePast b N] mark := earlier_prefix_measurable hb hn
  let B (p : ShiftedPlanarSource) := ((mark p.1,planarGridOrigin p.2),prefixGraphState b N p.1)
  let read (q : ((ParentObservation × PrefixGraphState) × (Fin 2 → ℝ)) × PrefixGraphState) : PlanarPrefixRecord :=
    ((q.1.1.1,q.1.2),q.1.1.2)
  have mB : Measurable B := (((mm.mono (wholePast_le b N) le_rfl).comp measurable_fst).prodMk
    (measurable_planarGridOrigin.comp measurable_snd)).prodMk
    ((((measurable_parentObservation b N).prodMk ((prefixInputOrigin_wholePast b N).mono (wholePast_le b N) le_rfl))).comp measurable_fst)
  have mr : Measurable read := (measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_fst.fst.snd
  have H := coarsen_block P (measurable_planarPrefixRecord b n) mB mv mr (fun _ => rfl) k l hl hL ht
  have agree : ∀ᵐ p ∂P, condDistrib v B P (B p)=condDistrib v (planarPrefixRecord b N) P (planarPrefixRecord b N p) := by
    filter_upwards [random_grid_mark_condDistrib hb hs h1 μ hμ N mark mm,random_grid_prefix_condDistrib hb hs h1 μ hμ N] with p e f
    exact e.trans f.symm
  refine H.trans_eq (congrArg (· + 1/L) (integral_congr_ae ?_))
  filter_upwards [block_cell_information P mB mv 0 k l hl,agree] with p h a
  rw [h.2]
  unfold prefixCellInformation
  change max 0 (t-(-Real.log ((condDistrib v B P (B p)) _).toReal-(-Real.log ((condDistrib v B P (B p)) _).toReal))/L)=_
  rw [a]; rfl

/-- Uniform block-information deficit for the actual original-prefix
Takagi cell laws. The auxiliary vertical prefix has been removed. -/
theorem planar_block_deficit {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real
        (Metric.ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ k n : ℕ, n≤heightPrefixDepth lam k →
        let Y := cellWindowPair P (planarPrefixRecord b n) (fun _ => 0) (shiftedPlanarPoint b lam) k
        (∫ p, max 0 (t-cellInformation (dyadicWord l) (Y p)/((l:ℝ)*Real.log 2)) ∂P)≤ε := by
  intro P₀ P
  obtain ⟨t,tp,t1,rate,refined⟩ := height_refined_descendant_deficit hb hs h1 μ hμ erg
  refine ⟨t,tp,t1,rate,?_⟩
  intro ε hp
  have lnpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const lnpos
  filter_upwards [refined (ε/2) (half_pos hp),(grow.const_div_atTop 1).eventually_lt_const (half_pos hp), eventually_gt_atTop (0:ℕ)] with l h small hl
  intro k n hn Y
  have bound := ordinary_block_deficit hb hs h1 μ hμ hn hl (mul_pos (show (0:ℝ)<(l:ℝ) by exact_mod_cast hl) lnpos) tp.le
  exact bound.trans (by have := h k; change 1/((l:ℝ)*Real.log 2)<ε/2 at small; linarith)

end Takagi.Prof