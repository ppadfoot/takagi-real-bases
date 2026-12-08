import Takagi.Prof.PLBasic
import Takagi.PrefixGraphLaw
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

/-! Conditional law of the graph at the beginning of a prefix. Both
translations in the diagonal affine map are determined by the observed
past at its terminal time. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem prefixInputOrigin_wholePast (b : ℝ) (N : ℕ) :
    Measurable[wholePast b N] (prefixInputOrigin b N) := by
  have mo : Measurable[wholePast b N] (finiteObservation b N N) :=
    Measurable.of_comap_le (show pastFiltration b N N ≤ wholePast b N from le_iSup _ _)
  apply Finset.measurable_sum; intro i hi
  let k : Fin N := ⟨i,Finset.mem_range.1 hi⟩
  have md := (measurable_of_countable (f := ((↑) : ℤ → ℝ))).comp (((measurable_pi_apply k).comp mo.snd).fst)
  have mc := unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp mo.fst.snd)
  have digit (z : IntervalSource) : ((finiteObservation b N N z).2 k).1=timeDigit b i z := by
    simp [finiteObservation,trajectoryLabel,k]
  have cut (z : IntervalSource) : unitRep ((finiteObservation b N N z).1.2 i)=timeCut b i z := by
    simpa [finiteObservation,wordParameter] using futureDrivers_cut b 0 z i
  have meas := (measurable_const (a := (b⁻¹)^(i+1))).mul (md.sub mc)
  convert meas using 1
  funext z
  change _ * timeOffset b i z = _ * ((((finiteObservation b N N z).2 k).1 : ℝ) - unitRep ((finiteObservation b N N z).1.2 i))
  rw [digit,cut]; rfl

private theorem prefix_origin_succ (b : ℝ) (n : ℕ) (z : IntervalSource) :
    prefixInputOrigin b (n+1) z = prefixInputOrigin b n z + (b⁻¹)^(n+1)*timeOffset b n z := by
  simp only [prefixInputOrigin,Finset.sum_range_succ]

/-- The height translation can be read from just the terminal phase
and the horizontal translation, by evaluating the graph at abscissa zero. -/
def prefixHeightOrigin (b lam : ℝ) (N : ℕ) (V : PhaseSpace) (d : ℝ) : ℝ :=
  -(lam^N * torusHeight b lam V (-d/(b⁻¹)^N))

theorem prefix_height_pullback {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (N : ℕ) (z : IntervalSource) :
    ∀ u : ℝ, torusHeight b lam (timePhase b 0 z) (prefixInputOrigin b N z+(b⁻¹)^N*u) =
      prefixHeightOrigin b lam N (timePhase b N z) (prefixInputOrigin b N z) + lam^N * torusHeight b lam (timePhase b N z) u := by
  have bp := zero_lt_one.trans hb
  have sim (n : ℕ) : ∃ q : ℝ, ∀ u : ℝ,
      torusHeight b lam (timePhase b 0 z) (prefixInputOrigin b n z+(b⁻¹)^n*u) =
      q+lam^n*torusHeight b lam (timePhase b n z) u := by
    induction n with
    | zero => exact ⟨0,fun u => by simp [prefixInputOrigin]⟩
    | succ n ih =>
      obtain ⟨q,H⟩ := ih
      let d := timeOffset b n z
      let V := timePhase b n z
      refine ⟨q + lam^(n+1)*torusHeight b lam (phaseShift V) d,fun u => ?_⟩
      have arg : prefixInputOrigin b (n+1) z+(b⁻¹)^(n+1)*u =
          prefixInputOrigin b n z+(b⁻¹)^n*((u+d)/b) := by
        rw [prefix_origin_succ,pow_succ]; dsimp [d]; ring
      rw [arg,H,torusHeight_branch hb hs h1,Nat.cast_succ,(time_branch bp.ne' n z).2]
      dsimp [V,d]; ring
  obtain ⟨q,H⟩ := sim N
  let d := prefixInputOrigin b N z
  have E := H (-d/(b⁻¹)^N)
  have atZero : prefixInputOrigin b N z+(b⁻¹)^N*(-d/(b⁻¹)^N)=0 := by
    dsimp [d]; field_simp [bp.ne']
  rw [atZero,show torusHeight b lam (timePhase b 0 z) 0=0 by simp [torusHeight]] at E
  intro u; rw [H]; unfold prefixHeightOrigin; dsimp [d] at E; linarith

def prefixGraphState (b : ℝ) (N : ℕ) (z : IntervalSource) : PrefixGraphState :=
  (parentObservation b N z,prefixInputOrigin b N z)

def prefixGraphPoint (b lam : ℝ) (N : ℕ) (p : PrefixGraphState × ℝ) : ℝ × ℝ :=
  let V := p.1.1.1.1
  let d := p.1.2
  (d+(b⁻¹)^N*p.2,prefixHeightOrigin b lam N V d+lam^N*torusHeight b lam V p.2)

set_option maxHeartbeats 1000000 in
theorem measurable_prefixGraphPoint {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (N : ℕ) :
    Measurable (prefixGraphPoint b lam N) := by
  let v (p : PrefixGraphState × ℝ) := p.1.1.1.1
  have mv : Measurable v := measurable_fst.fst.fst.fst
  have md : Measurable (fun p : PrefixGraphState × ℝ => p.1.2) := measurable_fst.snd
  have height (f : PrefixGraphState × ℝ → ℝ) (mf : Measurable f) :
      Measurable (fun p => torusHeight b lam (v p) (f p)) := by
    let obs p := (v p,f p)
    have mm : Measurable obs := mv.prodMk mf
    have H := (measurable_torusHeight hb hs h1).comp (f := obs) mm
    exact H
  exact (md.add (measurable_const.mul measurable_snd)).prodMk
    ((measurable_const.mul (height _ (md.neg.div_const _))).neg.add (measurable_const.mul (height _ measurable_snd)))

/-- The law of the initial graph point together with the marked state
equals the affine image of normalized length at the terminal state.
This continues to hold with any further observable of the whole past. -/
theorem prefix_graph_marked_joint {S : Type*} [MeasurableSpace S] {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (N : ℕ)
    (mark : IntervalSource → S) (hm : Measurable[wholePast b N] mark) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let s (z : IntervalSource) := (parentObservation b N z,(prefixInputOrigin b N z,mark z))
    let point (p : (ParentObservation × (ℝ × S)) × ℝ) := prefixGraphPoint b lam N ((p.1.1,p.1.2.1),p.2)
    let mp : Measurable point := (measurable_prefixGraphPoint hb hs h1 N).comp
      ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd)
    P.map (fun z => (s z,(timeInput 0 z,sampledHeight b lam z))) =
      P.map s ⊗ₘ observableKernel (parentKernel.comap Prod.fst measurable_fst) point mp := by
  intro P s point mp
  have m := (prefixInputOrigin_wholePast b N).prodMk hm
  have ms := ((parentObservation_wholePast b N).prodMk m).mono (wholePast_le b N) le_rfl
  have joint := parentObservation_marked_joint hb μ hμ N _ m
  have law := observableKernel_joint P (P.map s) _ s (timeInput N) ms (timeInput_measurable N) joint point mp
  have eq (z : IntervalSource) : (timeInput 0 z,sampledHeight b lam z) = point (s z,timeInput N z) := by
    have X := prefix_input_pullback (zero_lt_one.trans hb).ne' N z
    refine Prod.ext X ?_
    change torusHeight b lam (timePhase b 0 z) (timeInput 0 z) = _
    rw [X]; exact prefix_height_pullback hb hs h1 N z _
  simpa only [←eq] using law

end Takagi.Prof