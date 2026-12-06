import Takagi.ScalarReferenceRate
import Takagi.LimitProjectionBound
import Takagi.PlanarCPLower

/-! A concrete upper bound for the vertical projections of the same
marked Takagi measures that satisfy the componentwise lower bound. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem parent_scalar_information {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) {t : ℝ} (t1 : t≤1)
    (rate : ∀ᵐ z ∂intervalSourceLaw (μ : Measure PhaseSpace), Tendsto (fun r : ℝ =>
      Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real (ball (sampledHeight b lam z) r))/Real.log r)
       (𝓝[>] 0) (𝓝 t)) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    let κ := parentHeightKernel hb hs h1
    let s := parentObservation b 0
    let y := sampledHeight b lam
    (∀ i, ∀ᵐ x ∂P, κ (s x) (scalarAddress i ⁻¹' {scalarAddress i (y x)})≠0) ∧
    (∀ i, Integrable (fun x => scalarCellInfo (κ (s x)) i (y x)) P) ∧
    Tendsto (fun i : ℕ => (∫ x, scalarCellInfo (κ (s x)) i (y x) ∂P)/i) atTop (𝓝 (t*Real.log 2)) := by
  intro P κ s y
  have ms := measurable_parentObservation b 0
  have my := measurable_sampledHeight hb hs h1
  have joint := parentHeight_joint hb hs h1 μ hμ
  obtain ⟨R,hR,supp⟩ := parent_height_bounded hb hs h1
  exact scalar_address_information_rate P κ ms my joint hR supp t1 rate

/-- The same marked CP limit has mean entropy at least one bit and vanishing
expected realised deficit relative to its stationary height rate. Its
vertical projected information is bounded above by that very rate asymptotically. -/
theorem takagi_planar_cp_vertical_projection {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let len (n : ℕ) := n*n-1
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let M := (windowDepthLaw len).prod P
    let s (p : IntervalSource × (Fin 2 → PhaseCircle)) := parentObservation b 0 p.1
    let a (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarGridOrigin p.2
    let u (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarSample b lam p.1
    let w (n : ℕ) (p : IntervalSource × (Fin 2 → PhaseCircle)) := prefixGraphState b (N n) p.1
    let Z (p : (ℕ → ℕ) × (IntervalSource × (Fin 2 → PhaseCircle))) := ((s p.2,a p.2),u p.2)
    let Y n := sampledWindowPair P len s a u (w n) n
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real
        (Metric.ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∃ (k : ℕ → ℕ) (Q : Kernel _ (ProbabilityMeasure (ObservationCube 2) × ObservationCube 2)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M Z Y k Q ∧
      (∀ᵐ z ∂M.map Z, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) ∧
      Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.2.1 ∂(M.map Z ⊗ₘ Q) ∧
      Tendsto (fun l => ∫ p, blockDeficit t l p.2 ∂(M.map Z ⊗ₘ Q)) atTop (𝓝 0) ∧
      (∀ l : ℕ, (∫ p, projectedInformation l 0 p.2.1 ∂(M.map Z ⊗ₘ Q))*(((l+1:ℕ):ℝ)*Real.log 2)≤((l+2:ℕ):ℝ)*(t*Real.log 2)+5) ∧
      ∀ (E : Type) [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
        (C : Kernel E PlanarPair) [IsMarkovKernel C], (ν ⊗ₘ C).snd=(M.map Z ⊗ₘ Q).snd →
        (∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e)) → ∀ᵐ e ∂ν, t≤cpEntropyDimension (C e) := by
  intro N len P₀ P M s a u w Z Y
  obtain ⟨t,tp,t1,hr,k,Q,mk,mQ,lim,prop,mean,zero,lower⟩ := takagi_planar_cp_lower hb hs h1 μ hμ erg
  letI := mQ
  refine ⟨t,tp,t1,hr,k,Q,mk,mQ,lim,prop,mean,zero,?_,lower⟩
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable a := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample hb hs h1).comp measurable_fst
  have mw (n : ℕ) : Measurable (w n) :=
    (((measurable_parentObservation b (N n)).prodMk ((prefixInputOrigin_wholePast b (N n)).mono (wholePast_le b (N n)) le_rfl))).comp measurable_fst
  have mz : Measurable Z := ((ms.prodMk ma).prodMk mu).comp measurable_snd
  have eq (x : ShiftedPlanarSource) : planarForm 0 (u x)=sampledHeight b lam x.1 := by
    simp [planarForm,u,planarSample,planarCoordinates]
  obtain ⟨pos,it,rate⟩ := parent_scalar_information hb hs h1 μ hμ t1 hr
  let κ := parentHeightKernel hb hs h1
  have fp : MeasurePreserving (Prod.fst : ShiftedPlanarSource → _) P P₀ := ⟨measurable_fst,by simp [P]⟩
  apply marked_window_reference_projection P ms ma mu mw 0 κ _ _ _ mz mk lim
  · intro j; change ∀ᵐ x ∂P, κ (s x) (scalarAddress j ⁻¹' {scalarAddress j (planarForm 0 (u x))})≠0
    simp_rw [eq]; exact fp.quasiMeasurePreserving.ae (pos j)
  · intro j; simp_rw [eq]
    exact (fp.integrable_comp (it j).aestronglyMeasurable).2 (it j)
  · apply rate.congr; intro n; simp_rw [eq]
    let f (z : IntervalSource) := scalarCellInfo (κ (parentObservation b 0 z)) n (sampledHeight b lam z)
    change (∫ x, f x ∂P₀)/n=(∫ x : ShiftedPlanarSource, f x.1 ∂P₀.prod (gridShiftLaw 2))/n
    rw [integral_fun_fst]; simp

end Takagi
