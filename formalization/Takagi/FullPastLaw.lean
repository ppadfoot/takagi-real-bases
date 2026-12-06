import Takagi.FiniteStateLaw
import Takagi.ConditionalIntervals

/-! Conditional input at infinite depth on the stationary source. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory

noncomputable def forgetOldest (n : ℕ) (s : FiniteObservation (n+1)) : FiniteObservation n :=
  ((s.1.1,fun i => s.1.2 (i+1)),fun i => s.2 i.succ)

theorem forgetOldest_observation (b : ℝ) (j : ℤ) (n : ℕ) (z : IntervalSource) :
    forgetOldest n (finiteObservation b j (n+1) z)=finiteObservation b j n z := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · change futureDrivers b (j-((n+1:ℕ):ℤ)) z.2 ((i+1)+1)=futureDrivers b (j-n) z.2 (i+1)
    rw [←(unitRep_spec (futureDrivers b _ _ _)).2,←(unitRep_spec (futureDrivers b (j-n) z.2 (i+1))).2]
    congr 1
    rw [futureDrivers_cut,futureDrivers_cut]
    congr 1; omega
  · change trajectoryLabel b (j-((n+1:ℕ):ℤ)+(i.succ.val:ℤ)) z=trajectoryLabel b (j-(n:ℤ)+(i.val:ℤ)) z
    congr 1; simp; omega

theorem measurable_forgetOldest (n : ℕ) : Measurable (forgetOldest n) :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (i+1)).comp (measurable_snd.comp measurable_fst))).prodMk
    (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd)

noncomputable def pastFiltration (b : ℝ) (j : ℤ) : Filtration ℕ (inferInstance : MeasurableSpace IntervalSource) where
  seq n := MeasurableSpace.comap (finiteObservation b j n) inferInstance
  mono' := by
    apply monotone_nat_of_le_succ; intro n
    have H : finiteObservation b j n=forgetOldest n ∘ finiteObservation b j (n+1) :=
      funext fun z => (forgetOldest_observation b j n z).symm
    rw [H,←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_forgetOldest n).comap_le
  le' n := (measurable_finiteObservation b j n).comap_le

/-- Under any stationary phase law, conditional on the terminal phase,
all cuts and every past label, the input has normalized length on its
positive-length surviving interval. -/
theorem fullPast_conditional_length {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j : ℤ) (A : Set ℝ) (mA : MeasurableSet A) :
    let P := intervalSourceLaw (μ : Measure PhaseSpace)
    ∀ᵐ z ∂P, (P[(timeInput j ⁻¹' A).indicator (fun _ => (1:ℝ))|⨆ n, pastFiltration b j n]) z =
      (volume ((⋂ n, pastInterval b j z n) ∩ A)).toReal/(volume (⋂ n, pastInterval b j z n)).toReal := by
  intro P
  apply conditional_interval_limit P (pastFiltration b j) (timeInput j) (fun n z => pastInterval b j z n)
    _ A mA (fun n => finiteObservation_condExp hb μ hμ j n A mA)
  filter_upwards [pastInterval_positive_length hb μ hμ j] with z pos
  exact ⟨pastInterval_nested (zero_lt_one.trans hb) j z,fun _ => measurableSet_Ico,
    by change volume (Ico (0:ℝ) 1)≠⊤; simp,pos⟩

end Takagi
