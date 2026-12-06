import Takagi.HeightEntropy

/-! Revealing the horizontal coordinate identifies the realized branch.
Its posterior information at the graph point is zero even when different
height branches overlap completely. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ProbabilityTheory Topology

variable {X S E : Type*} [MeasurableSpace X] [MeasurableSpace S] [MetricSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [HasBesicovitchCovering E]

theorem restricted_branch_information_zero {μ : Measure X}
    (m : Measure S) [IsFiniteMeasure m] (ρ ν : Kernel S E) [IsFiniteKernel ρ] [IsMarkovKernel ν]
    (s : X → S) (Z : X → E) (ms : Measurable s) (mz : Measurable Z)
    (joint : μ.map (fun x => (s x,Z x))=m ⊗ₘ ρ)
    (cell : ∀ᵐ x ∂μ, ∃ A : Set E, MeasurableSet A ∧ ρ (s x)=(ν (s x)).restrict A)
    {r : ℕ → ℝ} (small : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᵐ x ∂μ, limitingInfo ρ ν s Z r x=0 := by
  let B (z : S × E) := liminf (fun n => branchBallInfo (ρ z.1) (ν z.1) z.2 (r n)) atTop
  have mB : Measurable B := Measurable.liminf (fun n => measurable_branchBallInfo ρ ν _)
  let N := {z : S × E | B z≠0}
  have mN : MeasurableSet N := (measurableSet_eq_fun mB measurable_const).compl
  let mass (a : S) := ρ a (Prod.mk a ⁻¹' N)
  have mm : Measurable mass := Kernel.measurable_kernel_prodMk_left (κ := ρ) mN
  have test : MeasurableSet {z : S × E | mass z.1=0 → z∉N} := by
    have m0 : MeasurableSet {z : S × E | mass z.1=0} := (mm.comp measurable_fst) (measurableSet_singleton 0)
    convert m0.compl.union mN.compl using 1
    ext z; simp [imp_iff_not_or]
  have each (a : S) : ∀ᵐ z ∂ρ a, mass a=0 → (a,z)∉N := by
    by_cases zero : mass a=0
    · exact (measure_zero_iff_ae_nmem.1 zero).mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ h => (zero h).elim
  have H := Measure.ae_compProd_of_ae_ae (μ := m) test (Eventually.of_forall each)
  rw [←joint,ae_map_iff (ms.prodMk mz).aemeasurable test] at H
  filter_upwards [cell,H] with x cell obs
  apply not_ne_iff.1 (obs ?_)
  obtain ⟨A,mA,split⟩ := cell
  apply measure_zero_iff_ae_nmem.2
  rw [split]
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (ν (s x)) A] with z lim
  change ¬(liminf (fun n => branchBallInfo (ρ (s x)) (ν (s x)) z (r n)) atTop ≠ 0)
  rw [split]
  have ratio := ((ENNReal.continuousAt_toReal (x := 1) (by simp)).tendsto.comp (lim.comp small))
  have RI : Tendsto (fun n => branchBallInfo ((ν (s x)).restrict A) (ν (s x)) z (r n)) atTop (𝓝 0) := by
    have H := ((Real.continuousAt_log (x := (1:ℝ)) one_ne_zero).tendsto.comp (by simpa only [ENNReal.toReal_one] using ratio)).neg
    simpa only [Real.log_one,neg_zero,branchBallInfo,Measure.restrict_apply measurableSet_closedBall,
      inter_comm A,Function.comp_apply] using H
  exact fun hn => hn RI.liminf_eq

/-- In a stationary interval coding the branch is the restriction of the
parent to its horizontal child interval. Domination handles endpoints and
rules out any extraneous mass outside the parent. -/
theorem StationaryIntervalCoding.realized_restriction {μ : Measure X} {T : X → X} {m : Measure S}
    {ρ ν : Kernel S ℝ} {s : X → S} {y : X → ℝ} {V : S → PhaseSpace} {b : ℝ}
    (code : StationaryIntervalCoding μ T m ρ ν s y V b) :
    ∀ᵐ x ∂μ, ∃ A : Set ℝ, MeasurableSet A ∧ ρ (s x)=(ν (s x)).restrict A := by
  filter_upwards [code.cell] with x cell
  let A := Icc ((code.left (s (T x))+code.offset (s x))/b) ((code.right (s (T x))+code.offset (s x))/b)
  let C := (ENNReal.ofReal (code.right (s x)-code.left (s x)))⁻¹
  change ρ (s x)=C • volume.restrict A at cell
  refine ⟨A,measurableSet_Icc,le_antisymm ?_ ?_⟩
  · have eq : (ρ (s x)).restrict A=ρ (s x) := by rw [cell,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Icc,inter_self]
    exact eq ▸ Measure.restrict_mono_measure (code.dominated (s x)) A
  · rw [cell,code.parent,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Icc]
    intro U
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_left' ((Measure.restrict_mono_set volume inter_subset_left) U) _

/-- Conditioning on the full point (input, height) removes all posterior
branch entropy. Its first coordinate recovers the interval membership. -/
theorem takagi_graph_posterior_zero {μ : Measure X} {T : X → X} {m : Measure S} [IsFiniteMeasure m]
    (ρ ν : Kernel S ℝ) [IsFiniteKernel ρ] [IsMarkovKernel ν] (s : X → S) (y : X → ℝ) (V : S → PhaseSpace)
    {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (code : StationaryIntervalCoding μ T m ρ ν s y V b)
    {r : ℕ → ℝ} (small : Tendsto r atTop (𝓝[>] 0)) :
    let G (z : S × ℝ) : ℂ := ⟨z.2,torusHeight b lam (V z.1) z.2⟩
    let mG : Measurable G := by
      dsimp only [G]; simp only [Complex.mk_eq_add_mul_I]
      exact (Complex.continuous_ofReal.measurable.comp measurable_snd).add
        ((Complex.continuous_ofReal.measurable.comp (measurable_height_state V code.mV hb hs h1)).mul_const _)
    let κ := observableKernel ρ G mG
    let η := observableKernel ν G mG
    ∀ᵐ x ∂μ, limitingInfo κ η s (fun x => G (s x,y x)) r x=0 := by
  intro G mG κ η
  apply restricted_branch_information_zero m κ η s _ code.ms (mG.comp (code.ms.prodMk code.my))
    (observableKernel_joint μ m ρ s y code.ms code.my code.joint G mG) _ small
  filter_upwards [code.realized_restriction] with x h
  obtain ⟨A,mA,law⟩ := h
  let D := Complex.re ⁻¹' A
  have mD : MeasurableSet D := Complex.continuous_re.measurable mA
  refine ⟨D,mD,?_⟩
  let f (z : ℝ) := G (s x,z)
  have mf : Measurable f := mG.comp measurable_prodMk_left
  change (ρ (s x)).map f=((ν (s x)).map f).restrict D
  rw [law,Measure.restrict_map mf mD]; rfl

end Takagi
