import Takagi.MarkedVariableTest
import Takagi.HeightGridEntropy

/-! Exact dimension of a scalar observation at its recorded state gives
the dyadic score rate used in a projected window. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

theorem scalar_address_information_rate {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : Kernel S ℝ) [IsMarkovKernel κ]
    {s : Ω → S} {y : Ω → ℝ} (ms : Measurable s) (my : Measurable y)
    (joint : P.map (fun x => (s x,y x)) = P.map s ⊗ₘ κ)
    {R : ℝ} (hR : 0 ≤ R) (supp : ∀ v, ∀ᵐ a ∂κ v, a ∈ Icc (-R) R)
    {t : ℝ} (t1 : t ≤ 1) (rate : ∀ᵐ x ∂P, Tendsto (fun r : ℝ =>
      Real.log ((κ (s x)).real (ball (y x) r)) / Real.log r) (𝓝[>] 0) (𝓝 t)) :
    (∀ i, ∀ᵐ x ∂P, κ (s x) (scalarAddress i ⁻¹' {scalarAddress i (y x)}) ≠ 0) ∧
    (∀ i, Integrable (fun x => scalarCellInfo (κ (s x)) i (y x)) P) ∧
    Tendsto (fun i : ℕ => (∫ x, scalarCellInfo (κ (s x)) i (y x) ∂P)/i) atTop (𝓝 (t*Real.log 2)) := by
  have eq := ae_of_ae_map ms.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd ms my κ joint)
  have Y : ∀ᵐ x ∂P, y x ∈ Icc (-R) R := by
    have B : ∀ᵐ q : S × ℝ ∂P.map (fun x => (s x,y x)), q.2 ∈ Icc (-R) R := by
      rw [joint]
      exact Measure.ae_compProd_of_ae_ae (measurable_snd measurableSet_Icc) (Eventually.of_forall supp)
    exact ae_of_ae_map (ms.prodMk my).aemeasurable B
  let r (i : ℕ) := ((2:ℝ)⁻¹)^i
  have rp i : 0<r i ∧ r i≤1 := ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  have tiny : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have gr i : scalarGridIndex 0 (r i)=scalarAddress i := by
    funext x; simp [scalarGridIndex,scalarAddress,r,div_eq_mul_inv,inv_pow,mul_comm]
  have same i : (fun x => scalarCellInfo (κ (s x)) i (y x)) =ᵐ[P]
    fun x => -Real.log ((condDistrib y s P (s x)).real (scalarAddress i ⁻¹' {scalarAddress i (y x)})) :=
    eq.mono fun x e => congrArg (fun m : Measure ℝ => scalarCellInfo m i (y x)) e
  have stats i : Integrable (fun x => scalarCellInfo (κ (s x)) i (y x)) P ∧
      (∫ x, scalarCellInfo (κ (s x)) i (y x) ∂P)=∫ x, scalarGridEntropy (κ (s x)) 0 (r i) ∂P := by
    let A := Finset.Icc (scalarAddress i (-R)) (scalarAddress i R)
    have mono : Monotone (scalarAddress i) := fun _ _ h => Int.floor_le_floor (mul_le_mul_of_nonneg_left h (by positivity))
    have rangeA : ∀ᵐ x ∂P, scalarAddress i (y x)∈A := Y.mono fun x hx => Finset.mem_Icc.2 ⟨mono hx.1,mono hx.2⟩
    have H := finite_conditional_information P ms my (measurable_scalarAddress i) A rangeA
    refine ⟨H.1.congr (same i).symm,(integral_congr_ae (same i)).trans (H.2.2.trans ?_)⟩
    apply integral_congr_ae; filter_upwards [eq] with x e
    unfold observationEntropy scalarGridEntropy scalarGridCell; rw [gr,←e]
  have pos i : ∀ᵐ x ∂P, κ (s x) (scalarAddress i ⁻¹' {scalarAddress i (y x)})≠0 := by
    have h := conditional_law_refine_cell P ms my (measurable_scalarAddress i) measurable_id
    filter_upwards [h,eq] with x hx e; rw [e]; exact hx.1
  refine ⟨pos,fun n => (stats n).1,?_⟩
  have mean := mean_clipped_rate P κ ms my joint (r := r) rp tiny t1 rate
  have grid := moving_grid_rate P κ ms hR supp rp tiny mean (fun _ => id) (fun _ => MeasurePreserving.id _) (fun _ _ => 0) (fun _ => measurable_const)
  apply (grid.mul_const (Real.log 2)).congr'; filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (∫ x, scalarGridEntropy (κ (s x)) 0 (r n) ∂P)/(-Real.log (r n))*Real.log 2=_
  rw [(stats n).2]; dsimp [r]; rw [Real.log_pow,Real.log_inv]
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne',show (n:ℝ)≠0 by exact_mod_cast hn.ne']; ring

end Takagi
