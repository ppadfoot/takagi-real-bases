import Takagi.ExternalProjectedAddress

/-! Projected entropy of differentiable external heights on a fixed direction slice. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem fixed_slope_mass_measurable (q r : ℝ) :
    Measurable (fun p : PlanarPair => projectionKernel (q,p.1)
      (ball (scalarProjection q p.2) r)) := by
  let K : Kernel PlanarPair ℝ := projectionKernel.comap (fun p : PlanarPair => (q,p.1)) (measurable_const.prodMk measurable_fst)
  have B : MeasurableSet {v : PlanarPair × ℝ | dist v.2 (scalarProjection q v.1.2)<r} :=
    measurableSet_lt (measurable_snd.dist
      (measurable_scalarProjection.comp (measurable_const.prodMk measurable_fst.snd))) measurable_const
  exact Kernel.measurable_kernel_prodMk_left (κ := K) B

private theorem fixed_slope_resampling {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : Ω → D} {v : Ω → ObservationCube 2}
    (md : Measurable d) (mv : Measurable v) (q : ℝ) (l : ℕ) :
    let pair := conditionalWindowPair P d v
    let r := ((2:ℝ)⁻¹)^(l+1)
    (∫ x, projectedInformation l q (pair x).1 * depthCost l ∂P) =
      ∫ x, clippedBallInfo (projectionKernel (q,(pair x).1)) r (scalarProjection q (v x)) ∂P := by
  intro pair r
  let K := condDistrib v d P
  let law (z : D) : PlanarLaw := ⟨K z,inferInstance⟩
  let G (p : D × ObservationCube 2) := clippedBallInfo (projectionKernel (q,law p.1)) r (scalarProjection q p.2)
  have hr : 0<r := by positivity
  have sm : r<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have pos : 0<depthCost l := neg_pos.2 (Real.log_neg hr sm)
  have mG : Measurable G := measurable_const.min (Real.measurable_log.comp
    ((fixed_slope_mass_measurable q r).comp
      (((kernelLaw_measurable K).comp measurable_fst).prodMk measurable_snd)).ennreal_toReal).neg
  have ig : Integrable G (P.map (fun x => (d x,v x))) := by
    apply (integrable_const (depthCost l)).mono' mG.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      have h := clippedBallInfo_bounds (projectionKernel (q,law p.1)) hr sm.le (scalarProjection q p.2)
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.1,G] using h.2
  have CE := condExp_prod_ae_eq_integral_condDistrib' md mv.aemeasurable ig
  have eq := (integral_condExp md.comap_le (f := fun x => G (d x,v x)) (μ := P)).symm.trans (integral_congr_ae CE)
  change _ = ∫ x, G (d x,v x) ∂P
  rw [eq]; apply integral_congr_ae; apply Eventually.of_forall; intro x
  let ν := projectionKernel (q,law (d x))
  change (∫ y, clippedBallInfo ν r y / depthCost l ∂ν)*depthCost l = _
  rw [integral_div,div_mul_cancel₀ _ pos.ne']
  exact integral_map (μ := K (d x)) (measurable_scalarProjection.comp
    (measurable_const.prodMk measurable_id)).aemeasurable (clippedBallInfo_integrable ν hr sm.le).aestronglyMeasurable

/-- After localizing so that a fixed direction approximates the derivative,
 resampling the center gives the absolute projected-information upper bound
 for the actual conditional cell measures, uniformly over quadratic windows. -/
theorem differentiable_external_projected_window {Ω S W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] {s : Ω → S} {u o : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (mu : Measurable u) (mo : Measurable o)
    (w : ℕ → Ω → W) (mw : ∀ n, Measurable (w n)) {F : S × ℝ → ℝ} (mF : Measurable F)
    {A : Ω → ℝ} (der : ∀ᵐ x ∂P, HasDerivAt (fun h => F (s x,h)) (A x) (u x 0))
    (m : ℕ) (bounded : ∀ᵐ x ∂P, |A x|≤m)
    (κ : Kernel S ℝ) [IsMarkovKernel κ] {R t : ℝ} (hR : 0≤R) (t1 : t≤1)
    (supp : ∀ z, ∀ᵐ y ∂κ z, y ∈ Icc (-R) R) (q : ℝ) (l : ℕ)
    (close : ∀ᵐ x ∂P, |q-A x|≤((2:ℝ)^(l+3))⁻¹) :
    let Y x := u x 1+F (s x,u x 0)
    P.map (fun x => (s x,Y x))=P.map s ⊗ₘ κ →
    (∀ᵐ x ∂P, Tendsto (fun r : ℝ => Real.log ((κ (s x)).real (ball (Y x) r))/Real.log r)
       (𝓝[>] 0) (𝓝 t)) →
    let d n k x := (((s x,o x),translatedCell (o x) (u x) k),w n x)
    let v k x := translatedCellPoint (o x) (u x) k
    let pair n k := conditionalWindowPair P (d n k) (v k)
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range (n*n), ∫ x, projectedInformation l q (pair n (n+i) x).1 * depthCost l ∂P)/(n:ℝ)^2
        ≤ (l+3:ℕ)*(t*Real.log 2)+(2*(m+2)+1:ℕ)+ε := by
  intro Y joint rate d v pair ε ep
  let L := depthCost l
  let r := ((2:ℝ)⁻¹)^(l+1)
  have hr : 0<r := by positivity
  have sm : r<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hp : 0<L := neg_pos.2 (Real.log_neg hr sm)
  have rad : 4*((2:ℝ)^(l+3))⁻¹=r := by
    dsimp [r]; rw [show l+3=l+1+2 by omega,pow_add,inv_pow]; ring
  have my : Measurable Y := ((measurable_pi_apply 1).comp mu).add (mF.comp (ms.prodMk ((measurable_pi_apply 0).comp mu)))
  let j k x := scalarAddress (k+(l+3)) (Y x)
  have mj k : Measurable (j k) := (measurable_scalarAddress _).comp my
  have md n k : Measurable (d n k) := (((ms.prodMk mo).prodMk (translated_cell_measurable mo mu k).1).prodMk (mw n))
  have mv k : Measurable (v k) := (translated_cell_measurable mo mu k).2
  have mp n k : Measurable (pair n k) :=
    (((kernelLaw_measurable (condDistrib (v k) (d n k) P)).comp (md n k)).prodMk (mv k))
  let p n k x := (condDistrib (j k) (d n k) P (d n k x)) {j k x}
  have ma n k : Measurable (p n k) := by
    let K := condDistrib (j k) (d n k) P
    have H : Measurable (fun z : _ × ℤ => K z.1 {z.2}) :=
      measurable_from_prod_countable (fun i => K.measurable_coe (measurableSet_singleton i))
    exact H.comp ((md n k).prodMk (mj k))
  let ballMass n k x := projectionKernel (q,(pair n k x).1) (ball (scalarProjection q (v k x)) r)
  have mb n k : Measurable (ballMass n k) := (fixed_slope_mass_measurable q r).comp (mp n k)
  let bad k := {x | ∃ n, ballMass n k x<p n k x}
  have mBad k : MeasurableSet (bad k) := by
    dsimp only [bad]; rw [Set.setOf_exists]; exact MeasurableSet.iUnion (fun n => measurableSet_lt (mb n k) (ma n k))
  have cmp := conditional_external_atom_projection P ms mu mo w mw mF der (l+3)
  have good : ∀ᵐ x ∂P, ∀ᶠ k : ℕ in atTop, x ∉ bad k := by
    filter_upwards [cmp,close] with x hx hq
    filter_upwards [hx] with k hk
    rintro ⟨n,hn⟩
    exact not_lt_of_ge (by simpa only [rad] using hk n q hq) hn
  have small : Tendsto (fun k => P.real (bad k)) atTop (𝓝 0) := by
    have H := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (As := bad)
      atTop MeasurableSet.empty mBad (by simpa only [not_mem_empty,iff_false] using good)
    simpa [Measure.real] using (ENNReal.continuousAt_toReal (by simp : P (∅ : Set Ω) ≠ ⊤)).tendsto.comp H
  let score n k x := min L (-Real.log (p n k x).toReal)
  have bounds n k x : 0≤score n k x ∧ score n k x≤L := by
    have h : (p n k x).toReal ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one
    exact ⟨le_min hp.le (neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg h)),min_le_left ..⟩
  have line n k :
      (∫ x, projectedInformation l q (pair n k x).1 * L ∂P) ≤ (∫ x, score n k x ∂P)+L*P.real (bad k) := by
    rw [fixed_slope_resampling P (md n k) (mv k) q l]
    have mi := (integrable_const L (μ := P)).indicator (mBad k)
    have si : Integrable (score n k) P := by
      apply (integrable_const L).mono' (measurable_const.min (Real.measurable_log.comp (ma n k).ennreal_toReal).neg).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        change ‖score n k x‖≤L; rw [Real.norm_eq_abs,abs_of_nonneg (bounds n k x).1]; exact (bounds n k x).2
    have bi : Integrable (fun x => clippedBallInfo (projectionKernel (q,(pair n k x).1)) r (scalarProjection q (v k x))) P := by
      apply (integrable_const L).mono' (measurable_const.min (Real.measurable_log.comp (mb n k).ennreal_toReal).neg).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        have h := clippedBallInfo_bounds (projectionKernel (q,(pair n k x).1)) hr sm.le (scalarProjection q (v k x))
        change ‖clippedBallInfo (projectionKernel (q,(pair n k x).1)) r (scalarProjection q (v k x))‖≤L
        rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2
    have calcBound := integral_mono_ae bi (si.add mi) (by
      filter_upwards [conditional_atom_positive P (md n k) (mj k)] with x nz
      change _ ≤ score n k x + (bad k).indicator (fun _ => L) x
      by_cases fail : x ∈ bad k
      · rw [indicator_of_mem fail]
        exact ((clippedBallInfo_bounds _ hr sm.le _).2).trans (le_add_of_nonneg_left (bounds n k x).1)
      · rw [indicator_of_not_mem fail,add_zero]
        have h : p n k x ≤ ballMass n k x := le_of_not_gt (fun e => fail ⟨n,e⟩)
        have hreal := ENNReal.toReal_mono (measure_ne_top _ _) h
        exact min_le_min_left L (neg_le_neg (Real.log_le_log (ENNReal.toReal_pos nz (measure_ne_top _ _)) hreal)))
    simp only [Pi.add_apply] at calcBound
    rw [integral_add si mi,integral_indicator_const L (mBad k),smul_eq_mul,mul_comm (P.real (bad k))] at calcBound
    exact calcBound
  have D : ∀ᵐ x ∂P, ∃ a : ℝ, |a|≤m ∧ HasDerivAt (fun h => F (s x,h)) a (u x 0) := by
    filter_upwards [der,bounded] with x hx hb; exact ⟨_,hb,hx⟩
  have scalar := differentiable_external_window_entropy P ms mu mo w mw mF m D κ hR t1 supp joint rate (l+3) L (ε/2) hp.le (half_pos ep)
  have tiny := ((tendsto_const_nhds (x := L)).mul small)
  rw [mul_zero] at tiny
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tiny.eventually_lt_const (half_pos ep))
  filter_upwards [scalar,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn ge pos
  have np : 0<(n:ℝ)^2 := by positivity
  have each i : (∫ x, projectedInformation l q (pair n (n+i) x).1 * L ∂P) ≤ (∫ x, score n (n+i) x ∂P)+ε/2 :=
    (line n (n+i)).trans (add_le_add_left (hN (n+i) (by omega)).le _)
  have sum := Finset.sum_le_sum (s := Finset.range (n*n)) (fun i _ => each i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul] at sum
  change (∑ i ∈ Finset.range (n*n), ∫ x, score n (n+i) x ∂P)/(n:ℝ)^2 ≤ _ at hn
  apply (div_le_iff₀ np).2
  nlinarith only [sum,(div_le_iff₀ np).1 hn]

end Takagi
