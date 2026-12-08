import Takagi.ScalarGridEntropy
import Takagi.SliceGain
import Mathlib.Probability.Kernel.WithDensity

/-! Lemma D.1 of the preprint, entropy part. Grid entropies on the line are
written as finite sums over the cells meeting a bounded support. Gibbs'
inequality bounds the cross information of a component of a mixture below by
its own information, and Jensen's inequality bounds the entropy below by minus
the logarithm of the collision mass. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Finite sums -/

/-- Gibbs' inequality for finite sums. -/
theorem gibbs_finset {ι : Type*} (S : Finset ι) (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hqs : ∑ i ∈ S, q i ≤ 1) (pos : ∀ i ∈ S, 0 < p i → 0 < q i) :
    ∑ i ∈ S, p i * (-Real.log (p i / ∑ j ∈ S, p j)) ≤ ∑ i ∈ S, p i * (-Real.log (q i)) := by
  set c := ∑ j ∈ S, p j
  have c0 : 0 ≤ c := Finset.sum_nonneg fun j _ => hp j
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have term : ∀ i ∈ S, p i - c * q i ≤ p i * (-Real.log (q i)) - p i * (-Real.log (p i / c)) := by
    intro i hi
    rcases (hp i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [zero_mul, sub_zero, zero_sub, neg_nonpos]
      exact mul_nonneg c0 (hq i)
    have qpos := pos i hi hpos
    have cpos : 0 < c := lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hp j) hi)
    have key : 1 - c * q i / p i ≤ Real.log (p i / (c * q i)) := by
      have := Real.log_le_sub_one_of_pos (show 0 < c * q i / p i by positivity)
      rw [Real.log_div (by positivity) hpos.ne', ← neg_sub, Real.log_div hpos.ne' (by positivity)] at *
      linarith
    rw [Real.log_div hpos.ne' (by positivity), Real.log_mul cpos.ne' qpos.ne'] at key
    rw [Real.log_div hpos.ne' cpos.ne']
    have : p i * (1 - c * q i / p i) = p i - c * q i := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left key hpos.le]
  refine le_trans ?_ (Finset.sum_le_sum term)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  nlinarith

/-- Jensen's inequality: Shannon entropy dominates collision entropy. -/
theorem renyi_finset {ι : Type*} (S : Finset ι) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i ∈ S, q i = 1) :
    -Real.log (∑ i ∈ S, q i ^ 2) ≤ ∑ i ∈ S, q i * (-Real.log (q i)) := by
  set c := ∑ i ∈ S, q i ^ 2
  have cpos : 0 < c := by
    obtain ⟨i, hi, hqi⟩ : ∃ i ∈ S, 0 < q i := by
      by_contra h; push_neg at h
      have : ∑ i ∈ S, q i ≤ 0 := Finset.sum_nonpos fun i hi => h i hi
      linarith
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg (q j)) hi)
  have term : ∀ i ∈ S, q i * (-Real.log c + 1 - q i / c) ≤ q i * (-Real.log (q i)) := by
    intro i _
    rcases (hq i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    apply mul_le_mul_of_nonneg_left _ hpos.le
    have := Real.log_le_sub_one_of_pos (show 0 < q i / c by positivity)
    rw [Real.log_div hpos.ne' cpos.ne'] at this
    linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum term)
  simp only [mul_sub, mul_add, mul_one, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hsum]
  rw [show ∑ i ∈ S, q i * (q i / c) = c / c by
    rw [Finset.sum_div]; congr 1; funext i; rw [sq, mul_div_assoc]]
  rw [div_self cpos.ne']; ring

/-! ### Cells of a translated grid -/

/-- Indices of the cells meeting `[-R,R]`. -/
def gridRange (a r R : ℝ) : Finset ℤ := Finset.Icc ⌊(-R - a) / r⌋ ⌊(R - a) / r⌋

theorem index_mem_gridRange {a r R y : ℝ} (hr : 0 < r) (hy : y ∈ Icc (-R) R) :
    scalarGridIndex a r y ∈ gridRange a r R := by
  simp only [gridRange, Finset.mem_Icc, scalarGridIndex]
  exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hy.1]) hr.le),
    Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hy.2]) hr.le)⟩

theorem measurableSet_gridCell (a r : ℝ) (i : ℤ) : MeasurableSet (scalarGridCell a r i) :=
  (Int.measurable_floor.comp ((measurable_id.sub_const a).div_const r)) (measurableSet_singleton i)

theorem measurable_scalarGridIndex (a r : ℝ) : Measurable (scalarGridIndex a r) :=
  Int.measurable_floor.comp ((measurable_id.sub_const a).div_const r)

theorem cell_bounds {a r : ℝ} (hr : 0 < r) {i : ℤ} {z : ℝ} (hz : z ∈ scalarGridCell a r i) :
    a + r * i ≤ z ∧ z < a + r * (i + 1) := by
  have hz' : ⌊(z - a) / r⌋ = i := hz
  have l := (le_div_iff₀ hr).1 (Int.floor_le ((z - a) / r))
  have u := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one ((z - a) / r))
  rw [hz'] at l u
  constructor <;> linarith

theorem cell_subset_ball {a r : ℝ} (hr : 0 < r) (y : ℝ) :
    scalarGridCell a r (scalarGridIndex a r y) ⊆ ball y r := by
  intro z hz
  have b1 := cell_bounds hr hz
  have b2 := cell_bounds hr (show y ∈ scalarGridCell a r (scalarGridIndex a r y) from rfl)
  rw [mem_ball, Real.dist_eq]
  exact abs_lt.2 ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩

/-- Integrals of functions of the cell are finite sums over the cells. -/
theorem integral_cell_fun (ρ : Measure ℝ) [IsFiniteMeasure ρ] {a r R : ℝ} (hr : 0 < r)
    (supp : ∀ᵐ y ∂ρ, y ∈ Icc (-R) R) (f : ℤ → ℝ) :
    Integrable (fun y => f (scalarGridIndex a r y)) ρ ∧
    ∫ y, f (scalarGridIndex a r y) ∂ρ =
      ∑ i ∈ gridRange a r R, ρ.real (scalarGridCell a r i) * f i := by
  have ae : (fun y => f (scalarGridIndex a r y)) =ᵐ[ρ]
      fun y => ∑ i ∈ gridRange a r R, (scalarGridCell a r i).indicator (fun _ => f i) y := by
    filter_upwards [supp] with y hy
    rw [Finset.sum_eq_single_of_mem (scalarGridIndex a r y) (index_mem_gridRange hr hy)]
    · rw [indicator_of_mem (show y ∈ scalarGridCell a r (scalarGridIndex a r y) from rfl)]
    · intro j _ hj
      rw [indicator_of_not_mem (show y ∉ scalarGridCell a r j from fun h => hj h.symm)]
  have int : ∀ i ∈ gridRange a r R,
      Integrable ((scalarGridCell a r i).indicator (fun _ => f i)) ρ :=
    fun i _ => (integrable_const _).indicator (measurableSet_gridCell a r i)
  refine ⟨(integrable_finset_sum _ int).congr ae.symm, ?_⟩
  rw [integral_congr_ae ae, integral_finset_sum _ int]
  congr 1; funext i
  rw [integral_indicator_const _ (measurableSet_gridCell a r i), smul_eq_mul]

theorem sum_gridRange_mass (ρ : Measure ℝ) [IsFiniteMeasure ρ] {a r R : ℝ} (hr : 0 < r)
    (supp : ∀ᵐ y ∂ρ, y ∈ Icc (-R) R) :
    ∑ i ∈ gridRange a r R, ρ.real (scalarGridCell a r i) = ρ.real univ := by
  have h := (integral_cell_fun ρ (a := a) hr supp (fun _ => 1)).2
  simp only [mul_one, integral_const, smul_eq_mul] at h
  exact h.symm

theorem sum_cells_le_univ (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a r : ℝ) (S : Finset ℤ) :
    ∑ i ∈ S, ρ.real (scalarGridCell a r i) ≤ ρ.real univ := by
  apply sum_measureReal_le_measureReal_univ (fun _ _ => measurableSet_gridCell ..)
  intro x _ y _ hxy
  exact Set.disjoint_left.2 fun z hz₁ hz₂ => hxy ((show scalarGridIndex a r z = x from hz₁).symm.trans hz₂)

/-- Sum of squared cell masses is at most the collision mass at the mesh. -/
theorem sum_sq_cells_le_collision (ν : Measure ℝ) [IsFiniteMeasure ν] {a r : ℝ} (hr : 0 < r)
    (S : Finset ℤ) :
    ∑ i ∈ S, ν.real (scalarGridCell a r i) ^ 2 ≤ collision ν r := by
  unfold collision
  have sq : ∀ i, ν.real (scalarGridCell a r i) ^ 2 =
      (ν.prod ν).real (scalarGridCell a r i ×ˢ scalarGridCell a r i) := fun i => by
    rw [measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, sq]
  simp_rw [sq]
  rw [← measureReal_biUnion_finset (fun x _ y _ hxy => ?_) (fun i _ =>
    (measurableSet_gridCell a r i).prod (measurableSet_gridCell a r i))]
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw
    simp only [mem_iUnion, mem_prod] at hw
    obtain ⟨i, _, h1, h2⟩ := hw
    have b1 := cell_bounds hr h1
    have b2 := cell_bounds hr h2
    show |w.1 - w.2| < r
    exact abs_lt.2 ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
  · exact Set.disjoint_left.2 fun w hw₁ hw₂ => hxy
      ((show scalarGridIndex a r w.1 = x from hw₁.1).symm.trans hw₂.1)


/-! ### Information of components -/

theorem ae_cell_pos (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a r : ℝ) :
    ∀ᵐ y ∂ρ, 0 < ρ.real (scalarGridCell a r (scalarGridIndex a r y)) := by
  have null : ρ (⋃ i ∈ {i : ℤ | ρ (scalarGridCell a r i) = 0}, scalarGridCell a r i) = 0 :=
    (measure_biUnion_null_iff (to_countable _)).2 fun i hi => hi
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) null
  simp only [mem_setOf_eq, not_lt] at hy
  simp only [mem_iUnion, mem_setOf_eq, exists_prop]
  refine ⟨scalarGridIndex a r y, ?_, rfl⟩
  rw [measureReal_def] at hy
  exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hy ENNReal.toReal_nonneg) |>.resolve_right
    (measure_ne_top _ _)

/-- Gibbs and Jensen together: the cross information of a component is at least
its mass times minus the logarithm of its normalized collision mass. -/
theorem component_info_ge_collision (ν ρ : Measure ℝ) [IsProbabilityMeasure ν] [IsFiniteMeasure ρ]
    {a r R : ℝ} (hr : 0 < r) (supp : ∀ᵐ y ∂ρ, y ∈ Icc (-R) R)
    (abs : ∀ i, ν.real (scalarGridCell a r i) = 0 → ρ.real (scalarGridCell a r i) = 0)
    (hm : 0 < ρ.real univ) {C : ℝ} (hC : collision ρ r ≤ C) :
    ρ.real univ * (-Real.log C + 2 * Real.log (ρ.real univ)) ≤
      ∫ y, -Real.log (ν.real (scalarGridCell a r (scalarGridIndex a r y))) ∂ρ := by
  set m := ρ.real univ
  set G := gridRange a r R
  let p (i : ℤ) := ρ.real (scalarGridCell a r i)
  let q (i : ℤ) := ν.real (scalarGridCell a r i)
  rw [(integral_cell_fun ρ hr supp (fun i => -Real.log (q i))).2]
  have psum : ∑ i ∈ G, p i = m := sum_gridRange_mass ρ hr supp
  have gib := gibbs_finset G p q (fun i => measureReal_nonneg) (fun i => measureReal_nonneg)
    ((sum_cells_le_univ ν a r G).trans_eq (by simp)) (fun i _ hp => by
      rcases measureReal_nonneg.eq_or_lt with h | h
      · exact absurd (abs i h.symm) hp.ne'
      · exact h)
  rw [psum] at gib
  refine le_trans ?_ gib
  have ren := renyi_finset G (fun i => p i / m) (fun i => div_nonneg measureReal_nonneg hm.le)
    (by rw [← Finset.sum_div, psum, div_self hm.ne'])
  have eq1 : ∑ i ∈ G, p i * -Real.log (p i / m) = m * ∑ i ∈ G, p i / m * -Real.log (p i / m) := by
    rw [Finset.mul_sum]; congr 1; funext i; field_simp; ring
  have eq2 : ∑ i ∈ G, (p i / m) ^ 2 = (∑ i ∈ G, p i ^ 2) / m ^ 2 := by
    rw [Finset.sum_div]; congr 1; funext i; rw [div_pow]
  rw [eq1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ren hm.le)
  apply mul_le_mul_of_nonneg_left _ hm.le
  have spos : 0 < ∑ i ∈ G, p i ^ 2 := by
    obtain ⟨i, hi, hpi⟩ : ∃ i ∈ G, 0 < p i := by
      by_contra hne; push_neg at hne
      have : ∑ i ∈ G, p i ≤ 0 := Finset.sum_nonpos fun i hi => hne i hi
      linarith
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) hi)
  have col := (sum_sq_cells_le_collision ρ (a := a) hr G).trans hC
  rw [eq2, Real.log_div spos.ne' (by positivity), Real.log_pow]
  have := Real.log_le_log spos col
  push_cast; linarith

/-- The cross information of a shifted fiber is bounded below by its clipped
ball information in a dominating probability, up to the mass term. -/
theorem fiber_info_ge_ball (ν lam γ : Measure ℝ) [IsProbabilityMeasure ν] [IsFiniteMeasure lam]
    [IsProbabilityMeasure γ] (hlg : lam ≤ γ) (c : ℝ) {a r R : ℝ} (hr : 0 < r) (h1 : r ≤ 1)
    (supp : ∀ᵐ z ∂(lam.map (· + c)), z ∈ Icc (-R) R)
    (abs : ∀ i, ν.real (scalarGridCell a r i) = 0 → (lam.map (· + c)).real (scalarGridCell a r i) = 0) :
    (∫ y, clippedBallInfo γ r y ∂lam) + lam.real univ * Real.log (lam.real univ) ≤
      ∫ z, -Real.log (ν.real (scalarGridCell a r (scalarGridIndex a r z))) ∂(lam.map (· + c)) := by
  set lamc := lam.map (· + c)
  have mc : Measurable (· + c : ℝ → ℝ) := measurable_add_const c
  have mass : lamc.real univ = lam.real univ := by
    simp [lamc, measureReal_def, Measure.map_apply mc MeasurableSet.univ]
  set m := lam.real univ
  rcases (measureReal_nonneg : 0 ≤ m).eq_or_lt with h0 | hm
  · have hz : lam = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      rw [measureReal_def] at h0
      exact (ENNReal.toReal_eq_zero_iff _).1 h0.symm |>.resolve_right (measure_ne_top _ _)
    have hzc : lamc = 0 := by simp [lamc, hz]
    have hm0 : m = 0 := h0.symm
    rw [hm0, hz, hzc]; simp
  -- Gibbs against ν, in the form of finite sums
  set G := gridRange a r R
  let p (i : ℤ) := lamc.real (scalarGridCell a r i)
  let q (i : ℤ) := ν.real (scalarGridCell a r i)
  obtain ⟨intc, eqc⟩ := integral_cell_fun lamc (a := a) hr supp (fun i => -Real.log (q i))
  rw [eqc]
  have psum : ∑ i ∈ G, p i = m := (sum_gridRange_mass lamc hr supp).trans mass
  have gib := gibbs_finset G p q (fun i => measureReal_nonneg) (fun i => measureReal_nonneg)
    ((sum_cells_le_univ ν a r G).trans_eq (by simp)) (fun i _ hp => by
      rcases measureReal_nonneg.eq_or_lt with h | h
      · exact absurd (abs i h.symm) hp.ne'
      · exact h)
  rw [psum] at gib
  refine le_trans ?_ gib
  -- back to an integral over the fiber
  obtain ⟨intp, eqp⟩ := integral_cell_fun lamc (a := a) hr supp (fun i => -Real.log (p i / m))
  have mfun : Measurable (fun y => -Real.log (p (scalarGridIndex a r y) / m)) :=
    (Measurable.of_discrete (f := fun i : ℤ => -Real.log (p i / m))).comp
      (measurable_scalarGridIndex a r)
  rw [← eqp, integral_map mc.aemeasurable mfun.aestronglyMeasurable]
  have intp' : Integrable (fun y => -Real.log (p (scalarGridIndex a r (y + c)) / m)) lam := by
    have := intp
    rw [integrable_map_measure mfun.aestronglyMeasurable mc.aemeasurable] at this
    exact this
  have intb : Integrable (fun y => clippedBallInfo γ r y) lam :=
    (clippedBallInfo_integrable γ hr h1).mono_measure hlg
  rw [show m * Real.log m = ∫ _y, Real.log m ∂lam by simp [m]]
  rw [← integral_add intb (integrable_const _)]
  apply integral_mono_ae (intb.add (integrable_const _)) intp'
  have pos : ∀ᵐ y ∂lam, 0 < p (scalarGridIndex a r (y + c)) := by
    have := ae_cell_pos lamc a r
    rw [ae_map_iff mc.aemeasurable] at this
    · exact this
    · exact measurableSet_lt measurable_const
        (((Measurable.of_discrete (f := fun i : ℤ => lamc.real (scalarGridCell a r i))).comp
          (measurable_scalarGridIndex a r)))
  filter_upwards [pos] with y hy
  have sub : (· + c) ⁻¹' scalarGridCell a r (scalarGridIndex a r (y + c)) ⊆ ball y r := by
    intro z hz
    have := cell_subset_ball hr (y + c) hz
    simp only [mem_ball, Real.dist_eq] at this ⊢
    rwa [show z + c - (y + c) = z - y by ring] at this
  have le1 : p (scalarGridIndex a r (y + c)) ≤ γ.real (ball y r) := by
    calc p (scalarGridIndex a r (y + c))
        = lam.real ((· + c) ⁻¹' scalarGridCell a r (scalarGridIndex a r (y + c))) := by
          simp only [p, lamc, measureReal_def]
          rw [Measure.map_apply mc (measurableSet_gridCell a r _)]
      _ ≤ lam.real (ball y r) := measureReal_mono sub (measure_ne_top _ _)
      _ ≤ γ.real (ball y r) := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (hlg _)
  have : clippedBallInfo γ r y ≤ -Real.log (p (scalarGridIndex a r (y + c))) :=
    (min_le_right _ _).trans (neg_le_neg (Real.log_le_log hy le1))
  rw [Real.log_div hy.ne' hm.ne', Pi.add_apply]
  change clippedBallInfo γ r y + Real.log m ≤ -(Real.log (p (scalarGridIndex a r (y + c))) - Real.log m)
  linarith


/-! ### Power bounds on balls from lower local dimension -/

/-- Countably many sets with power bounds on balls exhaust the points of lower
local dimension above the exponent. -/
theorem rational_frostman {Y : Type*} [MeasurableSpace Y] (F : Y → ℝ → ℝ≥0∞)
    (mono : ∀ y, Monotone (F y)) (meas : ∀ r, Measurable (fun y => F y r))
    (bdd : ∀ y r, F y r ≤ 1) {t' : ℝ} (ht' : 0 ≤ t') :
    let T := fun n : ℕ => {y | ∀ r : ℚ, 0 < (r:ℝ) → F y r ≤ ENNReal.ofReal (n * (r:ℝ) ^ t')}
    (∀ n, MeasurableSet (T n)) ∧ Monotone T ∧
    (∀ n y, y ∈ T n → ∀ r : ℝ, 0 < r → F y r ≤ ENNReal.ofReal ((2:ℝ) ^ t' * n * r ^ t')) ∧
    (∀ y, (∀ᶠ r in 𝓝[>] (0:ℝ), F y r ≤ ENNReal.ofReal (r ^ t')) → ∃ n, y ∈ T n) := by
  intro T
  refine ⟨fun n => ?_, fun n m hnm y hy r hr => ?_, fun n y hy r hr => ?_, fun y hy => ?_⟩
  · simp only [T, setOf_forall]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      measurableSet_le (meas r) measurable_const
  · exact (hy r hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hnm) (by positivity)))
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < 2 * r by linarith)
    have qp : (0:ℝ) < q := hr.trans hq1
    refine (mono y hq1.le).trans ((hy q qp).trans (ENNReal.ofReal_le_ofReal ?_))
    have : (q:ℝ) ^ t' ≤ (2 * r) ^ t' := Real.rpow_le_rpow qp.le hq2.le ht'
    rw [Real.mul_rpow (by norm_num) hr.le] at this
    nlinarith [show (0:ℝ) ≤ n by positivity]
  · obtain ⟨r0, hr0, hb⟩ : ∃ r0 > (0:ℝ), ∀ r, 0 < r → r < r0 → F y r ≤ ENNReal.ofReal (r ^ t') := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hy
      obtain ⟨ε, εp, h⟩ := hy
      exact ⟨ε, εp, fun r rp rε => h (by rw [Real.dist_eq, sub_zero, abs_of_pos rp]; exact rε) rp⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (r0 ^ (-t')))
    refine ⟨n, fun r hr => ?_⟩
    have n1 : (1:ℝ) ≤ n := (le_max_left _ _).trans hn
    by_cases small : (r:ℝ) < r0
    · exact (hb r hr small).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) n1))
    · push_neg at small
      refine (bdd y r).trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have h1 : r0 ^ t' ≤ (r:ℝ) ^ t' := Real.rpow_le_rpow hr0.le small ht'
      have h2 : r0 ^ (-t') * r0 ^ t' = 1 := by
        rw [← Real.rpow_add hr0]; simp
      have h3 : r0 ^ (-t') ≤ n := (le_max_right _ _).trans hn
      calc (1:ℝ) = r0 ^ (-t') * r0 ^ t' := h2.symm
        _ ≤ n * (r:ℝ) ^ t' := mul_le_mul h3 h1 (by positivity) (by positivity)


/-! ### Restrictions of a disintegrated measure -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- Slice laws restricted to the sections of a set. -/
def restrictKernel (γ : Kernel E ℝ) [IsSFiniteKernel γ] (T : Set (E × ℝ)) : Kernel E ℝ :=
  γ.withDensity (fun u y => T.indicator 1 (u, y))

instance (γ : Kernel E ℝ) [IsFiniteKernel γ] (T : Set (E × ℝ)) : IsFiniteKernel (restrictKernel γ T) := by
  unfold restrictKernel
  exact Kernel.isFiniteKernel_withDensity_of_bounded γ (B := 1) ENNReal.one_ne_top fun u y => by
    simp only [indicator]; split_ifs <;> simp

theorem restrictKernel_apply (γ : Kernel E ℝ) [IsFiniteKernel γ] {T : Set (E × ℝ)}
    (hT : MeasurableSet T) (u : E) {A : Set ℝ} (hA : MeasurableSet A) :
    restrictKernel γ T u A = γ u (A ∩ Prod.mk u ⁻¹' T) := by
  have mf : Measurable (Function.uncurry fun u y => T.indicator (1 : E × ℝ → ℝ≥0∞) (u, y)) :=
    measurable_one.indicator hT
  unfold restrictKernel
  rw [Kernel.withDensity_apply' _ mf]
  have e : (fun y => T.indicator (1 : E × ℝ → ℝ≥0∞) (u, y)) = (Prod.mk u ⁻¹' T).indicator 1 := by
    funext y; simp only [indicator, mem_preimage, Pi.one_apply]; rfl
  rw [e, lintegral_indicator_one (measurable_prodMk_left hT), Measure.restrict_apply (measurable_prodMk_left hT),
    inter_comm]

theorem restrictKernel_eq (γ : Kernel E ℝ) [IsFiniteKernel γ] {T : Set (E × ℝ)}
    (hT : MeasurableSet T) (u : E) : restrictKernel γ T u = (γ u).restrict (Prod.mk u ⁻¹' T) := by
  ext A hA
  rw [restrictKernel_apply γ hT u hA, Measure.restrict_apply hA]

theorem restrictKernel_le (γ : Kernel E ℝ) [IsFiniteKernel γ] {T : Set (E × ℝ)}
    (hT : MeasurableSet T) (u : E) : restrictKernel γ T u ≤ γ u := by
  rw [restrictKernel_eq γ hT u]; exact Measure.restrict_le_self

theorem restrict_compProd_eq (μ : Measure E) [SFinite μ] (γ : Kernel E ℝ) [IsFiniteKernel γ]
    {S : Set E} (hS : MeasurableSet S) {T : Set (E × ℝ)} (hT : MeasurableSet T) :
    (μ ⊗ₘ γ).restrict (S ×ˢ univ ∩ T) = (μ.restrict S) ⊗ₘ restrictKernel γ T := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.compProd_apply (hA.inter ((hS.prod MeasurableSet.univ).inter hT)),
    Measure.compProd_apply hA, ← lintegral_indicator hS]
  congr 1; funext u
  by_cases hu : u ∈ S
  · rw [indicator_of_mem hu, restrictKernel_apply γ hT u (measurable_prodMk_left hA)]
    congr 1
    ext y; simp [hu]
  · rw [indicator_of_not_mem hu]
    convert measure_empty (μ := γ u)
    ext y; simp [hu]


theorem measurable_kernel_ball (γ : Kernel E ℝ) [IsSFiniteKernel γ] (r : ℝ) :
    Measurable (fun z : E × ℝ => γ z.1 (ball z.2 r)) := by
  let K : Kernel (E × ℝ) ℝ := γ.comap Prod.fst measurable_fst
  have ht : MeasurableSet {x : (E × ℝ) × ℝ | dist x.2 x.1.2 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
  exact Kernel.measurable_kernel_prodMk_left (κ := K) ht

theorem measurable_clippedBallInfo_kernel (γ : Kernel E ℝ) [IsSFiniteKernel γ] (r : ℝ) :
    Measurable (fun z : E × ℝ => clippedBallInfo (γ z.1) r z.2) :=
  measurable_const.min (Real.measurable_log.comp (measurable_kernel_ball γ r).ennreal_toReal).neg

theorem integrable_integral_compProd' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {κ : Kernel X Y} [IsSFiniteKernel κ] {f : X × Y → ℝ}
    (hf : Integrable f (μ ⊗ₘ κ)) : Integrable (fun u => ∫ y, f (u, y) ∂κ u) μ := by
  have := Integrable.integral_compProd (κ := Kernel.const Unit μ) (η := Kernel.prodMkLeft Unit κ)
    (a := ()) hf
  simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using this

/-- Lower bound for the cross information of the remainder: the slices of the
remainder, translated by the projection, contribute their clipped ball information
in the full slice laws, up to one nat. -/
theorem remainder_info_lower (μ : Measure E) [IsProbabilityMeasure μ] (γ : Kernel E ℝ)
    [IsMarkovKernel γ] (ρ' : Kernel E ℝ) [IsFiniteKernel ρ'] (hle : ∀ u, ρ' u ≤ γ u) (θ : E)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : (μ ⊗ₘ ρ').map (slopeProj θ) ≤ ν)
    {a r R : ℝ} (hr : 0 < r) (h1 : r ≤ 1)
    (supp : ∀ᵐ z ∂(μ ⊗ₘ ρ'), slopeProj θ z ∈ Icc (-R) R) :
    (∫ z, clippedBallInfo (γ z.1) r z.2 ∂(μ ⊗ₘ ρ')) - 1 ≤
      ∫ w, -Real.log (ν.real (scalarGridCell a r (scalarGridIndex a r w))) ∂((μ ⊗ₘ ρ').map (slopeProj θ)) := by
  set g : ℝ → ℝ := fun w => -Real.log (ν.real (scalarGridCell a r (scalarGridIndex a r w)))
  have mg : Measurable g := (Measurable.of_discrete (f := fun i : ℤ =>
    -Real.log (ν.real (scalarGridCell a r i)))).comp (measurable_scalarGridIndex a r)
  have mp := measurable_slopeProj' θ
  have suppm : ∀ᵐ w ∂((μ ⊗ₘ ρ').map (slopeProj θ)), w ∈ Icc (-R) R :=
    (ae_map_iff mp.aemeasurable measurableSet_Icc).2 supp
  have ig : Integrable g ((μ ⊗ₘ ρ').map (slopeProj θ)) :=
    (integral_cell_fun _ (a := a) hr suppm (fun i => -Real.log (ν.real (scalarGridCell a r i)))).1
  have ig' : Integrable (fun z => g (slopeProj θ z)) (μ ⊗ₘ ρ') :=
    (integrable_map_measure mg.aestronglyMeasurable mp.aemeasurable).1 ig
  rw [integral_map mp.aemeasurable mg.aestronglyMeasurable, Measure.integral_compProd ig']
  -- the clipped side
  have mc := measurable_clippedBallInfo_kernel γ r
  have bc : ∀ z : E × ℝ, 0 ≤ clippedBallInfo (γ z.1) r z.2 ∧ clippedBallInfo (γ z.1) r z.2 ≤ -Real.log r :=
    fun z => clippedBallInfo_bounds (γ z.1) hr h1 z.2
  have ic : Integrable (fun z : E × ℝ => clippedBallInfo (γ z.1) r z.2) (μ ⊗ₘ ρ') :=
    integrable_of_norm_le mc.aestronglyMeasurable (-Real.log r) fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bc z).1]; exact (bc z).2
  rw [Measure.integral_compProd ic]
  -- fiber masses
  let cm (u : E) := (ρ' u).real univ
  have mcm : Measurable cm := (ρ'.measurable_coe MeasurableSet.univ).ennreal_toReal
  have cm01 : ∀ u, 0 ≤ cm u ∧ cm u ≤ 1 := fun u => ⟨measureReal_nonneg, by
    have := hle u univ
    simp only [cm, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩
  have mlog : ∀ u, -1 ≤ cm u * Real.log (cm u) := fun u => by
    rcases (cm01 u).1.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    have := Real.add_one_le_exp (Real.log (cm u))
    have l1 : Real.log (cm u) ≤ 0 := Real.log_nonpos hpos.le (cm01 u).2
    nlinarith [Real.one_sub_inv_le_log_of_pos hpos, (cm01 u).2, mul_inv_cancel₀ hpos.ne']
  -- per-fiber estimate for almost every horizontal point
  have fiber : ∀ᵐ u ∂μ, (∫ y, clippedBallInfo (γ u) r y ∂ρ' u) + cm u * Real.log (cm u) ≤
      ∫ y, g (slopeProj θ (u, y)) ∂ρ' u := by
    have abs : ∀ᵐ u ∂μ, ∀ i : ℤ, ν.real (scalarGridCell a r i) = 0 →
        ((ρ' u).map (· + ⟪θ, u⟫_ℝ)).real (scalarGridCell a r i) = 0 := by
      rw [ae_all_iff]; intro i
      by_cases hi : ν.real (scalarGridCell a r i) = 0
      · have hz : ((μ ⊗ₘ ρ').map (slopeProj θ)) (scalarGridCell a r i) = 0 := by
          apply le_antisymm _ (zero_le _)
          refine (hν _).trans (le_of_eq ?_)
          rw [measureReal_def] at hi
          exact (ENNReal.toReal_eq_zero_iff _).1 hi |>.resolve_right (measure_ne_top _ _)
        rw [Measure.map_apply mp (measurableSet_gridCell a r i),
          Measure.compProd_apply (mp (measurableSet_gridCell a r i))] at hz
        have := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left
          (mp (measurableSet_gridCell a r i)))).1 hz
        filter_upwards [this] with u hu _
        rw [measureReal_def, Measure.map_apply (measurable_add_const _) (measurableSet_gridCell a r i)]
        have e : (· + ⟪θ, u⟫_ℝ) ⁻¹' scalarGridCell a r i = Prod.mk u ⁻¹' (slopeProj θ ⁻¹' scalarGridCell a r i) := by
          ext y; simp [slopeProj]
        rw [e]; simp [hu]
      · exact ae_of_all _ fun u h => absurd h hi
    have sup : ∀ᵐ u ∂μ, ∀ᵐ y ∂(ρ' u), slopeProj θ (u, y) ∈ Icc (-R) R := Measure.ae_ae_of_ae_compProd supp
    filter_upwards [abs, sup] with u hu hs
    have suppu : ∀ᵐ w ∂((ρ' u).map (· + ⟪θ, u⟫_ℝ)), w ∈ Icc (-R) R := by
      refine (ae_map_iff (measurable_add_const _).aemeasurable measurableSet_Icc).2 ?_
      filter_upwards [hs] with y hy; simpa [slopeProj] using hy
    have F := fiber_info_ge_ball ν (ρ' u) (γ u) (hle u) ⟪θ, u⟫_ℝ hr h1 suppu hu
    refine F.trans (le_of_eq ?_)
    rw [integral_map (measurable_add_const _).aemeasurable mg.aestronglyMeasurable]
    rfl
  have iL : Integrable (fun u => (∫ y, clippedBallInfo (γ u) r y ∂ρ' u) + cm u * Real.log (cm u)) μ := by
    refine Integrable.add ?_ ?_
    · exact integrable_integral_compProd' ic
    · exact integrable_of_norm_le (mcm.mul (Real.measurable_log.comp mcm)).aestronglyMeasurable 1
        fun u => by
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · exact mlog u
          · exact mul_nonpos_of_nonneg_of_nonpos (cm01 u).1 (Real.log_nonpos (cm01 u).1 (cm01 u).2) |>.trans
              zero_le_one
  have iC := integrable_integral_compProd' ic
  have iM : Integrable (fun u => cm u * Real.log (cm u)) μ :=
    (iL.sub iC).congr (ae_of_all _ fun u => by simp)
  have := integral_mono_ae iL (integrable_integral_compProd' ig') fiber
  rw [integral_add iC iM] at this
  have low : -1 ≤ ∫ u, cm u * Real.log (cm u) ∂μ := by
    have := integral_mono (integrable_const (-1 : ℝ)) iM mlog
    simpa using this
  linarith


theorem collision_mono (ν : Measure ℝ) [IsFiniteMeasure ν] {δ δ' : ℝ} (h : δ ≤ δ') :
    collision ν δ ≤ collision ν δ' :=
  measureReal_mono (fun w hw => lt_of_lt_of_le hw h) (measure_ne_top _ _)

/-- The eventual entropy bound for one direction, given the decomposition into
the Frostman piece and the remainder. -/
theorem entropy_eventually_of_decomposition (μ : Measure E) [IsProbabilityMeasure μ]
    (γ : Kernel E ℝ) [IsMarkovKernel γ] (ρ' : Kernel E ℝ) [IsFiniteKernel ρ'] (hle : ∀ u, ρ' u ≤ γ u)
    (β : Measure (E × ℝ)) [IsFiniteMeasure β] (hsum : μ ⊗ₘ γ = β + μ ⊗ₘ ρ') (θ : E)
    {R t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hts : t < s) (hm : 0 < β.real univ)
    (bounded : ∀ᵐ z ∂(μ ⊗ₘ γ), slopeProj θ z ∈ Icc (-R) R)
    (coll : ∀ᶠ l : ℕ in atTop, collision (β.map (slopeProj θ)) ((1/2 : ℝ) ^ l) ≤ ((1/2 : ℝ) ^ l) ^ s)
    (slices : ∀ᵐ z ∂(μ ⊗ₘ ρ'), ∀ t'' < t, ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < γ z.1 (ball z.2 r) ∧ γ z.1 (ball z.2 r) ≤ ENNReal.ofReal (r ^ t''))
    {c : ℝ} (hc : 1 ≤ c) (a : ℕ → ℝ) :
    ∀ᶠ l : ℕ in atTop, (t + β.real univ * (s - t) / 2) * (l * Real.log 2) ≤
      scalarGridEntropy ((μ ⊗ₘ γ).map (slopeProj θ)) (a l) (c * (1/2 : ℝ) ^ l) := by
  set η := μ ⊗ₘ γ
  set ρr := μ ⊗ₘ ρ'
  set m := β.real univ
  have mp := measurable_slopeProj' θ
  set ν := η.map (slopeProj θ)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map mp.aemeasurable
  set βθ := β.map (slopeProj θ)
  set ρθ := ρr.map (slopeProj θ)
  have hν : ν = βθ + ρθ := by simp only [ν, βθ, ρθ]; rw [hsum, Measure.map_add _ _ mp]
  have βη : β ≤ η := by rw [hsum]; exact Measure.le_add_right le_rfl
  have ρη : ρr ≤ η := by rw [hsum]; exact Measure.le_add_left le_rfl
  have βν : βθ ≤ ν := by rw [hν]; exact Measure.le_add_right le_rfl
  have ρν : ρθ ≤ ν := by rw [hν]; exact Measure.le_add_left le_rfl
  have massρ : ρr.real univ = 1 - m := by
    have : η.real univ = m + ρr.real univ := by
      rw [hsum, measureReal_def, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
        (measure_ne_top _ _)]; rfl
    rw [measureReal_univ_eq_one] at this; linarith
  have massβθ : βθ.real univ = m := by
    simp only [βθ, measureReal_def, Measure.map_apply mp MeasurableSet.univ, preimage_univ]; rfl
  have suppβ : ∀ᵐ w ∂βθ, w ∈ Icc (-R) R :=
    (ae_map_iff mp.aemeasurable measurableSet_Icc).2 (ae_mono βη bounded)
  have suppρ : ∀ᵐ z ∂ρr, slopeProj θ z ∈ Icc (-R) R := ae_mono ρη bounded
  have suppρθ : ∀ᵐ w ∂ρθ, w ∈ Icc (-R) R := (ae_map_iff mp.aemeasurable measurableSet_Icc).2 suppρ
  -- scales
  let r (l : ℕ) := c * (1/2 : ℝ) ^ l
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ) < 2)
  have rpos : ∀ l, 0 < r l := fun l => by positivity
  have r0 : Tendsto r atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul c
    rwa [mul_zero] at this
  have r0' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨r0, Eventually.of_forall rpos⟩
  have rk : ∀ l, k ≤ l → r l ≤ (1/2 : ℝ) ^ (l - k) := fun l hl => by
    simp only [r]
    have e : (1/2 : ℝ) ^ l = (1/2 : ℝ) ^ (l - k) * (1/2) ^ k := by rw [← pow_add, Nat.sub_add_cancel hl]
    calc c * (1/2 : ℝ) ^ l ≤ 2 ^ k * (1/2 : ℝ) ^ l := mul_le_mul_of_nonneg_right hk.le (by positivity)
      _ = (1/2 : ℝ) ^ (l - k) := by
          rw [e, mul_comm ((1/2 : ℝ) ^ (l - k)), ← mul_assoc, ← mul_pow]; norm_num
  -- the clipped remainder functions
  let f (l : ℕ) (z : E × ℝ) : ℝ := max 0 (min t (clippedBallInfo (γ z.1) (r l) z.2 / (-Real.log (r l))))
  have mf : ∀ l, Measurable (f l) := fun l =>
    measurable_const.max (measurable_const.min ((measurable_clippedBallInfo_kernel γ (r l)).div_const _))
  have bf : ∀ l z, 0 ≤ f l z ∧ f l z ≤ t := fun l z => ⟨le_max_left _ _, max_le ht0 (min_le_left _ _)⟩
  have fconv : ∀ᵐ z ∂ρr, Tendsto (fun l => f l z) atTop (𝓝 t) := by
    filter_upwards [slices] with z hz
    rw [Metric.tendsto_atTop]
    intro ε εp
    obtain ⟨t'', ht''1, ht''2⟩ : ∃ t'', t - ε < t'' ∧ t'' < t := ⟨t - ε / 2, by linarith, by linarith⟩
    have ev := r0'.eventually (hz t'' ht''2)
    have ev1 := r0.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ev.and ev1)
    refine ⟨N, fun l hl => ?_⟩
    obtain ⟨⟨hp0, hb⟩, hr1⟩ := hN l hl
    have lr : 0 < -Real.log (r l) := neg_pos.2 (Real.log_neg (rpos l) hr1)
    have hball : (γ z.1).real (ball z.2 (r l)) ≤ (r l) ^ t'' := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb
    have hpos : 0 < (γ z.1).real (ball z.2 (r l)) := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hp0.ne' (measure_ne_top _ _)
    have lower : t'' ≤ clippedBallInfo (γ z.1) (r l) z.2 / (-Real.log (r l)) := by
      rw [le_div_iff₀ lr]
      apply le_min
      · nlinarith [lr]
      · have := Real.log_le_log hpos hball
        rw [Real.log_rpow (rpos l)] at this; linarith
    have : t'' ≤ f l z := le_max_of_le_right (le_min ht''2.le lower)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [bf l z]
  have Xconv : Tendsto (fun l => ∫ z, f l z ∂ρr) atTop (𝓝 (t * (1 - m))) := by
    have := tendsto_integral_of_dominated_convergence (fun _ => t) (fun l => (mf l).aestronglyMeasurable)
      (integrable_const t) (fun l => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bf l z).1]; exact (bf l z).2) fconv
    rwa [integral_const, smul_eq_mul, massρ, mul_comm] at this
  -- the lower bound sequence
  let L (l : ℕ) : ℝ := m * s * (1 - k / l) + (2 * m * Real.log m - 1) / (l * Real.log 2) +
    (1 - Real.log c / (l * Real.log 2)) * ∫ z, f l z ∂ρr
  have ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Lconv : Tendsto L atTop (𝓝 (m * s + t * (1 - m))) := by
    have inv : Tendsto (fun l : ℕ => (1 : ℝ) / l) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h1 : Tendsto (fun l : ℕ => (k : ℝ) / l) atTop (𝓝 0) := by
      simpa [mul_one_div] using inv.const_mul (k : ℝ)
    have h2 : Tendsto (fun l : ℕ => (2 * m * Real.log m - 1) / (l * Real.log 2)) atTop (𝓝 0) := by
      have := inv.const_mul ((2 * m * Real.log m - 1) / Real.log 2)
      simp only [mul_zero] at this
      refine this.congr fun l => ?_
      field_simp; ring
    have h3 : Tendsto (fun l : ℕ => Real.log c / (l * Real.log 2)) atTop (𝓝 0) := by
      have := inv.const_mul (Real.log c / Real.log 2)
      simp only [mul_zero] at this
      refine this.congr fun l => ?_
      field_simp; ring
    have c1 : Tendsto (fun l : ℕ => (1 : ℝ) - k / l) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h1
    have c3 : Tendsto (fun l : ℕ => (1 : ℝ) - Real.log c / (l * Real.log 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h3
    have := ((c1.const_mul (m * s)).add h2).add (c3.mul Xconv)
    simp only [sub_zero, mul_one, add_zero, one_mul] at this
    exact this
  have δpos : 0 < m * (s - t) / 2 := by have := sub_pos.2 hts; positivity
  have target : m * s + t * (1 - m) = t + 2 * (m * (s - t) / 2) := by ring
  have evL := Lconv.eventually (lt_mem_nhds (show t + m * (s - t) / 2 < m * s + t * (1 - m) by
    rw [target]; linarith))
  -- collision bound at the shifted scales
  have collk : ∀ᶠ l : ℕ in atTop, collision βθ (r l) ≤ ((1/2 : ℝ) ^ (l - k)) ^ s := by
    filter_upwards [(tendsto_sub_atTop_nat k).eventually coll, eventually_ge_atTop k] with l hl hkl
    exact (collision_mono _ (rk l hkl)).trans hl
  filter_upwards [evL, collk, r0.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop (max k 1)] with l hL hcol hr1 hl
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast (le_max_right _ _).trans hl
  have lk : (k : ℝ) ≤ l := by exact_mod_cast (le_max_left _ _).trans hl
  have lpos : 0 < (l : ℝ) * Real.log 2 := by positivity
  have hr : 0 < r l := rpos l
  -- split the entropy over the two parts
  set g : ℝ → ℝ := fun w => -Real.log (ν.real (scalarGridCell (a l) (r l) (scalarGridIndex (a l) (r l) w)))
  have suppν : ∀ᵐ w ∂ν, w ∈ Icc (-R) R := (ae_map_iff mp.aemeasurable measurableSet_Icc).2 bounded
  have ig1 : Integrable g βθ := (integral_cell_fun βθ (a := a l) hr suppβ
    (fun i => -Real.log (ν.real (scalarGridCell (a l) (r l) i)))).1
  have ig2 : Integrable g ρθ := (integral_cell_fun ρθ (a := a l) hr suppρθ
    (fun i => -Real.log (ν.real (scalarGridCell (a l) (r l) i)))).1
  have split : scalarGridEntropy ν (a l) (r l) = ∫ w, g w ∂βθ + ∫ w, g w ∂ρθ := by
    unfold scalarGridEntropy
    rw [show (∫ y, -Real.log (ν.real (scalarGridCell (a l) (r l) (scalarGridIndex (a l) (r l) y))) ∂ν) =
      ∫ w, g w ∂ν from rfl]
    conv_lhs => rw [hν]
    exact integral_add_measure ig1 ig2
  -- the Frostman piece
  have absβ : ∀ i, ν.real (scalarGridCell (a l) (r l) i) = 0 → βθ.real (scalarGridCell (a l) (r l) i) = 0 :=
    fun i h => le_antisymm (by
      rw [← h, measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (βν _)) measureReal_nonneg
  have A := component_info_ge_collision ν βθ hr suppβ absβ (massβθ ▸ hm) hcol
  rw [massβθ] at A
  have colpow : -Real.log (((1/2 : ℝ) ^ (l - k)) ^ s) = (l - k) * s * Real.log 2 := by
    have hkl : k ≤ l := (le_max_left _ _).trans hl
    rw [Real.log_rpow (by positivity), Real.log_pow, one_div, Real.log_inv, Nat.cast_sub hkl]
    ring
  -- the remainder
  have B := remainder_info_lower μ γ ρ' hle θ ν ρν (a := a l) hr hr1.le suppρ
  have clip : (-Real.log (r l)) * ∫ z, f l z ∂ρr ≤ ∫ z, clippedBallInfo (γ z.1) (r l) z.2 ∂ρr := by
    rw [← integral_const_mul]
    have hL0 : 0 < -Real.log (r l) := neg_pos.2 (Real.log_neg hr hr1)
    apply integral_mono ((integrable_const _).mono' ((mf l).const_mul _).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL0.le (bf l z).1)]
          exact mul_le_mul_of_nonneg_left (bf l z).2 hL0.le))
      (integrable_of_norm_le (measurable_clippedBallInfo_kernel γ (r l)).aestronglyMeasurable
        (-Real.log (r l)) fun z => by
          have := clippedBallInfo_bounds (γ z.1) hr hr1.le z.2
          rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
    intro z
    have cb := (clippedBallInfo_bounds (γ z.1) hr hr1.le z.2).1
    calc -Real.log (r l) * f l z
        ≤ -Real.log (r l) * max 0 (clippedBallInfo (γ z.1) (r l) z.2 / (-Real.log (r l))) :=
          mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_right _ _)) hL0.le
      _ = clippedBallInfo (γ z.1) (r l) z.2 := by
          rw [max_eq_right (div_nonneg cb hL0.le)]; exact mul_div_cancel₀ _ hL0.ne'
  have logr : -Real.log (r l) = l * Real.log 2 - Real.log c := by
    simp only [r]; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv]; ring
  have Lmul : L l * (l * Real.log 2) = m * ((l - k) * s * Real.log 2 + 2 * Real.log m) +
      (l * Real.log 2 - Real.log c) * (∫ z, f l z ∂ρr) - 1 := by
    simp only [L]; field_simp; ring
  have ent : scalarGridEntropy ((μ ⊗ₘ γ).map (slopeProj θ)) (a l) (c * (1/2 : ℝ) ^ l) =
      ∫ w, g w ∂βθ + ∫ w, g w ∂ρθ := split
  rw [ent]
  calc (t + m * (s - t) / 2) * (l * Real.log 2) ≤ L l * (l * Real.log 2) :=
        mul_le_mul_of_nonneg_right hL.le lpos.le
    _ = _ := Lmul
    _ ≤ _ := by rw [colpow] at A; rw [logr] at clip; linarith


/-- Higher Fourier moments follow from lower ones, since characteristic
functions of probabilities have modulus at most one. -/
theorem moment_mono (ω : Measure E) [IsProbabilityMeasure ω] {p p' ρ Cω : ℝ} (hp : 0 ≤ p)
    (hpp : p ≤ p')
    (hω : ∀ e : E, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
      ∫ ξ, ‖charFun ω (ξ • e)‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2)) :
    ∀ e : E, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
      ∫ ξ, ‖charFun ω (ξ • e)‖ ^ p' ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2) := by
  intro e he w hw
  have m : Measurable (fun ξ : ℝ => ‖charFun ω (ξ • e)‖) :=
    ((measurable_charFun (μ := ω)).comp (measurable_id.smul_const e)).norm
  refine le_trans (integral_mono (integrable_of_norm_le (m.pow_const p').aestronglyMeasurable 1
      fun ξ => ?_) (integrable_of_norm_le (m.pow_const p).aestronglyMeasurable 1 fun ξ => ?_)
      fun ξ => ?_) (hω e he w hw)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one (norm_nonneg _) (norm_charFun_le_one _) (hp.trans hpp)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one (norm_nonneg _) (norm_charFun_le_one _) hp
  · exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (norm_charFun_le_one _) hp hpp

/-- **Lemma D.1 (gain over the vertical slices).** Let `μ ⊗ γ` be a compactly
supported probability on `E × ℝ` whose horizontal law has lower local dimension at
least `h > 0` on a set of positive measure and whose slices have lower local
dimension at least `t`. For a direction law with the Fourier moment bound of
exponent `ρ < 1 - t`, almost every projection `(u,y) ↦ y + ⟪θ,u⟫` has lower
entropy dimension strictly above `t`, uniformly over grid translations. -/
theorem slice_gain_entropy (μ : Measure E) [IsProbabilityMeasure μ] (γ : Kernel E ℝ)
    [IsMarkovKernel γ] (ω : Measure E) [IsProbabilityMeasure ω]
    {M0 t ρ p Cω h : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hρt : ρ < 1 - t) (hp : 1 < p) (hC : 1 ≤ Cω)
    (hh : 0 < h)
    (hω : ∀ e : E, ‖e‖ = 1 → ∀ w : ℝ≥0, 1 ≤ (w:ℝ) →
      ∫ ξ, ‖charFun ω (ξ • e)‖ ^ p ∂gaussianReal 0 w ≤ Cω * (w:ℝ) ^ (-(1 - ρ) / 2))
    (bounded : ∀ᵐ z ∂(μ ⊗ₘ γ), ‖z.1‖ ≤ M0 ∧ |z.2| ≤ M0)
    {A : Set E} (hA : MeasurableSet A) (hμA : 0 < μ A)
    (horiz : ∀ᵐ u ∂(μ.restrict A), ∀ᶠ r in 𝓝[>] (0:ℝ), μ (ball u r) ≤ ENNReal.ofReal (r ^ h))
    (slices : ∀ᵐ z ∂(μ ⊗ₘ γ), ∀ t' < t, ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < γ z.1 (ball z.2 r) ∧ γ z.1 (ball z.2 r) ≤ ENNReal.ofReal (r ^ t')) :
    ∃ δ > 0, ∀ᵐ θ ∂ω, ∀ c : ℝ, 1 ≤ c → ∀ a : ℕ → ℝ, ∀ᶠ l : ℕ in atTop,
      (t + δ) * (l * Real.log 2) ≤
        scalarGridEntropy ((μ ⊗ₘ γ).map (slopeProj θ)) (a l) (c * (1/2 : ℝ) ^ l) := by
  set η := μ ⊗ₘ γ
  -- exponents
  set p' := p + (1 - ρ) / h + 1
  have hp' : 1 < p' := by have : 0 < (1 - ρ) / h := div_pos (by linarith) hh; simp only [p']; linarith
  set q' := Real.conjExponent p'
  have hpq : p'.HolderConjugate q' := Real.HolderConjugate.conjExponent hp'
  have hω' := moment_mono ω (by linarith) (show p ≤ p' by simp only [p']; have := div_pos (show (0:ℝ) < 1 - ρ by linarith) hh; linarith) hω
  have ha : 0 < (1 - ρ) / p' := div_pos (by linarith) (by linarith)
  have hah : (1 - ρ) / p' < h := by
    rw [div_lt_iff₀ (by linarith)]
    have : (1 - ρ) / h * h = 1 - ρ := div_mul_cancel₀ _ hh.ne'
    simp only [p']; nlinarith
  set ε := min (t / 2) ((1 - ρ - t) / (2 * p'))
  have εp : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  set t' := t - ε
  have ht'0 : 0 < t' := by have := min_le_left (t / 2) ((1 - ρ - t) / (2 * p')); simp only [t']; linarith
  have ht't : t' < t := by simp only [t']; linarith
  have ht'1 : t' ≤ 1 := by linarith
  set s0 := t' / q' + (1 - ρ) / p'
  have hq' : 1 / q' = 1 - 1 / p' := by
    have := hpq.inv_add_inv_eq_one; rw [one_div, one_div]; linarith
  have hs0 : t < s0 := by
    have e1 : s0 = t' - t' / p' + (1 - ρ) / p' := by
      simp only [s0]; rw [div_eq_mul_one_div t' q', hq']; ring
    have e2 : ε ≤ (1 - ρ - t) / (2 * p') := min_le_right _ _
    have e3 : (1 - ρ - t) / (2 * p') < (1 - ρ - t') / p' - ε + (1 - ρ - t) / (2 * p') + ε := by
      have : (1 - ρ - t) / p' ≤ (1 - ρ - t') / p' :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 : (1 - ρ - t) / (2 * p') * 2 = (1 - ρ - t) / p' := by field_simp; ring
      nlinarith [div_pos (show 0 < 1 - ρ - t by linarith) (show (0:ℝ) < 2 * p' by linarith)]
    rw [e1]
    have : t' - t' / p' + (1 - ρ) / p' = t - ε + (1 - ρ - t') / p' := by simp only [t']; ring
    rw [this]
    have : (1 - ρ - t) / p' ≤ (1 - ρ - t') / p' := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2 : (1 - ρ - t) / (2 * p') * 2 = (1 - ρ - t) / p' := by field_simp; ring
    nlinarith [div_pos (show 0 < 1 - ρ - t by linarith) (show (0:ℝ) < 2 * p' by linarith)]
  obtain ⟨s, hts, hss0⟩ := exists_between hs0
  -- sets with power bounds on balls
  obtain ⟨mTh, monoTh, boundTh, exhTh⟩ := rational_frostman (fun (u : E) r => μ (ball u r))
    (fun u r r' hrr' => measure_mono (ball_subset_ball hrr'))
    (fun r => Kernel.measurable_kernel_prodMk_left (κ := Kernel.const E μ)
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const))
    (fun u r => prob_le_one) hh.le
  obtain ⟨mT, monoT, boundT, exhT⟩ := rational_frostman (fun (z : E × ℝ) r => γ z.1 (ball z.2 r))
    (fun z r r' hrr' => measure_mono (ball_subset_ball hrr'))
    (fun r => measurable_kernel_ball γ r) (fun z r => prob_le_one) ht'0.le
  set Th := fun n : ℕ => {u | ∀ r : ℚ, 0 < (r:ℝ) → μ (ball u r) ≤ ENNReal.ofReal (n * (r:ℝ) ^ h)}
  set T := fun n : ℕ => {z : E × ℝ | ∀ r : ℚ, 0 < (r:ℝ) → γ z.1 (ball z.2 r) ≤ ENNReal.ofReal (n * (r:ℝ) ^ t')}
  set G := fun n : ℕ => (A ∩ Th n) ×ˢ (univ : Set ℝ) ∩ T n
  have mG : ∀ n, MeasurableSet (G n) := fun n => ((hA.inter (mTh n)).prod MeasurableSet.univ).inter (mT n)
  have monoG : Monotone G := fun n m hnm => inter_subset_inter
    (prod_mono (inter_subset_inter_right _ (monoTh hnm)) subset_rfl) (monoT hnm)
  obtain ⟨n, hn⟩ : ∃ n, 0 < η (G n) := by
    have claim : ∀ᵐ z ∂η, z.1 ∈ A → ∃ n, z ∈ G n := by
      have h1 : ∀ᵐ u ∂μ, u ∈ A → ∃ n, u ∈ Th n := by
        rw [← ae_restrict_iff' hA]; exact horiz.mono fun u hu => exhTh u hu
      have h1' : ∀ᵐ z ∂η, z.1 ∈ A → ∃ n, z.1 ∈ Th n := by
        have : ∀ᵐ u ∂η.map Prod.fst, u ∈ A → ∃ n, u ∈ Th n := by
          rw [← Measure.fst, Measure.fst_compProd]; exact h1
        exact ae_of_ae_map measurable_fst.aemeasurable this
      have h2 : ∀ᵐ z ∂η, ∃ n, z ∈ T n := slices.mono fun z hz =>
        exhT z ((hz t' ht't).mono fun r hr => hr.2)
      filter_upwards [h1', h2] with z hz1 hz2 hzA
      obtain ⟨n1, hn1⟩ := hz1 hzA
      obtain ⟨n2, hn2⟩ := hz2
      exact ⟨max n1 n2, ⟨⟨hzA, monoTh (le_max_left _ _) hn1⟩, mem_univ _⟩, monoT (le_max_right _ _) hn2⟩
    have hAη : η (A ×ˢ univ) = μ A := by
      rw [Measure.compProd_apply_prod hA MeasurableSet.univ]; simp
    have le : η (A ×ˢ univ) ≤ η (⋃ n, G n) := by
      apply measure_mono_ae
      filter_upwards [claim] with z hz hzA
      obtain ⟨n, hn⟩ := hz hzA.1
      exact mem_iUnion.2 ⟨n, hn⟩
    rw [monoG.measure_iUnion, hAη] at le
    have := hμA.trans_le le
    exact lt_iSup_iff.1 this
  set S := A ∩ Th n
  have hS : MeasurableSet S := hA.inter (mTh n)
  set β := η.restrict (G n)
  have hβ : β = (μ.restrict S) ⊗ₘ restrictKernel γ (T n) := restrict_compProd_eq μ γ hS (mT n)
  set ρ' := restrictKernel γ (G n)ᶜ
  have hρ : η.restrict (G n)ᶜ = μ ⊗ₘ ρ' := by
    have := restrict_compProd_eq μ γ MeasurableSet.univ (mG n).compl
    rwa [Measure.restrict_univ, univ_prod_univ, univ_inter] at this
  have hsum : η = β + μ ⊗ₘ ρ' := by rw [← hρ]; exact (Measure.restrict_add_restrict_compl (mG n)).symm
  have hm : 0 < β.real univ := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  -- collision estimate for the Frostman piece
  have coll := slice_gain_collision (μ.restrict S) (restrictKernel γ (T n))
    (fun u => (restrictKernel_le γ (mT n) u univ).trans prob_le_one) ω hpq (by linarith) hC hω' ha hah ht'1
    (Dσ := (2:ℝ) ^ h * n) (Dκ := (2:ℝ) ^ t' * n) (s := s) (by positivity) (by positivity)
    (by
      filter_upwards [ae_restrict_mem hS] with u hu r hr
      exact (Measure.restrict_le_self _).trans (boundTh n u hu.2 r hr))
    (fun u => by
      rw [restrictKernel_eq γ (mT n) u]
      filter_upwards [ae_restrict_mem (measurable_prodMk_left (mT n))] with y hy r hr
      exact (Measure.restrict_le_self _).trans (boundT n (u, y) hy r hr))
    hss0
  rw [← hβ] at coll
  refine ⟨β.real univ * (s - t) / 2, by have := sub_pos.2 hts; positivity, ?_⟩
  filter_upwards [coll] with θ hθ c hc a
  have bndθ : ∀ᵐ z ∂η, slopeProj θ z ∈ Icc (-(M0 + ‖θ‖ * M0)) (M0 + ‖θ‖ * M0) := by
    filter_upwards [bounded] with z hz
    have hi := abs_real_inner_le_norm θ z.1
    have : |slopeProj θ z| ≤ M0 + ‖θ‖ * M0 := by
      unfold slopeProj
      calc |z.2 + ⟪θ, z.1⟫_ℝ| ≤ |z.2| + |⟪θ, z.1⟫_ℝ| := abs_add _ _
        _ ≤ M0 + ‖θ‖ * M0 := add_le_add hz.2 (hi.trans (mul_le_mul_of_nonneg_left hz.1 (norm_nonneg _)))
    exact abs_le.1 this
  have slicesρ : ∀ᵐ z ∂(μ ⊗ₘ ρ'), ∀ t'' < t, ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < γ z.1 (ball z.2 r) ∧ γ z.1 (ball z.2 r) ≤ ENNReal.ofReal (r ^ t'') := by
    rw [← hρ]; exact ae_restrict_of_ae slices
  exact entropy_eventually_of_decomposition μ γ ρ' (fun u => restrictKernel_le γ (mG n).compl u) β hsum θ
    ht0.le ht1 hts hm bndθ hθ slicesρ hc a

end Takagi
