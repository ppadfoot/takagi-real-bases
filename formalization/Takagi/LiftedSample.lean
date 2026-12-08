import Takagi.ParentPieces
import Takagi.HPieceEvent

/-! # The lifted sample `(X, Re D, Im D, Y)`

For the interval source, `X` is the input at time zero, `Y` the sampled height,
and `D` the complex coordinate of the future levels of the parent phase at `X`
with ratio `λc`. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology InnerProductSpace

theorem measurable_futureLift : Measurable futureLift :=
  measurable_pi_lambda _ fun n => measurePreserving_phaseLift.measurable.comp (measurable_pi_apply _)

theorem measurable_complexCoordinate_joint {a : ℂ} (ha : ‖a‖ < 1) (b : ℝ) :
    Measurable (fun p : (ℕ → ℝ) × ℝ => complexCoordinate a b p.1 p.2) := by
  let f (i : ℕ) (p : (ℕ → ℝ) × ℝ) := a^i*(tentSlope (p.1 i+b^i*p.2):ℂ)
  have mt : Measurable tentSlope := (measurable_of_countable (f := fun k : ℤ => (-1:ℝ)^k)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have each (i : ℕ) : Measurable (f i) :=
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (mt.comp (((measurable_pi_apply i).comp measurable_fst).add (measurable_const.mul measurable_snd))))
  apply measurable_of_tendsto_metrizable (f := fun n p => ∑ i ∈ Finset.range n, f i p)
    (fun n => Finset.measurable_sum _ fun i _ => each i)
  apply tendsto_pi_nhds.mpr; intro p
  exact (complex_coordinate_summable ha (fun i => p.1 i+b^i*p.2)).hasSum.tendsto_sum_nat

theorem norm_complexCoordinate_le {a : ℂ} (ha : ‖a‖ < 1) (b : ℝ) (U : ℕ → ℝ) (x : ℝ) :
    ‖complexCoordinate a b U x‖ ≤ 1 / (1 - ‖a‖) := by
  unfold complexCoordinate
  have bound (j : ℕ) : ‖a^j*(tentSlope (U j+b^j*x):ℂ)‖ ≤ ‖a‖^j := by
    simp [tentSlope, norm_mul, norm_pow, norm_zpow]
  have sm := summable_geometric_of_lt_one (norm_nonneg a) ha
  calc ‖∑' j, a^j*(tentSlope (U j+b^j*x):ℂ)‖ ≤ ∑' j, ‖a‖^j :=
        tsum_of_norm_bounded sm.hasSum bound
    _ = 1 / (1 - ‖a‖) := by rw [tsum_geometric_of_lt_one (norm_nonneg a) ha, one_div]

/-- The complex coordinate at the sampled input. -/
def liftedD (b lam : ℝ) (c : ℂ) (z : IntervalSource) : ℂ :=
  complexCoordinate ((lam:ℂ)*c) b (futureLift (timePhase b 0 z)) (timeInput 0 z)

/-- The lifted sample `(X, Re D, Im D, Y)`. -/
def liftedSample (b lam : ℝ) (c : ℂ) (z : IntervalSource) : Fin 4 → ℝ :=
  ![timeInput 0 z, (liftedD b lam c z).re, (liftedD b lam c z).im, sampledHeight b lam z]

theorem lam_c_lt_one {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    ‖(lam:ℂ)*c‖ < 1 := by
  have lp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg lp.le]
  nlinarith [mul_nonneg lp.le (sub_nonneg.mpr hc.le), norm_nonneg c]

theorem measurable_liftedD {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    Measurable (liftedD b lam c) := by
  have m := measurable_complexCoordinate_joint (lam_c_lt_one hb hs h1 hc) b
  have mf : Measurable (fun z : IntervalSource => futureLift (timePhase b 0 z)) :=
    measurable_futureLift.comp (timePhase_measurable b 0)
  have mm : Measurable (fun z : IntervalSource => (futureLift (timePhase b 0 z), timeInput 0 z)) :=
    mf.prodMk (timeInput_measurable 0)
  have h := m.comp mm
  exact h

theorem measurable_liftedSample {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    Measurable (liftedSample b lam c) := by
  have mD := measurable_liftedD hb hs h1 hc
  apply measurable_pi_lambda; intro i
  fin_cases i
  · exact timeInput_measurable 0
  · exact Complex.continuous_re.measurable.comp mD
  · exact Complex.continuous_im.measurable.comp mD
  · exact measurable_sampledHeight hb hs h1

/-- The projection of a vector of four coordinates with a direction in three. -/
theorem hForm_four (θ : HSpace 3) (u : Fin 4 → ℝ) :
    hForm θ u = (θ 0 * u 0 + θ 1 * u 1 + θ 2 * u 2 + u 3) / Real.sqrt (1 + ‖θ‖ ^ 2) := by
  unfold hForm vecH
  congr 1
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, toH_apply]
  simp [Fin.castSucc]; ring

theorem abs_hForm_le_sum (θ : HSpace 3) (u : Fin 4 → ℝ) :
    |hForm θ u| ≤ |u 0| + |u 1| + |u 2| + |u 3| := by
  rw [hForm_four]
  have B : 1 ≤ Real.sqrt (1 + ‖θ‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖θ‖])
  have bp : 0 < Real.sqrt (1 + ‖θ‖ ^ 2) := by linarith
  have ci (i : Fin 3) : |θ i| ≤ Real.sqrt (1 + ‖θ‖ ^ 2) := by
    have h1 : |θ i| ≤ ‖θ‖ := by
      have := PiLp.norm_apply_le θ i
      simpa [Real.norm_eq_abs] using this
    have h2 : ‖θ‖ ≤ Real.sqrt (1 + ‖θ‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  rw [abs_div, abs_of_pos bp, div_le_iff₀ bp]
  calc |θ 0 * u 0 + θ 1 * u 1 + θ 2 * u 2 + u 3|
      ≤ |θ 0| * |u 0| + |θ 1| * |u 1| + |θ 2| * |u 2| + |u 3| := by
        rw [← abs_mul, ← abs_mul, ← abs_mul]
        calc _ ≤ |θ 0 * u 0 + θ 1 * u 1 + θ 2 * u 2| + |u 3| := abs_add _ _
          _ ≤ |θ 0 * u 0 + θ 1 * u 1| + |θ 2 * u 2| + |u 3| := by gcongr; exact abs_add _ _
          _ ≤ |θ 0 * u 0| + |θ 1 * u 1| + |θ 2 * u 2| + |u 3| := by gcongr; exact abs_add _ _
    _ ≤ Real.sqrt (1 + ‖θ‖ ^ 2) * |u 0| + Real.sqrt (1 + ‖θ‖ ^ 2) * |u 1| +
          Real.sqrt (1 + ‖θ‖ ^ 2) * |u 2| + Real.sqrt (1 + ‖θ‖ ^ 2) * |u 3| := by
        gcongr
        · exact ci 0
        · exact ci 1
        · exact ci 2
        · exact le_mul_of_one_le_left (abs_nonneg _) B
    _ = _ := by ring

end Takagi
