import Takagi.DirectionMeasure
import Mathlib.MeasureTheory.Measure.Real

/-! Hyperplane decay in the paper's small-strip formulation. The valid centers
include the full support because the mass is carried by a compact image. -/
noncomputable section
namespace Takagi
open Set MeasureTheory

private theorem strip_complement_bound {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {S T O : Set E} {ε : ℝ} (he : 0 ≤ ε) (mS : MeasurableSet S) (meas : MeasurableSet O)
    (disj : Disjoint T O) (mass : ENNReal.ofReal ε * μ S ≤ μ (S ∩ O)) :
    μ.real (S ∩ T) ≤ (1-ε)*μ.real S := by
  have H := ENNReal.toReal_mono (measure_ne_top μ _) mass
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal he] at H
  have subset : S ∩ T ⊆ S \ (S ∩ O) := fun _ h => ⟨h.1,fun v => Set.disjoint_left.mp disj h.2 v.2⟩
  have cmp := measureReal_mono (μ := μ) subset
  rw [measureReal_diff inter_subset_left (mS.inter meas)] at cmp
  change ε*μ.real S ≤ μ.real (S ∩ O) at H
  linarith

theorem ScalarMassEscape.strip_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (h : ScalarMassEscape μ K) :
    ∃ ε > 0, ∃ r₀ > 0, ∀ z ∈ K, ∀ r > 0, r ≤ r₀ → ∀ t : ℝ,
      μ.real (Metric.ball z r ∩ Metric.ball t (ε*r)) ≤ (1-ε)*μ.real (Metric.ball z r) := by
  obtain ⟨ε,he,R,hR,H⟩ := h
  refine ⟨ε,he,R,hR,?_⟩
  intro z hz r hr small t
  apply strip_complement_bound μ he.le measurableSet_ball (measurableSet_lt measurable_const (by fun_prop)) _ (H z hz r hr small t)
  exact Set.disjoint_left.mpr fun p hp ho => (not_lt_of_ge (le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq] using hp))) ho

/-- Lines are now given Euclidean unit normals, so εr is precisely the
Euclidean half-width of the strip. -/
theorem PlanarMassEscape.strip_decay {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (h : PlanarMassEscape μ K) :
    ∃ ε > 0, ∃ r₀ > 0, ∀ z ∈ K, ∀ r > 0, r ≤ r₀ → ∀ A B C : ℝ, A^2+B^2=1 →
      μ.real (openDisc z r ∩ {p | |A*p.1+B*p.2+C| < ε*r}) ≤ (1-ε)*μ.real (openDisc z r) := by
  obtain ⟨ε,he,R,hR,H⟩ := h
  refine ⟨ε,he,R,hR,?_⟩
  intro z hz r hr small A B C unit
  let L := |A|+|B|
  have big : 1 ≤ L := by
    have H := mul_nonneg (abs_nonneg A) (abs_nonneg B)
    by_contra! h
    change |A|+|B| < 1 at h
    nlinarith [sq_abs A,sq_abs B,mul_self_lt_mul_self (add_nonneg (abs_nonneg A) (abs_nonneg B)) h]
  have pos : 0<L := zero_lt_one.trans_le big
  have norm : |A/L|+|B/L|=1 := by rw [abs_div,abs_div,abs_of_pos pos,←add_div]; exact div_self pos.ne'
  let O := outsideLine (A/L) (B/L) (C/L) (ε*r)
  have out := H z hz r hr small (A/L) (B/L) (C/L) norm
  apply strip_complement_bound μ he.le (show MeasurableSet (openDisc z r) from measurableSet_lt (by fun_prop) measurable_const) (show MeasurableSet O from measurableSet_lt measurable_const (by fun_prop)) _ out
  apply Set.disjoint_left.mpr
  intro p hT hO
  change ε*r < |A/L*p.1+B/L*p.2+C/L| at hO
  rw [show A/L*p.1+B/L*p.2+C/L=(A*p.1+B*p.2+C)/L by ring,abs_div,abs_of_pos pos,lt_div_iff₀ pos] at hO
  exact (not_lt_of_ge ((le_mul_of_one_le_right (mul_nonneg he.le hr.le) big).trans hO.le)) hT

end Takagi
