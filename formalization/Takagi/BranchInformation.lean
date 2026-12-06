import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Uniform control of the branch information in the stationary similarity
formula. The covering estimate compares two arbitrary finite measures, even
when they have atoms, and holds simultaneously over the observation radii. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal Topology

/-- All centers admitting a ball with branch mass less than a given fraction
of its total mass have small branch measure. The constant depends only on
the ambient Besicovitch space. Radii can range over any bounded interval. -/
theorem branch_light_centers {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [HasBesicovitchCovering E] :
    ∃ N : ℕ, ∀ (ρ ν : Measure E) (R : ℝ) (e : ℝ≥0∞),
      ρ {x | ∃ r : ℝ, 0<r ∧ r≤R ∧ ρ (closedBall x r)<e*ν (closedBall x r)}
        ≤ (N:ℝ≥0∞)*e*ν univ := by
  classical
  obtain ⟨N,τ,hτ,config⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E)
  refine ⟨N,?_⟩
  intro ρ ν R e
  let S := {x : E | ∃ r : ℝ, 0<r ∧ r≤R ∧ ρ (closedBall x r)<e*ν (closedBall x r)}
  choose r pos bound light using fun x : S => x.property
  let P : Besicovitch.BallPackage S E := ⟨Subtype.val,r,pos,R,bound⟩
  obtain ⟨u,disj,cover⟩ := Besicovitch.exist_disjoint_covering_families hτ config P
  let B (x : S) := closedBall x.val (r x)
  let V (i : Fin N) := ⋃ (x : S) (_ : x ∈ u i), B x
  have count (i : Fin N) : (u i).Countable := (disj i).countable_of_nonempty_interior
    fun x _ => (nonempty_ball.2 (pos x)).mono ball_subset_interior_closedBall
  have mass (i : Fin N) : ρ (V i) ≤ e*ν univ := by
    have calcMass (μ : Measure E) : μ (V i) = ∑' x : u i, μ (B x.val) :=
      measure_biUnion (count i) (disj i) (fun _ _ => measurableSet_closedBall)
    rw [calcMass]
    calc
      _ ≤ ∑' x : u i, e*ν (B x.val) := ENNReal.tsum_le_tsum (fun x => (light x.val).le)
      _ = e * ν (V i) := by rw [ENNReal.tsum_mul_left,←calcMass]
      _ ≤ _ := mul_le_mul_left' (measure_mono (subset_univ _)) e
  have subset : S ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 (cover (mem_range_self (⟨x,hx⟩ : S)))
    obtain ⟨j,hj⟩ := mem_iUnion.1 hi
    obtain ⟨hj',inc⟩ := mem_iUnion.1 hj
    exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hj',ball_subset_closedBall inc⟩⟩⟩
  exact (measure_mono subset).trans ((measure_iUnion_fintype_le ρ V).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => mass i)).trans_eq (by simp [nsmul_eq_mul,mul_assoc])))

/-- Almost every center of any measure has positive mass in every open ball. -/
theorem ae_positive_balls {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] (μ : Measure E) :
    ∀ᵐ z ∂μ, ∀ r>0, 0<μ (ball z r) := by
  have point (U : Set E) : ∀ᵐ z ∂μ, μ U=0 → z ∉ U := by
    by_cases h : μ U=0
    · exact (measure_zero_iff_ae_nmem.mp h).mono (fun _ hx _ => hx)
    · exact Eventually.of_forall (fun _ H => (h H).elim)
  filter_upwards [(eventually_countable_ball (countable_countableBasis E)).2
    (fun U _ => point U)] with z test
  intro r hr
  obtain ⟨U,hU,hz,sub⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open (mem_ball_self hr) isOpen_ball
  exact (pos_iff_ne_zero.mpr (fun zero => test U hU zero hz)).trans_le (measure_mono sub)

end Takagi
