import Takagi.Prof.PLBasic
import Takagi.IntervalTrajectory
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.BernoulliShift
import Takagi.TrajectoryNoise
import Takagi.Prof.HeightBranch
import Takagi.CompactLaws
import Mathlib.MeasureTheory.Function.Floor

/-! Construction of the actual phase, input and cut process of the
stationary interval lemma. The driving shift is ergodic for any ergodic
physical phase law. At every time the centered phase is independent of
the whole input path, including its past. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure PhaseCircle) := ⟨UnitAddCircle.measure_univ⟩

def timePiece (b : ℝ) (j : ℤ) (z : IntervalSource) := pidx (unitRep (timePhase b j z 0)+timeInput j z)

theorem timePiece_measurable (b : ℝ) (j : ℤ) : Measurable (timePiece b j) :=
  measurable_pidx.comp
    ((unitRep_preserving.measurable.comp ((measurable_pi_apply 0).comp (timePhase_measurable b j))).add (timeInput_measurable j))

/-- The branch label takes only finitely many values. -/
theorem timeLabel_bounds {b : ℝ} (hb : 1<b) (j : ℤ) (z : IntervalSource) :
    0≤timeDigit b j z ∧ timeDigit b j z≤⌈b⌉ ∧ -(PLProfile.N:ℤ)≤timePiece b j z ∧ timePiece b j z≤PLProfile.N := by
  have hx := (unitRep_spec (z.2 j)).1
  have hv := (unitRep_spec (timePhase b j z 0)).1
  change 0 ≤ timeInput j z ∧ timeInput j z < 1 at hx
  have ha : 0≤timeCut b j z ∧ timeCut b j z<1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have bound : b*timeInput j z<b := by nlinarith
  have pb := pidx_bounds (add_nonneg hv.1 hx.1) (by linarith [hv.2, hx.2])
  refine ⟨Int.floor_nonneg.2 (add_nonneg (mul_nonneg (zero_lt_one.trans hb).le hx.1) ha.1),?_,
    pb.1,?_⟩
  · have l := Int.floor_le (b*timeInput j z+timeCut b j z)
    have c := Int.le_ceil b
    change ⌊_⌋≤⌈b⌉
    by_contra h
    have hh : ⌈b⌉+1≤⌊b*timeInput j z+timeCut b j z⌋ := by omega
    have H : ((⌈b⌉:ℤ):ℝ)+1≤((⌊b*timeInput j z+timeCut b j z⌋:ℤ):ℝ) := by exact_mod_cast hh
    linarith
  · exact pb.2

end Takagi.Prof