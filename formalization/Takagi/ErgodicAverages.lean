import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The pointwise ergodic theorem used by the stationary information formula.
The proof uses finite maximal sums, and gives the almost sure conclusion
for integrable measurable observations without boundedness assumptions. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {f : X → ℝ}

private def peak (T : X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | k+1 => fun x => max 0 (f x + peak T f k (T x))

private theorem peak_nonneg (T : X → X) (f : X → ℝ) (k : ℕ) (x : X) : 0≤peak T f k x := by
  cases k with
  | zero => rfl
  | succ k => exact le_max_left _ _

private theorem peak_increasing (T : X → X) (f : X → ℝ) (k : ℕ) (x : X) :
    peak T f k x ≤ peak T f (k+1) x := by
  induction k generalizing x with
  | zero => exact peak_nonneg ..
  | succ k ih => exact max_le_max_left 0 (add_le_add_left (ih (T x)) _)

private theorem peak_measurable (mt : Measurable T) (mf : Measurable f) (k : ℕ) : Measurable (peak T f k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact measurable_const.max (mf.add (ih.comp mt))

private theorem peak_integrable (pres : MeasurePreserving T μ μ) (hf : Integrable f μ) (k : ℕ) :
    Integrable (peak T f k) μ := by
  induction k with
  | zero => exact integrable_zero _ _ _
  | succ k ih => exact (integrable_const (0:ℝ)).sup (hf.add ((pres.integrable_comp ih.aestronglyMeasurable).2 ih))

private theorem sum_le_peak (T : X → X) (f : X → ℝ) (k : ℕ) (x : X) :
    birkhoffSum T f k x ≤ peak T f k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [birkhoffSum_succ']
    exact (add_le_add_left (ih (T x)) _).trans (le_max_right _ _)

/-- Finite maximal ergodic inequality for the set where some initial
partial sum is positive, expressed using its running maximum. -/
private theorem peak_integral (pres : MeasurePreserving T μ μ) (mf : Measurable f) (hf : Integrable f μ) (k : ℕ) :
    0 ≤ ∫ x, ({x | 0<peak T f (k+1) x}.indicator f) x ∂μ := by
  let A := {x | 0<peak T f (k+1) x}
  have ma : MeasurableSet A := measurableSet_lt measurable_const (peak_measurable pres.measurable mf _)
  have ik := peak_integrable pres hf k
  have ik1 := peak_integrable pres hf (k+1)
  have same : (∫ x, peak T f k (T x) ∂μ) = ∫ x, peak T f k x ∂μ := by
    rw [←integral_map pres.measurable.aemeasurable (peak_measurable pres.measurable mf k).aestronglyMeasurable,pres.map_eq]
  have pos := integral_mono ik ik1 (peak_increasing T f k)
  have cmp := integral_mono (ik1.sub ((pres.integrable_comp ik.aestronglyMeasurable).2 ik)) (hf.indicator ma)
    (show (fun x => peak T f (k+1) x-peak T f k (T x)) ≤ A.indicator f from fun x => by
      change peak T f (k+1) x-peak T f k (T x) ≤ A.indicator f x
      by_cases h : x ∈ A
      · rw [indicator_of_mem h]; change 0<max 0 (f x+peak T f k (T x)) at h
        have v := lt_of_not_ge (fun bad => (not_lt_of_ge (max_le le_rfl bad)) h)
        change max 0 (f x+peak T f k (T x))-peak T f k (T x)≤f x
        rw [max_eq_right v.le]; linarith
      · rw [indicator_of_not_mem h]
        have z : peak T f (k+1) x=0 := le_antisymm (le_of_not_gt h) (peak_nonneg ..)
        rw [z]; linarith [peak_nonneg T f k (T x)])
  change 0≤∫ x, A.indicator f x ∂μ
  change (∫ x, peak T f (k+1) x-peak T f k (T x) ∂μ) ≤ _ at cmp
  have ikt : Integrable (fun x => peak T f k (T x)) μ := (pres.integrable_comp ik.aestronglyMeasurable).2 ik
  rw [integral_sub ik1 ikt,same] at cmp
  exact (sub_nonneg.mpr pos).trans cmp

private def unboundedSums (T : X → X) (g : X → ℝ) : Set X :=
  {x | ∀ m : ℕ, ∃ n : ℕ, (m:ℝ)<birkhoffSum T g n x}

private theorem measurable_unbounded (mt : Measurable T) (mf : Measurable f) :
    MeasurableSet (unboundedSums T f) := by
  unfold unboundedSums
  simp only [setOf_forall,setOf_exists]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (Finset.measurable_sum _ (fun j _ => mf.comp (mt.iterate j)))

private theorem forward_unbounded (T : X → X) (f : X → ℝ) :
    unboundedSums T f ⊆ T ⁻¹' unboundedSums T f := by
  intro x hx m
  obtain ⟨l,hl⟩ := exists_nat_gt (max 0 (m+f x))
  obtain ⟨n,hn⟩ := hx l
  cases n with
  | zero => simp [birkhoffSum] at hn; linarith [Nat.cast_nonneg (α := ℝ) l]
  | succ n =>
    refine ⟨n,?_⟩
    rw [birkhoffSum_succ'] at hn
    linarith [(le_max_right (0:ℝ) (m+f x)).trans_lt hl]

/-- Partial sums of a negative-mean integrable observable are bounded
above almost surely for an ergodic probability-preserving map. -/
theorem ergodic_negative_sums_bounded (erg : Ergodic T μ) (mf : Measurable f) (hf : Integrable f μ)
    (mean : (∫ x, f x ∂μ)<0) : ∀ᵐ x ∂μ, ∃ M : ℕ, ∀ n : ℕ, birkhoffSum T f n x ≤ M := by
  classical
  let A := unboundedSums T f
  rcases erg.ae_empty_or_univ_of_ae_le_preimage (measurable_unbounded erg.toMeasurePreserving.measurable mf).nullMeasurableSet
    (Eventually.of_forall (forward_unbounded T f)) with none | full
  · filter_upwards [none] with x hx
    have H : x ∉ unboundedSums T f := fun h => (hx.mp h).elim
    simpa [unboundedSums,not_forall,not_exists,not_lt] using H
  have eventuallyPos : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, 0<peak T f (n+1) x := by
    filter_upwards [full] with x hx
    have all : x ∈ unboundedSums T f := hx.mpr trivial
    obtain ⟨k,hk⟩ := all 0
    have pos : 0<peak T f k x := (by simpa using hk : 0<birkhoffSum T f k x).trans_le (sum_le_peak ..)
    have mono : Monotone (fun k => peak T f k x) := monotone_nat_of_le_succ (fun k => peak_increasing T f k x)
    exact eventually_atTop.2 ⟨k,fun n hn => pos.trans_le (mono (by omega))⟩
  let P (n : ℕ) := {x | 0<peak T f (n+1) x}
  have mp (n : ℕ) : MeasurableSet (P n) := measurableSet_lt measurable_const (peak_measurable erg.toMeasurePreserving.measurable mf _)
  have lim : Tendsto (fun n => ∫ x, (P n).indicator f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (mf.indicator (mp n)).aestronglyMeasurable) hf.norm
      (fun n => Eventually.of_forall (fun x => norm_indicator_le_norm_self _ _))
      (eventuallyPos.mono (fun x hp => tendsto_const_nhds.congr' (hp.mono fun n h => (indicator_of_mem (s := P n) h f).symm)))
  exact ((not_le_of_gt mean) (ge_of_tendsto lim (Eventually.of_forall (peak_integral erg.toMeasurePreserving mf hf)))).elim

/-- The arithmetic mean of the first n observations of an orbit. -/
def timeMean (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) := birkhoffSum T f n x / n

private theorem eventual_timeMean_lt (erg : Ergodic T μ) (mf : Measurable f) (hf : Integrable f μ)
    {c : ℝ} (hc : (∫ x, f x ∂μ)<c) : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, timeMean T f n x<c := by
  obtain ⟨a,ma,ac⟩ := exists_between hc
  let g (x : X) := f x-a
  have intg : Integrable g μ := hf.sub (integrable_const a)
  have neg : (∫ x, g x ∂μ)<0 := by
    simpa [g,integral_sub hf (integrable_const a)] using sub_neg.mpr ma
  filter_upwards [ergodic_negative_sums_bounded erg (mf.sub measurable_const) intg neg] with x bounded
  obtain ⟨M,HM⟩ := bounded
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((M:ℝ)/(c-a))),
    eventually_gt_atTop 0] with n big hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have cap := (div_lt_iff₀ (sub_pos.mpr ac)).1 big
  have form : birkhoffSum T g n x=birkhoffSum T f n x-n*a := by
    simp [birkhoffSum,g,Finset.sum_sub_distrib]
  exact (div_lt_iff₀ hn0).2 (by linarith [form,HM n])

/-- Pointwise ergodic theorem on an arbitrary ergodic probability system. -/
theorem ergodic_timeMean {T : X → X} (erg : Ergodic T μ) (mf : Measurable f) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => timeMean T f n x) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let m := ∫ x, f x ∂μ
  have upper (q : ℚ) : ∀ᵐ x ∂μ, m<(q:ℝ) → ∀ᶠ n : ℕ in atTop, timeMean T f n x<q := by
    by_cases h : m<(q:ℝ)
    · exact (eventual_timeMean_lt erg mf hf h).mono (fun _ H _ => H)
    · exact Eventually.of_forall (fun _ bad => (h bad).elim)
  have lower (q : ℚ) : ∀ᵐ x ∂μ, (q:ℝ)<m → ∀ᶠ n : ℕ in atTop, (q:ℝ)<timeMean T f n x := by
    by_cases h : (q:ℝ)<m
    · have h' : (∫ x, -f x ∂μ)< -(q:ℝ) := by rw [integral_neg]; exact neg_lt_neg h
      filter_upwards [eventual_timeMean_lt erg mf.neg hf.neg h'] with x lim
      intro _
      filter_upwards [lim] with n hn
      simpa [timeMean,birkhoffSum,Finset.sum_neg_distrib,neg_div] using hn
    · exact Eventually.of_forall (fun _ bad => (h bad).elim)
  filter_upwards [ae_all_iff.2 upper,ae_all_iff.2 lower] with x up low
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨q,hq,qm⟩ := exists_rat_btwn hl
    exact (low q qm).mono fun _ hn => hq.trans hn
  · intro l hl
    obtain ⟨q,mq,ql⟩ := exists_rat_btwn hl
    exact (up q mq).mono fun _ hn => hn.trans ql

end Takagi
