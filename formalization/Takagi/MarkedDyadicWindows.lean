import Takagi.MarkedAdaptation
import Mathlib.MeasureTheory.Function.Floor

/-! Conditional adaptation for the translated dyadic cells in the paper.
The depth and prefix are both part of the window data. The mark keeps the
original point and translation at all depths. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology

abbrev ObservationCube (d : ℕ) := Fin d → Set.Icc (0:ℝ) 1

/-- Index of the translated half-open dyadic cell containing the point. -/
def translatedCell {d : ℕ} (a u : Fin d → ℝ) (k : ℕ) : Fin d → ℤ :=
  fun i => ⌊(2:ℝ)^k * (u i - a i)⌋

/-- Location within that cell after normalization to the unit cube. -/
def translatedCellPoint {d : ℕ} (a u : Fin d → ℝ) (k : ℕ) : ObservationCube d :=
  fun i => ⟨Int.fract ((2:ℝ)^k * (u i-a i)),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

private theorem floor_scaled (x : ℝ) {q : ℤ} (hq : 0 < q) :
    ⌊x * q⌋ / q = ⌊x⌋ := by
  apply le_antisymm
  · apply Int.le_of_lt_add_one
    rw [Int.ediv_lt_iff_lt_mul hq,Int.floor_lt]
    push_cast
    exact mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) (by exact_mod_cast hq)
  · rw [Int.le_ediv_iff_mul_le hq,Int.le_floor,Int.cast_mul]
    exact mul_le_mul_of_nonneg_right (Int.floor_le _) (by exact_mod_cast hq.le)

theorem translatedCell_parent {d n k : ℕ} (hn : n ≤ k) (a u : Fin d → ℝ) (i : Fin d) :
    translatedCell a u k i / (2:ℤ)^(k-n) = translatedCell a u n i := by
  have H := floor_scaled ((2:ℝ)^n * (u i-a i)) (q := (2:ℤ)^(k-n)) (by positivity)
  have eql : (2:ℝ)^n * (u i-a i) * ((2:ℤ)^(k-n):ℤ) = (2:ℝ)^k * (u i-a i) := by
    push_cast
    rw [mul_right_comm,←pow_add,Nat.add_sub_of_le hn]
  simpa only [eql,translatedCell] using H

section
variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    {d : ℕ} (s : Ω → S) (a u : Ω → Fin d → ℝ)

private def coarseCellData (n : ℕ) (x : Ω) := ((s x,a x),translatedCell (a x) (u x) n)

def dyadicWindowData {T : Type*} (w : Ω → T) (k : Ω → ℕ) (x : Ω) :=
  ((s x,a x),((k x,translatedCell (a x) (u x) (k x)),w x))

variable {s a u}

theorem measurable_translatedCell_at_depth (ma : Measurable a) (mu : Measurable u)
    {k : Ω → ℕ} (mk : Measurable k) : Measurable (fun x => translatedCell (a x) (u x) (k x)) := by
  apply measurable_pi_lambda; intro i
  exact Int.measurable_floor.comp (((measurable_of_countable (f := fun j : ℕ => (2:ℝ)^j)).comp mk).mul
    (((measurable_pi_apply i).comp mu).sub ((measurable_pi_apply i).comp ma)))

private theorem measurable_cellPoint (ma : Measurable a) (mu : Measurable u)
    {k : Ω → ℕ} (mk : Measurable k) : Measurable (fun x => translatedCellPoint (a x) (u x) (k x)) := by
  apply measurable_pi_lambda; intro i
  apply Measurable.subtype_mk
  exact measurable_fract.comp (((measurable_of_countable (f := fun j : ℕ => (2:ℝ)^j)).comp mk).mul
    (((measurable_pi_apply i).comp mu).sub ((measurable_pi_apply i).comp ma)))

omit mΩ in
private theorem parent_read {B : MeasurableSpace Ω} {r : Ω → ℕ} {n : ℕ} (nr : ∀ x, n ≤ r x)
    (mr : Measurable[B] r) (mc : Measurable[B] (fun x => translatedCell (a x) (u x) (r x))) :
    Measurable[B] (fun x => translatedCell (a x) (u x) n) := by
  apply measurable_pi_lambda; intro i
  have md := (@measurable_of_countable (ℤ × ℕ) ℤ _ _ _ _ (fun p => p.1 / (2:ℤ)^(p.2-n))).comp
    (((measurable_pi_apply i).comp mc).prodMk mr)
  convert md using 1
  exact funext fun x => (translatedCell_parent (nr x) (a x) (u x) i).symm

attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel

/-- The state, shift and input point are measurable in the limiting
coarse filtration. Each deeper recorded cell contains the coarse field. -/
theorem translated_cell_filtration (ms : Measurable s) (ma : Measurable a) (mu : Measurable u) :
    ∃ F : Filtration ℕ mΩ,
      Measurable[⨆ n, F n] (fun x => ((s x,a x),u x)) ∧
      ∀ {T : Type*} [MeasurableSpace T] (w : Ω → T) (r : Ω → ℕ) (n : ℕ),
      (∀ x, n ≤ r x) → F n ≤ MeasurableSpace.comap (dyadicWindowData s a u w r) inferInstance := by
  let C n := coarseCellData s a u n
  let A n := MeasurableSpace.comap (C n) inferInstance
  have mC (n : ℕ) : Measurable (C n) := (ms.prodMk ma).prodMk (measurable_translatedCell_at_depth ma mu measurable_const)
  have obs (n : ℕ) : Measurable[A n] (C n) := Measurable.of_comap_le le_rfl
  let F : Filtration ℕ mΩ := {
    seq := A
    mono' := by
      intro n j nj
      apply Measurable.comap_le
      exact (obs j).fst.prodMk (parent_read (r := fun _ => j) (fun _ => nj) measurable_const (obs j).snd)
    le' := fun n => (mC n).comap_le }
  let B := ⨆ n, F n
  have obs' (n : ℕ) : Measurable[B] (C n) := (obs n).mono (le_iSup (fun n => F n) n) le_rfl
  have point : Measurable[B] u := by
    apply measurable_pi_lambda; intro i
    let approx (n : ℕ) (x : Ω) := a x i + ((translatedCell (a x) (u x) n i : ℤ) : ℝ) / (2:ℝ)^n
    apply measurable_of_tendsto_metrizable (f := approx) (fun n =>
      (((measurable_pi_apply i).comp (obs' n).fst.snd).add
        (((measurable_of_countable (f := fun m : ℤ => (m:ℝ))).comp ((measurable_pi_apply i).comp (obs' n).snd)).div_const _)))
    apply tendsto_pi_nhds.2; intro x
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹<1)
    have err (n : ℕ) : |approx n x - u x i| ≤ ((2:ℝ)⁻¹)^n := by
      have pos : 0 < (2:ℝ)^n := by positivity
      have l := Int.floor_le ((2:ℝ)^n*(u x i-a x i))
      have h := Int.lt_floor_add_one ((2:ℝ)^n*(u x i-a x i))
      rw [inv_pow]
      change |a x i + _ / _ - u x i| ≤ _
      apply abs_le.2
      constructor
      · change -((2:ℝ)^n)⁻¹ ≤ a x i + (⌊(2:ℝ)^n*(u x i-a x i)⌋:ℝ) / (2:ℝ)^n - u x i
        field_simp [pos.ne']; apply (div_le_div_iff_of_pos_right pos).2; nlinarith
      · change a x i + (⌊(2:ℝ)^n*(u x i-a x i)⌋:ℝ) / (2:ℝ)^n - u x i ≤ ((2:ℝ)^n)⁻¹
        field_simp [pos.ne']; apply (div_le_div_iff_of_pos_right pos).2; nlinarith
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) err lim)
  letI : MeasurableSpace Ω := mΩ
  refine ⟨F,(obs' 0).fst.prodMk point,?_⟩
  intro T _ w r n nr
  let data := dyadicWindowData s a u w r
  have e : Measurable[MeasurableSpace.comap data inferInstance] data := Measurable.of_comap_le le_rfl
  exact (e.fst.prodMk (parent_read nr e.snd.fst.fst e.snd.fst.snd)).comap_le

/-- The normalized realized point and its actual conditional law given
the state, translation, window prefix, chosen depth and dyadic cell have
an adapted stable limit at almost every full mark. All measurable depths
at least the window index and all measurable prefixes are allowed. -/
theorem translated_dyadic_window_adaptation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u)
    (r : ℕ → Ω → ℕ) (mr : ∀ n, Measurable (r n)) (nr : ∀ n x, n ≤ r n x)
    {T : ℕ → Type*} [mT : ∀ n, MeasurableSpace (T n)]
    (w : (n : ℕ) → Ω → T n) (mw : ∀ n, Measurable (w n)) :
    ∃ (k : ℕ → ℕ) (Q : Kernel ((S × (Fin d → ℝ)) × (Fin d → ℝ))
        (ProbabilityMeasure (ObservationCube d) × ObservationCube d)),
      StrictMono k ∧ IsMarkovKernel Q ∧
      MarkedSampleLimit μ (fun x => ((s x,a x),u x))
        (fun n => conditionalWindowPair μ (dyadicWindowData s a u (w n) (r n))
          (fun x => translatedCellPoint (a x) (u x) (r n x))) k Q ∧
      ∀ᵐ z ∂μ.map (fun x => ((s x,a x),u x)), AdaptedPairLaw (Q z) := by
  obtain ⟨F,mark,sub⟩ := translated_cell_filtration (s := s) ms ma mu
  let data n := dyadicWindowData s a u (w n) (r n)
  have md (n : ℕ) : Measurable[mΩ] (data n) :=
    (ms.prodMk ma).prodMk (((mr n).prodMk (measurable_translatedCell_at_depth ma mu (mr n))).prodMk (mw n))
  apply conditional_window_adaptation μ F _ mark data md
  · exact fun n => sub (w n) (r n) n (nr n)
  · exact fun n => measurable_cellPoint ma mu (mr n)

end
end Takagi
