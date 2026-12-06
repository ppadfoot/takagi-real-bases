import Takagi.PhaseMarginals
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic

/-! The uniform input at the beginning of a finite past is independent of
the entire sequence of subsequent random cuts. The triangular change of
coordinates is proved directly for product probability, including the
infinite future. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure PhaseCircle) := ⟨UnitAddCircle.measure_univ⟩

section IndependentInputs
variable {I E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

/-- Every input coordinate has the specified probability law. -/
theorem iid_coordinate (i : I) : MeasurePreserving (fun w : I → E => w i)
    (Measure.infinitePi (fun _ : I => ν)) ν := by
  classical
  refine ⟨measurable_pi_apply _,?_⟩
  ext A mA
  rw [Measure.map_apply (measurable_pi_apply _) mA]
  have eq : (fun w : I → E => w i) ⁻¹' A = Set.pi (↑({i} : Finset I)) (fun _ => A) := by
    ext w; simp
  rw [eq,Measure.infinitePi_pi _ (fun _ _ => mA)]
  simp

/-- Independence of every finite collection of coordinate observations. -/
theorem iid_coordinates_independent : iIndepFun (fun (i : I) (w : I → E) => w i)
    (Measure.infinitePi (fun _ : I => ν)) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
  intro s A mA
  have eq : (⋂ i ∈ s, (fun w : I → E => w i) ⁻¹' A i)=Set.pi (s : Set I) A := by
    ext w; simp [Set.mem_pi]
  rw [eq,Measure.infinitePi_pi _ mA]
  exact Finset.prod_congr rfl fun i hi => (iid_coordinate ν i).measure_preimage (mA i hi).nullMeasurableSet |>.symm

end IndependentInputs

/-- A new independent uniform circle point remains uniform and independent
of a complete observed history after subtracting a measurable function of it. -/
theorem uniform_innovation {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → H} {y : Ω → PhaseCircle}
    (mp : Measurable p) (hy : MeasurePreserving y μ volume) (ind : IndepFun p y μ)
    (g : H → PhaseCircle) (mg : Measurable g) :
    MeasurePreserving (fun w => (p w,y w-g (p w))) μ ((μ.map p).prod volume) := by
  have joint := (indepFun_iff_map_prod_eq_prod_map_map mp.aemeasurable hy.measurable.aemeasurable).1 ind
  rw [hy.map_eq] at joint
  have hp : MeasurePreserving (fun w => (p w,y w)) μ ((μ.map p).prod volume) :=
    ⟨mp.prodMk hy.measurable,joint⟩
  have shear := (MeasurePreserving.id (μ.map p)).skew_product
    (μc := (volume : Measure PhaseCircle)) (μd := (volume : Measure PhaseCircle))
    (g := fun h (z : PhaseCircle) => z-g h) (measurable_snd.sub (mg.comp measurable_fst))
    (Eventually.of_forall fun h => by simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure PhaseCircle) (-g h)).map_eq)
  exact shear.comp hp

/-- The first coordinate is the initial point. Later coordinates record
the cut leading from one input point to the next. -/
noncomputable def innovationPath (g : PhaseCircle → PhaseCircle) (x : ℕ → PhaseCircle) : ℕ → PhaseCircle
  | 0 => x 0
  | n+1 => x (n+1)-g (x n)

private theorem measurable_innovation (g : PhaseCircle → PhaseCircle) (mg : Measurable g) :
    Measurable (innovationPath g) := by
  apply measurable_pi_lambda; intro n
  cases n with
  | zero => exact measurable_pi_apply 0
  | succ n => exact (measurable_pi_apply _).sub (mg.comp (measurable_pi_apply _))

private theorem innovation_prefix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : ℕ → Ω → PhaseCircle) (hx : ∀ i, MeasurePreserving (x i) μ volume)
    (ind : iIndepFun x μ) (g : PhaseCircle → PhaseCircle) (mg : Measurable g)
    (A : ℕ → Set PhaseCircle) (mA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    μ {w | ∀ i < n, innovationPath g (fun j => x j w) i ∈ A i} =
      ∏ i ∈ Finset.range n, volume (A i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,←ih]
    by_cases hn : n=0
    · subst n
      simpa [innovationPath,Nat.lt_one_iff] using (hx 0).measure_preimage (mA 0).nullMeasurableSet
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    let s := Finset.range (k+1)
    let p (w : Ω) (i : s) := x i w
    have mp : Measurable p := measurable_pi_lambda _ fun i => (hx i).measurable
    have hk : k ∈ s := Finset.mem_range.2 (by omega)
    have dis : Disjoint s {k+1} := Finset.disjoint_singleton_right.2 (by simp [s])
    have single := ind.indepFun_finset s {k+1} dis (fun i => (hx i).measurable)
    have io : IndepFun p (x (k+1)) μ := single.comp measurable_id
      (measurable_pi_apply (⟨k+1,Finset.mem_singleton_self _⟩ : ↥({k+1}:Finset ℕ)))
    let G (h : s → PhaseCircle) := g (h ⟨k,hk⟩)
    have joint := uniform_innovation mp (hx _) io G (mg.comp (measurable_pi_apply _))
    let extend (h : s → PhaseCircle) (i : ℕ) := if hi : i ∈ s then h ⟨i,hi⟩ else 0
    have me : Measurable extend := measurable_pi_lambda _ fun i => by
      by_cases hi : i ∈ s <;> simp only [extend,hi,dif_pos,dif_neg,not_false_eq_true]
      · exact measurable_pi_apply _
      · exact measurable_const
    let B := {h : s → PhaseCircle | ∀ i < k+1, innovationPath g (extend h) i ∈ A i}
    have mB : MeasurableSet B := by
      dsimp only [B]; simp only [setOf_forall]
      apply MeasurableSet.iInter fun i => ?_
      apply MeasurableSet.iInter fun (_ : i<k+1) => ?_
      exact ((measurable_pi_apply i).comp ((measurable_innovation g mg).comp me)) (mA i)
    have same (w : Ω) (i : ℕ) (hi : i<k+1) :
        innovationPath g (extend (p w)) i=innovationPath g (fun j => x j w) i := by
      cases i with
      | zero => simp [innovationPath,extend,p,s]
      | succ i =>
        have a : i<k+1 := by omega
        simp [innovationPath,extend,p,s,a,hi]
    have pre : p ⁻¹' B = {w | ∀ i < k+1, innovationPath g (fun j => x j w) i ∈ A i} := by
      ext w
      exact forall_congr' fun i => forall_congr' fun hi => by rw [same w i hi]
    have h := joint.measure_preimage (mB.prod (mA (k+1))).nullMeasurableSet
    rw [Measure.prod_prod,Measure.map_apply mp mB,pre] at h
    convert h using 2
    ext w
    change (∀ i < k+1+1, innovationPath g (fun j => x j w) i ∈ A i) ↔
      p w ∈ B ∧ x (k+1) w-G (p w) ∈ A (k+1)
    rw [←show w ∈ p ⁻¹' B ↔ p w ∈ B from Iff.rfl,pre]
    exact Nat.forall_lt_succ_right

/-- Joint law of the initial input and *all* future cuts, for an arbitrary
measurable circle-valued displacement. -/
theorem innovation_path_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : ℕ → Ω → PhaseCircle) (hx : ∀ i, MeasurePreserving (x i) μ volume)
    (ind : iIndepFun x μ) (g : PhaseCircle → PhaseCircle) (mg : Measurable g) :
    MeasurePreserving (fun w => innovationPath g (fun j => x j w)) μ
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure PhaseCircle))) := by
  classical
  have mf : Measurable (fun w => innovationPath g (fun j => x j w)) :=
    (measurable_innovation g mg).comp (measurable_pi_lambda _ fun i => (hx i).measurable)
  refine ⟨mf,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  let A (i : ℕ) := if i ∈ s then t i else univ
  have mA (i : ℕ) : MeasurableSet (A i) := by by_cases h : i ∈ s <;> simp [A,h,ht]
  let n := s.sup id + 1
  have contains : s ⊆ Finset.range n := fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [Measure.map_apply mf (.pi s.countable_toSet ht)]
  have ev : (fun w => innovationPath g (fun j => x j w)) ⁻¹' Set.pi (s : Set ℕ) t =
      {w | ∀ i < n, innovationPath g (fun j => x j w) i ∈ A i} := by
    ext w
    constructor
    · intro h i _
      by_cases hi : i ∈ s
      · simpa only [A,if_pos hi] using h i hi
      · simp [A,hi]
    · intro h i hi
      have hi' : i ∈ s := hi
      simpa only [A,if_pos hi'] using h i (Finset.mem_range.1 (contains hi))
  rw [ev,innovation_prefix x hx ind g mg A mA n,←Finset.prod_subset contains]
  · exact Finset.prod_congr rfl fun i hi => by simp [A,hi]
  · intro i _ hi
    simp [A,hi]

end Takagi
