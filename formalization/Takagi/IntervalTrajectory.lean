import Takagi.BernoulliShift
import Takagi.TrajectoryNoise
import Takagi.HeightBranch
import Takagi.CompactLaws
import Mathlib.MeasureTheory.Function.Floor

/-! Construction of the actual phase, input and cut process of the
stationary interval lemma. The driving shift is ergodic for any ergodic
physical phase law. At every time the centered phase is independent of
the whole input path, including its past. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure PhaseCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Canonical real representative in the half-open interval [0,1). -/
def unitRep (z : PhaseCircle) := Int.fract (phaseLift z)

theorem unitRep_spec (z : PhaseCircle) : unitRep z ∈ Ico (0:ℝ) 1 ∧ (unitRep z : PhaseCircle)=z :=
  ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,by simp [unitRep,(phaseLift_spec z).2]⟩

theorem unitRep_coe (x : ℝ) : unitRep (x : PhaseCircle)=Int.fract x := by
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := (1:ℝ)) ?_ ?_).mp
  · rw [(unitRep_spec _).2,AddCircle.coe_fract]
  · simpa using (unitRep_spec (x:PhaseCircle)).1
  · simp only [zero_add,mem_Ico]; exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem unitRep_preserving : MeasurePreserving unitRep volume (volume.restrict (Ico (0:ℝ) 1)) := by
  have m : Measurable unitRep := measurable_fract.comp measurePreserving_phaseLift.measurable
  refine ⟨m,?_⟩
  have h := UnitAddCircle.measurePreserving_mk (0:ℝ)
  rw [← h.map_eq,Measure.map_map m h.measurable]
  have same : unitRep ∘ ((↑) : ℝ → PhaseCircle) =ᵐ[volume.restrict (Ioc 0 (0+1))] id := by
    rw [zero_add,←restrict_Ico_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with x hx
    exact (unitRep_coe x).trans (Int.fract_eq_self.2 hx)
  rw [Measure.map_congr same,Measure.map_id,zero_add,restrict_Ico_eq_restrict_Ioc]

abbrev IntervalSource := PhaseSpace × PhaseSpace

def pathLaw : Measure PhaseSpace := Measure.infinitePi (fun _ : ℤ => (volume : Measure PhaseCircle))
instance : IsProbabilityMeasure pathLaw := by unfold pathLaw; infer_instance

def intervalSourceLaw (μ : Measure PhaseSpace) : Measure IntervalSource := μ.prod pathLaw

def intervalShift : IntervalSource → IntervalSource := Prod.map phaseShift pathShift

theorem intervalShift_ergodic {μ : Measure PhaseSpace} [IsProbabilityMeasure μ] (erg : Ergodic phaseShift μ) :
    Ergodic intervalShift (intervalSourceLaw μ) := ergodic_prod_iid_shift erg (volume : Measure PhaseCircle)

def timeInput (j : ℤ) (z : IntervalSource) := unitRep (z.2 j)
def timePhase (b : ℝ) (j : ℤ) (z : IntervalSource) : PhaseSpace :=
  (fun k => z.1 (k+j))-translationOrbit b (timeInput j z)
def timeCut (b : ℝ) (j : ℤ) (z : IntervalSource) := Int.fract (timeInput (j+1) z-b*timeInput j z)
def timeDigit (b : ℝ) (j : ℤ) (z : IntervalSource) := ⌊b*timeInput j z+timeCut b j z⌋
def timeOffset (b : ℝ) (j : ℤ) (z : IntervalSource) := (timeDigit b j z : ℝ)-timeCut b j z
def timePiece (b : ℝ) (j : ℤ) (z : IntervalSource) := ⌊2*(unitRep (timePhase b j z 0)+timeInput j z)⌋

theorem timeInput_measurable (j : ℤ) : Measurable (timeInput j) :=
  unitRep_preserving.measurable.comp ((measurable_pi_apply _).comp measurable_snd)

theorem timePhase_measurable (b : ℝ) (j : ℤ) : Measurable (timePhase b j) := by
  have ct : Continuous (translationOrbit b) := continuous_pi fun k =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  exact (measurable_pi_lambda _ fun k => (measurable_pi_apply (k+j)).comp measurable_fst).sub
    (ct.measurable.comp (timeInput_measurable j))

theorem timeCut_measurable (b : ℝ) (j : ℤ) : Measurable (timeCut b j) :=
  measurable_fract.comp ((timeInput_measurable _).sub (measurable_const.mul (timeInput_measurable _)))

theorem timeDigit_measurable (b : ℝ) (j : ℤ) : Measurable (timeDigit b j) :=
  Int.measurable_floor.comp ((measurable_const.mul (timeInput_measurable _)).add (timeCut_measurable _ _))

theorem timePiece_measurable (b : ℝ) (j : ℤ) : Measurable (timePiece b j) :=
  Int.measurable_floor.comp (measurable_const.mul
    ((unitRep_preserving.measurable.comp ((measurable_pi_apply 0).comp (timePhase_measurable b j))).add (timeInput_measurable j)))

/-- The branch label takes only finitely many values. -/
theorem timeLabel_bounds {b : ℝ} (hb : 1<b) (j : ℤ) (z : IntervalSource) :
    0≤timeDigit b j z ∧ timeDigit b j z≤⌈b⌉ ∧ 0≤timePiece b j z ∧ timePiece b j z<4 := by
  have hx := (unitRep_spec (z.2 j)).1
  have hv := (unitRep_spec (timePhase b j z 0)).1
  change 0 ≤ timeInput j z ∧ timeInput j z < 1 at hx
  have ha : 0≤timeCut b j z ∧ timeCut b j z<1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have bound : b*timeInput j z<b := by nlinarith
  refine ⟨Int.floor_nonneg.2 (add_nonneg (mul_nonneg (zero_lt_one.trans hb).le hx.1) ha.1),?_,
    Int.floor_nonneg.2 (mul_nonneg (by norm_num) (add_nonneg hv.1 hx.1)),?_⟩
  · have l := Int.floor_le (b*timeInput j z+timeCut b j z)
    have c := Int.le_ceil b
    change ⌊_⌋≤⌈b⌉
    by_contra h
    have hh : ⌈b⌉+1≤⌊b*timeInput j z+timeCut b j z⌋ := by omega
    have H : ((⌈b⌉:ℤ):ℝ)+1≤((⌊b*timeInput j z+timeCut b j z⌋:ℤ):ℝ) := by exact_mod_cast hh
    linarith
  · apply Int.floor_lt.mpr; push_cast
    linarith [hv.2]

/-- The digit/cut expressions give the affine input and phase updates
pointwise, including at the endpoints of the half-open coding cells. -/
theorem time_branch {b : ℝ} (hb : b≠0) (j : ℤ) (z : IntervalSource) :
    timeInput (j+1) z=b*timeInput j z-timeOffset b j z ∧
    timePhase b (j+1) z=phaseShift (timePhase b j z)+translationOrbit b (timeOffset b j z) := by
  let x := timeInput j z
  let y := timeInput (j+1) z
  let k := -⌊y-b*x⌋
  have hy : 0≤y ∧ y<1 := (unitRep_spec _).1
  have e : b*x+timeCut b j z=y+(k:ℝ) := by
    change b*x+((y-b*x)-(⌊y-b*x⌋ : ℝ))=y+((-⌊y-b*x⌋ : ℤ):ℝ)
    rw [Int.cast_neg]; ring
  have digit : timeDigit b j z=k := by
    change ⌊b*x+timeCut b j z⌋=k
    rw [e,Int.floor_add_intCast,Int.floor_eq_zero_iff.2 hy,zero_add]
  have off : timeOffset b j z=b*x-y := by unfold timeOffset; rw [digit]; linarith
  refine ⟨by change y=b*x-_; rw [off]; ring,?_⟩
  funext i
  change z.1 (i+(j+1))-((b^i*y:ℝ):PhaseCircle) =
    z.1 (i+1+j)-((b^(i+1)*x:ℝ):PhaseCircle)+((b^i*timeOffset b j z:ℝ):PhaseCircle)
  rw [show i+1+j=i+(j+1) by ring,off,zpow_add_one₀ hb,show b^i*(b*x-y)=b^i*b*x-b^i*y by ring,
    AddCircle.coe_sub]; abel

theorem timePhase_translates (b : ℝ) (j : ℤ) (z : IntervalSource) :
    timePhase b j (intervalShift z)=timePhase b (j+1) z := by
  funext k
  change z.1 (k+j+1)-_=z.1 (k+(j+1))-_
  rw [add_assoc]; rfl

private theorem phaseReindex_preserving {μ : Measure PhaseSpace}
    (h : MeasurePreserving phaseShift μ μ) (j : ℤ) :
    MeasurePreserving (fun w : PhaseSpace => fun i => w (i+j)) μ μ := by
  have pos (n : ℕ) : MeasurePreserving (fun w : PhaseSpace => fun i => w (i+(n:ℤ))) μ μ := by
    have eq : phaseShift^[n]=(fun w : PhaseSpace => fun i => w (i+(n:ℤ))) := by
      funext w i; exact pathShift_iterate w n i
    rw [←eq]; exact h.iterate n
  cases j with
  | ofNat n => exact pos n
  | negSucc n =>
    let f (w : PhaseSpace) (i : ℤ) := w (i+Int.negSucc n)
    have mf : Measurable f := measurable_pi_lambda _ fun i => measurable_pi_apply _
    refine ⟨mf,?_⟩
    have p := pos (n+1)
    rw [←p.map_eq,Measure.map_map mf p.measurable]
    change Measure.map (f ∘ (fun w : PhaseSpace => fun i => w (i+((n+1:ℕ):ℤ)))) μ=_
    have id : (f ∘ (fun w : PhaseSpace => fun i => w (i+((n+1:ℕ):ℤ))))=id := by
      funext w i; change w (i+Int.negSucc n+_)=w i; congr 1; omega
    rw [id,Measure.map_id,p.map_eq]

/-- Independence of the present phase from the full driving path. -/
theorem timePhase_path_law {μ : Measure PhaseSpace} [IsProbabilityMeasure μ] (b : ℝ)
    (shift : MeasurePreserving phaseShift μ μ)
    (inv : ∀ d : ℝ, MeasurePreserving (fun U : PhaseSpace => U+translationOrbit b d) μ μ)
    (j : ℤ) : MeasurePreserving (fun z : IntervalSource => (timePhase b j z,z.2))
      (intervalSourceLaw μ) (μ.prod pathLaw) := by
  let f (w U : PhaseSpace) := timePhase b j (U,w)
  have mf : Measurable (Function.uncurry f) := (timePhase_measurable b j).comp measurable_swap
  have one (w : PhaseSpace) : Measure.map (f w) μ=μ := by
    let x := unitRep (w j)
    have G := (inv (-x)).comp (phaseReindex_preserving shift j)
    simpa only [f,timePhase,timeInput,x,map_neg,sub_eq_add_neg,Function.comp_def] using G.map_eq
  have shear := (MeasurePreserving.id pathLaw).skew_product (μc := μ) (μd := μ) mf (Eventually.of_forall one)
  exact Measure.measurePreserving_swap.comp (shear.comp Measure.measurePreserving_swap)

def futureDrivers (b : ℝ) (l : ℤ) (w : PhaseSpace) : ℕ → PhaseCircle :=
  innovationPath (fun z => ((b*unitRep z : ℝ):PhaseCircle)) (fun k => w (l+k))

theorem futureDrivers_law (b : ℝ) (l : ℤ) : MeasurePreserving (futureDrivers b l) pathLaw
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure PhaseCircle))) := by
  have inj : Injective (fun n : ℕ => l+(n:ℤ)) := fun i j h => Int.ofNat_inj.mp (add_left_cancel h)
  apply innovation_path_law (fun n (w : PhaseSpace) => w (l+n))
    (fun n => iid_coordinate volume (l+n)) ((iid_coordinates_independent (I := ℤ) volume).precomp inj)
  exact (AddCircle.continuous_mk' 1).measurable.comp (measurable_const.mul unitRep_preserving.measurable)

/-- The finite-past conditioning starts with precisely this product law.
The initial entry is the starting input and every later entry is a cut. -/
theorem phase_input_future_cuts {b : ℝ} (μ : ProbabilityMeasure PhaseSpace)
    (hμ : μ ∈ stationaryLaws b) (j l : ℤ) :
    MeasurePreserving (fun z : IntervalSource => (timePhase b j z,futureDrivers b l z.2))
      (intervalSourceLaw (μ : Measure PhaseSpace))
      ((μ : Measure PhaseSpace).prod (Measure.infinitePi (fun _ : ℕ => (volume : Measure PhaseCircle)))) := by
  have all := timePhase_path_law b hμ.1 (fun d => hμ.2
    ⟨translationOrbit b d,(translationOrbit b).range.le_topologicalClosure ⟨d,rfl⟩⟩) j
  exact ((MeasurePreserving.id (μ : Measure PhaseSpace)).prod (futureDrivers_law b l)).comp all

theorem futureDrivers_cut (b : ℝ) (l : ℤ) (z : IntervalSource) (n : ℕ) :
    unitRep (futureDrivers b l z.2 (n+1))=timeCut b (l+n) z := by
  have eq : futureDrivers b l z.2 (n+1)=((timeInput (l+n+1) z-b*timeInput (l+n) z:ℝ):PhaseCircle) := by
    simp only [futureDrivers,innovationPath,Nat.cast_succ,←add_assoc,AddCircle.coe_sub,timeInput,(unitRep_spec _).2]
  rw [eq,unitRep_coe]; rfl

end Takagi
