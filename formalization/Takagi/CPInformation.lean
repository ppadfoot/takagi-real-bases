import Takagi.ConditionalCP
import Takagi.ErgodicAverages

/-! Dyadic information in a stationary CP-distribution. Entropies here
use natural logarithms. Dividing by log 2 converts them to bits. -/
noncomputable section
namespace Takagi
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Information of the partition atom containing the sampled point. -/
def cellInformation {X J : Type*} [MeasurableSpace X] (label : X → J) (p : ProbabilityMeasure X × X) : ℝ :=
  -Real.log (p.1.val (label ⁻¹' {label p.2})).toReal

private theorem finite_information {X J : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (label : X → J) (ml : Measurable label) (P : Measure (ProbabilityMeasure X × X))
    [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    Measurable (cellInformation label) ∧ Integrable (cellInformation label) P := by
  classical
  let D (j : J) := label ⁻¹' {j}
  have md j : MeasurableSet (D j) := ml (measurableSet_singleton j)
  let c (j : J) (η : ProbabilityMeasure X) := -Real.log (η.val (D j)).toReal
  have mc j : Measurable (c j) := (Real.measurable_log.comp
    (ENNReal.measurable_toReal.comp (resampleLaw.measurable_coe (md j)))).neg
  let F (j : J) (p : ProbabilityMeasure X × X) := if p.2 ∈ D j then c j p.1 else 0
  have mf j : Measurable (F j) := (mc j).comp measurable_fst |>.piecewise (measurable_snd (md j)) measurable_const
  have eqF : cellInformation label = fun p => ∑ j, F j p := by
    funext p; simp [F,D,c,cellInformation]
  rw [eqF]
  refine ⟨Finset.measurable_sum _ fun j _ => mf j,integrable_finset_sum _ (fun j _ => ?_)⟩
  rw [ad.disintegrate]
  apply (Measure.integrable_compProd_iff (mf j).aestronglyMeasurable).2
  have eq (η : ProbabilityMeasure X) : (fun y => F j (η,y)) = (D j).indicator (fun _ => c j η) := by rfl
  constructor
  · exact Eventually.of_forall fun η => (eq η) ▸ (integrable_const _).indicator (md j)
  have val (η : ProbabilityMeasure X) : (∫ y, ‖F j (η,y)‖ ∂resampleLaw η) =
      (η.val (D j)).toReal * ‖c j η‖ := by
    change (∫ y, ‖(D j).indicator (fun _ => c j η) y‖ ∂η.val) = _
    simp only [norm_indicator_eq_indicator_norm,integral_indicator (md j),setIntegral_const,
      Measure.real,smul_eq_mul]
  simp_rw [val]
  have pc η : 0 ≤ c j η := neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) (prob_le_one (μ := η.val))))
  apply (integrable_const (1:ℝ)).mono' (((ENNReal.measurable_toReal.comp
    (resampleLaw.measurable_coe (md j))).mul (mc j).norm).aestronglyMeasurable)
  apply Eventually.of_forall; intro η
  let r := (η.val (D j)).toReal
  have hr : 0≤r := ENNReal.toReal_nonneg
  change ‖r*‖c j η‖‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr (norm_nonneg _)),Real.norm_eq_abs,abs_of_nonneg (pc η)]
  change r * -Real.log r ≤ 1
  by_cases h : r=0
  · simp [h]
  · have := mul_le_mul_of_nonneg_left (neg_le_neg (Real.neg_inv_le_log hr)) hr
    simpa [mul_inv_cancel₀ h] using this

private theorem measurable_child (d : ℕ) : Measurable (childPoint (d := d)) :=
  measurable_pi_lambda _ fun i => (measurable_fract.comp
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i)))).subtype_mk

/-- The extra symbol includes the right face of the closed cube. -/
private def digit {d : ℕ} (x : ObservationCube d) (i : Fin d) : Fin 3 :=
  ⟨(childIndex x i).toNat % 3, Nat.mod_lt _ (by decide)⟩

private theorem digit_val {d : ℕ} (x : ObservationCube d) (i : Fin d) :
    (digit x i).val = (childIndex x i).toNat := by
  have le : childIndex x i < 3 := Int.floor_lt.2 (by push_cast; linarith [(x i).2.2])
  exact Nat.mod_eq_of_lt (by omega)

private theorem digit_eq {d : ℕ} {x y : ObservationCube d} :
    digit x = digit y ↔ childIndex x = childIndex y := by
  have nn (v : ObservationCube d) (i : Fin d) : 0 ≤ childIndex v i :=
    Int.floor_nonneg.2 (mul_nonneg (by norm_num) (v i).2.1)
  constructor
  · intro h; funext i
    have he := congrArg Fin.val (congrFun h i)
    rw [digit_val,digit_val] at he
    have := nn x i
    have := nn y i
    omega
  · intro h; funext i; apply Fin.ext; rw [digit_val,digit_val,h]

private theorem measurable_digit (d : ℕ) : Measurable (digit (d := d)) := by
  apply measurable_pi_lambda; intro i
  exact (measurable_of_countable (f := fun z : ℤ => (⟨z.toNat % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3))).comp (Int.measurable_floor.comp
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i))))

/-- Successive dyadic subdivision labels of the normalized point. -/
def dyadicWord {d : ℕ} (n : ℕ) (x : ObservationCube d) (i : Fin n) :=
  digit ((childPoint^[i.val]) x)

theorem measurable_dyadicWord (d n : ℕ) : Measurable (dyadicWord (d := d) n) :=
  measurable_pi_lambda _ fun i => (measurable_digit d).comp ((measurable_child d).iterate i.val)

private theorem word_succ {d : ℕ} (n : ℕ) (x : ObservationCube d) :
    dyadicWord (n+1) ⁻¹' {dyadicWord (n+1) x} =
    childPoint ⁻¹' (dyadicWord n ⁻¹' {dyadicWord n (childPoint x)}) ∩ childIndex ⁻¹' {childIndex x} := by
  ext y; change (dyadicWord (n+1) y = dyadicWord (n+1) x) ↔ _ ∧ _
  constructor
  · intro h
    refine ⟨funext (fun i => ?_),digit_eq.mp (congrFun h 0)⟩
    exact congrFun h i.succ
  · rintro ⟨h,hh⟩
    apply funext; intro i
    refine Fin.cases (digit_eq.mpr hh) (fun j => ?_) i
    exact congrFun h j

private theorem word_one {d : ℕ} (x : ObservationCube d) :
    dyadicWord 1 ⁻¹' {dyadicWord 1 x} = childIndex ⁻¹' {childIndex x} := by
  ext y
  change _ = _ ↔ childIndex y = childIndex x
  exact ⟨fun h => digit_eq.mp (congrFun h 0),fun h => funext (fun i => by
    have := (Fin.fin_one_eq_zero i); subst i; exact digit_eq.mpr h)⟩

/-- The integer address of the depth-n dyadic cell of a point in the cube. -/
def cubeAddress {d : ℕ} (n : ℕ) (x : ObservationCube d) (i : Fin d) : ℤ :=
  ⌊(2:ℝ)^n * (x i:ℝ)⌋

private theorem address_step {d : ℕ} (n : ℕ) (x : ObservationCube d) (i : Fin d) :
    cubeAddress (n+1) x i = cubeAddress n (childPoint x) i + (2:ℤ)^n * childIndex x i := by
  let r := 2*(x i:ℝ)
  have he : (2:ℝ)^(n+1)*(x i:ℝ) = (2:ℝ)^n * Int.fract r + ((2:ℤ)^n*⌊r⌋ : ℤ) := by
    push_cast; rw [←mul_add,Int.fract_add_floor,pow_succ]; dsimp [r]; ring
  change ⌊(2:ℝ)^(n+1)*(x i:ℝ)⌋ = _
  rw [he,Int.floor_add_intCast]; rfl

private theorem address_tail {d : ℕ} (n : ℕ) (x : ObservationCube d) (i : Fin d) :
    0 ≤ cubeAddress n (childPoint x) i ∧ cubeAddress n (childPoint x) i < (2:ℤ)^n := by
  constructor
  · exact Int.floor_nonneg.2 (mul_nonneg (by positivity) (childPoint x i).2.1)
  · apply Int.floor_lt.2
    push_cast
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (2*(x i:ℝ))) (show (0:ℝ)<2^n by positivity)

private theorem address_digits {d : ℕ} (n : ℕ) (x y : ObservationCube d) :
    cubeAddress (n+1) x = cubeAddress (n+1) y ↔
       cubeAddress n (childPoint x) = cubeAddress n (childPoint y) ∧ childIndex x = childIndex y := by
  have quotient (v : ObservationCube d) i : cubeAddress (n+1) v i / (2:ℤ)^n = childIndex v i := by
    rw [address_step,Int.add_mul_ediv_left _ _ (by positivity : (2:ℤ)^n ≠ 0),
      Int.ediv_eq_zero_of_lt (address_tail n v i).1 (address_tail n v i).2,zero_add]
  constructor
  · intro h
    have same : childIndex x = childIndex y := funext (fun i => by rw [←quotient x i,←quotient y i,h])
    refine ⟨funext (fun i => ?_),same⟩
    have hi := congrFun h i
    rw [address_step,address_step,same] at hi
    exact add_right_cancel hi
  · rintro ⟨h,g⟩; funext i; rw [address_step,address_step,h,g]

/-- At each positive depth the word cells are precisely the usual
coordinatewise half-open dyadic grid cells, also at endpoints. -/
theorem dyadicWord_cell_eq_grid {d : ℕ} (n : ℕ) (x : ObservationCube d) :
    dyadicWord (n+1) ⁻¹' {dyadicWord (n+1) x} = cubeAddress (n+1) ⁻¹' {cubeAddress (n+1) x} := by
  induction n generalizing x with
  | zero =>
    rw [word_one]; have e : cubeAddress (d := d) 1 = childIndex := by funext p i; simp [cubeAddress,childIndex]
    rw [e]
  | succ n ih =>
    rw [word_succ,ih]
    ext y
    exact (address_digits (n+1) y x).symm

/-- Entropy of the actual depth-n dyadic subdivision of the cube. -/
def dyadicEntropy {d : ℕ} (n : ℕ) (η : ProbabilityMeasure (ObservationCube d)) : ℝ :=
  ∫ x, cellInformation (dyadicWord n) (η,x) ∂η.val

/-- The selected atom of a countable observation partition has positive mass. -/
theorem observed_cell_ne_zero {X J : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (label : X → J) (ml : Measurable label) {P : Measure (ProbabilityMeasure X × X)}
    [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    ∀ᵐ p ∂P, p.1.val (label ⁻¹' {label p.2}) ≠ 0 := by
  have all : ∀ᵐ p ∂P, ∀ j : J, p.2 ∈ label ⁻¹' {j} → 0 < p.1.val (label ⁻¹' {j}) := by
    rw [ae_all_iff]; intro j
    exact (ad.positive_cells (fun _ => label ⁻¹' {j}) (fun _ => ml (measurableSet_singleton j))).mono
      (fun p hp => hp 0)
  exact all.mono fun p hp => (hp (label p.2) rfl).ne'

private theorem step_information {d : ℕ} {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}
    [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) (n : ℕ) :
    ∀ᵐ p ∂P, cellInformation (dyadicWord (n+1)) p =
      cellInformation (dyadicWord 1) p + cellInformation (dyadicWord n) (dyadicMagnify p) := by
  filter_upwards [observed_cell_ne_zero _ (measurable_dyadicWord d 1) ad,
    observed_cell_ne_zero _ (measurable_dyadicWord d (n+1)) ad] with p hc hn
  rw [word_one] at hc
  let D := childIndex ⁻¹' {childIndex p.2}
  let E := dyadicWord n ⁻¹' {dyadicWord n (childPoint p.2)}
  let F := dyadicWord (n+1) ⁻¹' {dyadicWord (n+1) p.2}
  have me : MeasurableSet E := measurable_dyadicWord d n (measurableSet_singleton _)
  have Dpos : (p.1.val D).toReal ≠ 0 := (ENNReal.toReal_pos hc (measure_ne_top _ _)).ne'
  have Fpos : (p.1.val F).toReal ≠ 0 := (ENNReal.toReal_pos hn (measure_ne_top _ _)).ne'
  have mass : (dyadicMagnify p).1.val E = (p.1.val D)⁻¹ * p.1.val F := by
    simp only [dyadicMagnify,dif_neg hc,Measure.coe_smul,Pi.smul_apply,smul_eq_mul]
    rw [Measure.map_apply (measurable_child d) me,Measure.restrict_apply ((measurable_child d) me)]
    rw [show F = childPoint ⁻¹' E ∩ D from word_succ n p.2]
  change -Real.log (p.1.val F).toReal =
    -Real.log (p.1.val (dyadicWord 1 ⁻¹' {dyadicWord 1 p.2})).toReal - Real.log ((dyadicMagnify p).1.val E).toReal
  rw [word_one,mass,ENNReal.toReal_mul,ENNReal.toReal_inv,Real.log_mul (inv_ne_zero Dpos) Fpos,Real.log_inv]
  change -Real.log (p.1.val F).toReal = -Real.log (p.1.val D).toReal - (-Real.log (p.1.val D).toReal + _)
  ring

private theorem information_orbit {d : ℕ} {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}
    (cp : DyadicCP P) (n : ℕ) : ∀ᵐ p ∂P, cellInformation (dyadicWord n) p =
      birkhoffSum dyadicMagnify (cellInformation (dyadicWord 1)) n p := by
  letI := cp.1
  induction n with
  | zero =>
    apply Eventually.of_forall; intro p
    have e : dyadicWord 0 ⁻¹' {dyadicWord 0 p.2} = univ := eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
    simp [cellInformation,e,birkhoffSum_zero]
  | succ n ih =>
    filter_upwards [step_information cp.2.1 n,cp.2.2.quasiMeasurePreserving.ae ih] with p hp hi
    rw [hp,birkhoffSum_succ',hi]

private theorem mean_entropy {d : ℕ} {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}
    [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) (n : ℕ) :
    (∫ p, cellInformation (dyadicWord n) p ∂P) = ∫ η, dyadicEntropy n η ∂P.fst := by
  have it := (finite_information _ (measurable_dyadicWord d n) P ad).2
  have it' := ad.disintegrate ▸ it
  calc
    _ = ∫ p, cellInformation (dyadicWord n) p ∂P.fst ⊗ₘ resampleLaw :=
      congrArg (fun m => ∫ p, cellInformation (dyadicWord n) p ∂m) ad.disintegrate
    _ = _ := Measure.integral_compProd it'

theorem adapted_one_step_information {d : ℕ} {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}
    [IsProbabilityMeasure P] (ad : AdaptedPairLaw P) :
    Measurable (cellInformation (dyadicWord (d := d) 1)) ∧ Integrable (cellInformation (dyadicWord 1)) P ∧
    (∫ p, cellInformation (dyadicWord 1) p ∂P) = ∫ η, dyadicEntropy 1 η ∂P.fst :=
  ⟨(finite_information _ (measurable_dyadicWord d 1) P ad).1,
   (finite_information _ (measurable_dyadicWord d 1) P ad).2,mean_entropy ad 1⟩

/-- In every dyadic CP law the expected depth-n cell entropy is exactly
n times the expected one-step entropy, including for nonergodic laws. -/
theorem cp_mean_dyadic_entropy {d : ℕ} {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}
    (cp : DyadicCP P) (n : ℕ) :
    (∫ η, dyadicEntropy n η ∂P.fst) = n * ∫ η, dyadicEntropy 1 η ∂P.fst := by
  letI := cp.1
  have pres := cp.2.2
  let I := cellInformation (dyadicWord (d := d) 1)
  have int : Integrable I P := (finite_information _ (measurable_dyadicWord d 1) P cp.2.1).2
  have inv (k : ℕ) := pres.iterate k
  rw [←mean_entropy cp.2.1 n,←mean_entropy cp.2.1 1,integral_congr_ae (information_orbit cp n)]
  unfold birkhoffSum
  have ik (k : ℕ) : Integrable (fun p => I ((dyadicMagnify^[k]) p)) P := ((inv k).integrable_comp int.aestronglyMeasurable).2 int
  change (∫ p, ∑ k ∈ Finset.range n, I ((dyadicMagnify^[k]) p) ∂P) = _
  rw [integral_finset_sum _ (fun k _ => ik k)]
  have same (k : ℕ) : (∫ p, I ((dyadicMagnify^[k]) p) ∂P) = ∫ p, I p ∂P := by
    rw [←integral_map (inv k).measurable.aemeasurable ((finite_information _ (measurable_dyadicWord d 1) P cp.2.1).1.aestronglyMeasurable), (inv k).map_eq]
  change (∑ k ∈ Finset.range n, ∫ p, I ((dyadicMagnify^[k]) p) ∂P) = _
  simp only [same,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; rfl

/-- At almost every pair of an ergodic CP law the information per dyadic
subdivision tends to the expected one-step entropy. -/
theorem ergodic_cp_dyadic_information_rate {d : ℕ}
    {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}
    (cp : DyadicCP P) (erg : Ergodic dyadicMagnify P) :
    ∀ᵐ p ∂P, Tendsto (fun n : ℕ => cellInformation (dyadicWord n) p / n) atTop
      (𝓝 (∫ η, dyadicEntropy 1 η ∂P.fst)) := by
  letI := cp.1
  obtain ⟨ms,it⟩ := finite_information _ (measurable_dyadicWord d 1) P cp.2.1
  rw [←mean_entropy cp.2.1 1]
  filter_upwards [ergodic_timeMean erg ms it,ae_all_iff.2 (information_orbit cp)] with p hp eq
  exact hp.congr (fun n => (congrArg (fun r : ℝ => r/n) (eq n)).symm)

end Takagi
