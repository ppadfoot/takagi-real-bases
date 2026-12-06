import Takagi.CPInformation
import Takagi.RecurrentScales
import Takagi.GeometricDimension

/-! Exact dimensionality for ordinary balls in an ergodic, boundary-free
dyadic CP-distribution. Good returns give a uniform inner ball in the
observed dyadic cell, and all cells have a uniform outer ball. -/
noncomputable section
namespace Takagi
open Set MeasureTheory ProbabilityTheory Filter Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private abbrev halfScale (n : ℕ) : ℝ := ((2:ℝ)⁻¹)^n

private theorem scale_cancel (n : ℕ) : (2:ℝ)^n * halfScale n = 1 := by
  rw [←mul_pow]; norm_num

private theorem grid_outer {d : ℕ} (x : ObservationCube d) (n : ℕ) :
    cubeAddress n ⁻¹' {cubeAddress n x} ⊆ closedBall x (halfScale n) := by
  intro y h
  apply (dist_pi_le_iff (by positivity)).2; intro i
  have eq := congrFun (show cubeAddress n y=cubeAddress n x from h) i
  let a := (2:ℝ)^n
  have e : (⌊a*(y i:ℝ)⌋:ℤ) = ⌊a*(x i:ℝ)⌋ := eq
  have zy := Int.floor_le (a*(y i:ℝ))
  have zx := Int.floor_le (a*(x i:ℝ))
  have uy := Int.lt_floor_add_one (a*(y i:ℝ))
  have ux := Int.lt_floor_add_one (a*(x i:ℝ))
  rw [e] at zy uy
  change |(y i:ℝ)-(x i:ℝ)| ≤ halfScale n
  apply abs_le.2
  have ap : 0<a := by dsimp [a]; positivity
  have an : a * halfScale n=1 := scale_cancel n
  constructor <;> apply (mul_le_mul_left ap).1 <;> rw [mul_sub] <;> nlinarith

private theorem point_of_iterate {d : ℕ} (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d)
    (n : ℕ) (i : Fin d) : (((dyadicMagnify^[n+1]) p).2 i:ℝ) =
      Int.fract ((2:ℝ)^(n+1)*(p.2 i:ℝ)) := by
  induction n with
  | zero => simp [dyadicMagnify,childPoint]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Int.fract (2*(((dyadicMagnify^[n+1]) p).2 i:ℝ)) = _
    rw [ih]
    let r := (2:ℝ)^(n+1)*(p.2 i:ℝ)
    have e : (2:ℝ)^((n+1)+1)*(p.2 i:ℝ) = 2*Int.fract r + ((2*⌊r⌋:ℤ):ℝ) := by
      push_cast; rw [←mul_add,Int.fract_add_floor,pow_succ]; dsimp [r]; ring
    rw [e,Int.fract_add_intCast]

private def interiorPairs (d A : ℕ) : Set (ProbabilityMeasure (ObservationCube d) × ObservationCube d) :=
  {p | ∀ i, halfScale A < (p.2 i:ℝ) ∧ (p.2 i:ℝ) < 1-halfScale A}

private theorem interiorPairs_measurable (d A : ℕ) : MeasurableSet (interiorPairs d A) := by
  unfold interiorPairs; simp only [setOf_forall]
  apply MeasurableSet.iInter; intro i
  have coord : Measurable (fun p : ProbabilityMeasure (ObservationCube d) × ObservationCube d => (p.2 i:ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)
  exact (measurableSet_lt measurable_const coord).inter (measurableSet_lt coord measurable_const)

private theorem exists_interior {d : ℕ} (P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d))
    [IsProbabilityMeasure P] (avoid : ∀ᵐ p ∂P, p.2 ∉ rationalCubeFaces d) :
    ∃ A, 0<P (interiorPairs d A) := by
  by_contra! h
  have none : ∀ᵐ p ∂P, ∀ A, p ∉ interiorPairs d A :=
    ae_all_iff.2 fun A => measure_zero_iff_ae_nmem.mp (nonpos_iff_eq_zero.1 (h A))
  obtain ⟨p,hp,bad⟩ := (avoid.and none).exists
  have seq : Tendsto halfScale atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he (i : Fin d) : 0 < (p.2 i:ℝ) ∧ (p.2 i:ℝ) < 1 := by
    have neq (q : ℚ) : (p.2 i:ℝ) ≠ q := fun H => hp (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨q,H⟩⟩)
    have z := neq 0; have o := neq 1; push_cast at z o
    exact ⟨lt_of_le_of_ne (p.2 i).2.1 z.symm,lt_of_le_of_ne (p.2 i).2.2 o⟩
  have all : ∀ᶠ n in atTop, p ∈ interiorPairs d n := by
    apply eventually_all.2; intro i
    filter_upwards [seq.eventually_lt_const (he i).1,seq.eventually_lt_const (sub_pos.2 (he i).2)] with n a b
    exact ⟨a,by linarith⟩
  obtain ⟨n,hn⟩ := all.exists; exact bad n hn

private theorem grid_inner {d A n : ℕ} (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d)
    (hn : 0<n) (good : (dyadicMagnify^[n]) p ∈ interiorPairs d A) :
    closedBall p.2 (halfScale A * halfScale n) ⊆ cubeAddress n ⁻¹' {cubeAddress n p.2} := by
  intro y hy; apply funext; intro i
  have margin := good i
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [point_of_iterate] at margin
  let a := (2:ℝ)^(m+1)
  have ap : 0<a := by dsimp [a]; positivity
  have dx := (dist_pi_le_iff (show 0≤halfScale A*halfScale (m+1) by positivity)).1 (mem_closedBall.1 hy) i
  change |(y i:ℝ)-(p.2 i:ℝ)| ≤ halfScale A * halfScale (m+1) at dx
  have limits := abs_le.1 dx
  have l := mul_le_mul_of_nonneg_left limits.1 ap.le
  have u := mul_le_mul_of_nonneg_left limits.2 ap.le
  have scale : a * (halfScale A * halfScale (m+1)) = halfScale A := by
    rw [mul_left_comm,show a * halfScale (m+1) = 1 from scale_cancel _,mul_one]
  rw [mul_neg,scale,mul_sub] at l
  rw [scale,mul_sub] at u
  change ⌊a*(y i:ℝ)⌋ = ⌊a*(p.2 i:ℝ)⌋
  apply Int.floor_eq_iff.2
  change halfScale A < Int.fract (a*(p.2 i:ℝ)) ∧ Int.fract (a*(p.2 i:ℝ)) < 1-halfScale A at margin
  have split := Int.fract_add_floor (a*(p.2 i:ℝ))
  constructor <;> linarith [margin.1,margin.2]

private theorem shifted_information_rate (I : ℕ → ℝ) {L : ℝ} (A : ℕ)
    (rate : Tendsto (fun n : ℕ => I n/n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => I (n+(A+1))/n) atTop (𝓝 L) := by
  let c := A+1
  have adj : Tendsto (fun n : ℕ => ((n+c:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have H := (tendsto_natCast_div_add_atTop (c:ℝ)).inv₀ (one_ne_zero : (1:ℝ)≠0)
    simpa [inv_div] using H
  have H := (rate.comp (tendsto_add_atTop_nat c)).mul adj
  rw [mul_one] at H
  apply H.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
  change I (n+c)/(n+c:ℕ)*(((n+c:ℕ):ℝ)/n)=I (n+c)/n
  field_simp [show ((n+c:ℕ):ℝ)≠0 by exact_mod_cast (show n+c≠0 by omega),show (n:ℝ)≠0 by exact_mod_cast hn.ne']

private theorem cell_eq_grid_pos {d n : ℕ} (x : ObservationCube d) (hn : 0<n) :
    dyadicWord n ⁻¹' {dyadicWord n x} = cubeAddress n ⁻¹' {cubeAddress n x} := by
  cases n with
  | zero => omega
  | succ n => exact dyadicWord_cell_eq_grid n x

private theorem outer_word_ball {d : ℕ} (x : ObservationCube d) (n A : ℕ) :
    dyadicWord (n+(A+1)) ⁻¹' {dyadicWord (n+(A+1)) x} ⊆ closedBall x (halfScale A * halfScale n) := by
  rw [cell_eq_grid_pos x (by omega)]
  apply (grid_outer x _).trans
  apply closedBall_subset_closedBall
  change ((2:ℝ)⁻¹)^(n+(A+1)) ≤ ((2:ℝ)⁻¹)^A * ((2:ℝ)⁻¹)^n
  rw [pow_add,pow_succ,mul_comm (2⁻¹^A)]; nlinarith [show 0≤((2:ℝ)⁻¹)^n*((2:ℝ)⁻¹)^A by positivity]

private theorem ball_dimension_at_recurrent_point {d A : ℕ} (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d)
    {k : ℕ → ℕ} (good : ∀j, (dyadicMagnify^[k j]) p ∈ interiorPairs d A)
    (kt : Tendsto k atTop atTop) (gap : Tendsto (fun j : ℕ => (k (j+1):ℝ)/(k j:ℝ)) atTop (𝓝 1))
    (pos : ∀ n : ℕ, p.1.val (dyadicWord n ⁻¹' {dyadicWord n p.2}) ≠ 0) {L : ℝ}
    (rate : Tendsto (fun n : ℕ => cellInformation (dyadicWord n) p/n) atTop (𝓝 L)) :
    Tendsto (fun r : ℝ => Real.log (p.1.val (ball p.2 r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 (L/Real.log 2)) := by
  let D (n : ℕ) := dyadicWord n ⁻¹' {dyadicWord n p.2}
  let B (n : ℕ) := closedBall p.2 (halfScale A * halfScale n)
  let I (n : ℕ) := -Real.log (p.1.val (D n)).toReal
  let U (n : ℕ) := -Real.log (p.1.val (B n)).toReal
  change Tendsto (fun n : ℕ => I n/n) atTop (𝓝 L) at rate
  have into (n : ℕ) : D (n+(A+1)) ⊆ B n := outer_word_ball p.2 n A
  have bp (n : ℕ) : 0 < p.1.val (B n) := (pos_iff_ne_zero.2 (pos _)).trans_le (measure_mono (into n))
  have log_anti {S V : Set (ObservationCube d)} (hs : 0<p.1.val S) (sv : S ⊆ V) :
      -Real.log (p.1.val V).toReal ≤ -Real.log (p.1.val S).toReal :=
    neg_le_neg (Real.log_le_log (ENNReal.toReal_pos hs.ne' (measure_ne_top _ _))
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono sv)))
  have mono : Monotone U := by
    intro i j ij
    exact log_anti (bp j) (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ij) (by positivity)))
  have upper (n : ℕ) : U n ≤ I (n+(A+1)) := log_anti (pos_iff_ne_zero.2 (pos _)) (into n)
  have lower (j : ℕ) (nz : 0<k j) : I (k j) ≤ U (k j) := by
    apply log_anti (bp _)
    change B (k j) ⊆ dyadicWord (k j) ⁻¹' {dyadicWord (k j) p.2}
    rw [cell_eq_grid_pos p.2 nz]
    exact grid_inner p nz (good j)
  have sel : Tendsto (fun j : ℕ => U (k j)/(k j:ℝ)) atTop (𝓝 L) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (rate.comp kt) ((shifted_information_rate I A rate).comp kt)
    · filter_upwards [kt.eventually (eventually_gt_atTop 0)] with j hj
      exact div_le_div_of_nonneg_right (lower j hj) (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun j => div_le_div_of_nonneg_right (upper _) (Nat.cast_nonneg _)
  have all := interpolate_return_rate kt gap U mono sel
  have ans := dimension_of_geometric_rate p.1.val p.2 (show 0<halfScale A by positivity)
    (show (0:ℝ)<2⁻¹ by norm_num) (show (2:ℝ)⁻¹<1 by norm_num) bp all
  simpa only [Real.log_inv,neg_neg] using ans

private theorem cp_ball_rate_joint {d : ℕ}
    {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}
    (cp : DyadicCP P) (erg : Ergodic dyadicMagnify P) (faces : ∀ᵐ p ∂P, p.2 ∉ rationalCubeFaces d) :
    ∀ᵐ p ∂P, Tendsto (fun r : ℝ => Real.log (p.1.val (ball p.2 r)).toReal / Real.log r) (𝓝[>] 0)
      (𝓝 ((∫ σ, dyadicEntropy 1 σ ∂P.fst)/Real.log 2)) := by
  letI := cp.1
  obtain ⟨A,mA⟩ := exists_interior P faces
  filter_upwards [ergodic_positive_visits erg (interiorPairs_measurable d A) mA,
    ergodic_cp_dyadic_information_rate cp erg,
    ae_all_iff.2 (fun n => observed_cell_ne_zero _ (measurable_dyadicWord d n) cp.2.1)] with p visits rate pos
  obtain ⟨k,good,kt,gap⟩ := visits
  exact ball_dimension_at_recurrent_point p good kt gap pos rate

/-- For almost every displayed probability of a boundary-free ergodic
dyadic CP law the local ball dimension exists almost everywhere and
equals the mean one-step entropy in bits. -/
theorem ergodic_cp_exact_dimension {d : ℕ}
    {P : Measure (ProbabilityMeasure (ObservationCube d) × ObservationCube d)}
    (cp : DyadicCP P) (erg : Ergodic dyadicMagnify P) (faces : ∀ᵐ p ∂P, p.2 ∉ rationalCubeFaces d) :
    ∀ᵐ η ∂P.fst, ∀ᵐ x ∂η.val,
      Tendsto (fun r : ℝ => Real.log (η.val (ball x r)).toReal / Real.log r) (𝓝[>] 0)
        (𝓝 ((∫ σ, dyadicEntropy 1 σ ∂P.fst)/Real.log 2)) := by
  letI := cp.1
  let L := (∫ σ, dyadicEntropy 1 σ ∂P.fst)/Real.log 2
  let test (p : ProbabilityMeasure (ObservationCube d) × ObservationCube d) :=
    Tendsto (fun r : ℝ => Real.log (p.1.val (ball p.2 r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 L)
  have joint : ∀ᵐ p ∂P, test p := cp_ball_rate_joint cp erg faces
  have resampled : ∀ᵐ p ∂P.fst ⊗ₘ resampleLaw, test p :=
    Filter.Eventually.filter_mono (le_of_eq (congrArg ae cp.2.1.disintegrate.symm)) joint
  exact Measure.ae_ae_of_ae_compProd (p := test) resampled

end Takagi
