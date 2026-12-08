import Takagi.Prof.PL
import Takagi.Prof.HeightBranch
import Takagi.RemoteDensity
import Takagi.ErgodicAverages

/-! # Piecewise affine profiles at a base with `|P(0)| ≥ 2`

Let `P` be the primitive minimal relation of `b` with `|P(0)| = K ≥ 2`. The
digit phases are the physical phases vanishing at nonnegative times. Their
past slopes `Z(T + digitPhase u)` form a tree of laws: at depth `k` and prefix
`p` the conditional law is an affine image, with factor `q^k`, of the law at
the state `T_k(p)` (the phase shifted `k` steps into the past). The variance
`v(T)` of the latter law is invariant under digit phases.

* If `v > 0` almost surely, the ergodic theorem along the backward shift makes
  depths with small variance rare along almost every digit path; the slope moment
  lemma with rare bad depths gives directions with Fourier moments, and the
  height dimension is one.
* If `v = 0` almost surely, the past slopes are invariant under digit phases, so
  the heights are invariant under all shifted digit phases, hence under every
  physical translation (remote-future density). The height is then additive and
  sublinear, hence zero: a cancelling phase, excluded by `NoCancel`. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open Set Filter MeasureTheory Metric Polynomial
open scoped ENNReal NNReal Topology

namespace Prof
variable [PLProfile]

/-! ### Splitting the past slope -/

theorem pastSlopeAt_split {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (k : ℕ) (W : PhaseSpace) :
    pastSlopeAt q W = ∑ i ∈ Finset.range k, q^(i+1) * slope (phaseLift (W (Int.negSucc i))) +
      q^k * pastSlopeAt q (backShift k W) := by
  have S := summable_pastSlope q0 q1 (fun j => phaseLift (W j))
  unfold pastSlopeAt pastSlope
  rw [← S.sum_add_tsum_nat_add k, ← tsum_mul_left]
  congr 1; apply tsum_congr; intro i
  simp only [backShift_negSucc]; ring

theorem abs_pastSlopeAt_le {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (W : PhaseSpace) :
    |pastSlopeAt q W| ≤ q / (1 - q) := abs_pastSlope_le q0 q1 _

theorem pastSlopeAt_agree {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (k : ℕ) (W W' : PhaseSpace)
    (h : ∀ i < k, W (Int.negSucc i) = W' (Int.negSucc i)) :
    |pastSlopeAt q W - pastSlopeAt q W'| ≤ 2 * q / (1 - q) * q ^ k := by
  rw [pastSlopeAt_split q0 q1 k W, pastSlopeAt_split q0 q1 k W']
  have e : ∑ i ∈ Finset.range k, q^(i+1) * slope (phaseLift (W (Int.negSucc i))) =
      ∑ i ∈ Finset.range k, q^(i+1) * slope (phaseLift (W' (Int.negSucc i))) :=
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
  rw [e, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg q0 k)]
  have := abs_sub (pastSlopeAt q (backShift k W)) (pastSlopeAt q (backShift k W'))
  have a1 := abs_pastSlopeAt_le q0 q1 (backShift k W)
  have a2 := abs_pastSlopeAt_le q0 q1 (backShift k W')
  have : 2 * q / (1 - q) = q / (1 - q) + q / (1 - q) := by ring
  nlinarith [pow_nonneg q0 k]

/-! ### The tree of past slopes along digit phases -/

section Tree
variable {K : ℕ} [NeZero K] (P : ℤ[X]) (q : ℝ)

/-- The state at depth `k` along a prefix. -/
def stateAt (V : PhaseSpace) (k : ℕ) (p : Fin k → Fin K) : PhaseSpace :=
  backShift k (V + digitPhase P (extZero p))

/-- Past slopes along digit phases from a state. -/
def slopeFun (T : PhaseSpace) (u : ℕ → Fin K) : ℝ := pastSlopeAt q (T + digitPhase P u)

/-- The law of past slopes along digit phases from a state. -/
def slopeLaw (T : PhaseSpace) : Measure ℝ := (digitLaw K).map (slopeFun P q T)

theorem measurable_slopeFun {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (T : PhaseSpace) :
    Measurable (slopeFun (K := K) P q T) :=
  (measurable_pastSlopeAt q0 q1).comp (measurable_const.add (measurable_digitPhase P))

instance slopeLaw_prob {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (T : PhaseSpace) :
    IsProbabilityMeasure (slopeLaw (K := K) P q T) :=
  isProbabilityMeasure_map (measurable_slopeFun P q0 q1 T).aemeasurable

theorem truncDigits_of_mem {k : ℕ} {p : Fin k → Fin K} {u : ℕ → Fin K} (hu : u ∈ digitCyl k p) :
    truncDigits k u = extZero p := by
  funext j
  simp only [truncDigits, extZero]
  split_ifs with hj
  · exact hu ⟨j, hj⟩
  · rfl

/-- **Node identity.** On a cylinder, the past slope is an affine function of the
past slope from the state at that depth, evaluated at the shifted digits. -/
theorem slope_on_cyl {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (V : PhaseSpace) {k : ℕ} (p : Fin k → Fin K)
    {u : ℕ → Fin K} (hu : u ∈ digitCyl k p) :
    pastSlopeAt q (V + digitPhase P u) =
      (∑ i ∈ Finset.range k, q^(i+1) * slope (phaseLift ((V + digitPhase P (extZero p)) (Int.negSucc i)))) +
        q^k * slopeFun (K := K) P q (stateAt P V k p) (fun j => u (k + j)) := by
  rw [pastSlopeAt_split q0 q1 k]
  have agree : ∀ i < k, (V + digitPhase P u) (Int.negSucc i) = (V + digitPhase P (extZero p)) (Int.negSucc i) := by
    intro i hi
    simp only [Pi.add_apply]
    rw [digitPhase_agree P (u' := extZero p) (M := k) (fun j hj => by
      rw [hu ⟨j, hj⟩]; simp [extZero, hj]) i hi]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [agree i (Finset.mem_range.1 hi)]
  · congr 1
    unfold slopeFun stateAt
    rw [backShift_add, backShift_digitPhase P k u, truncDigits_of_mem hu, backShift_add, add_assoc]

/-- **Node laws.** The law of the past slope on a cylinder is an affine image of
the slope law at the state. -/
theorem digitNode_eq {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (V : PhaseSpace) (c0 : ℝ) {k : ℕ}
    (p : Fin k → Fin K) :
    digitNode (fun u : ℕ → Fin K => pastSlopeAt q (V + digitPhase P u) - c0) k p =
      (slopeLaw (K := K) P q (stateAt P V k p)).map (fun x =>
        ((∑ i ∈ Finset.range k, q^(i+1) * slope (phaseLift ((V + digitPhase P (extZero p)) (Int.negSucc i))))
          - c0) + q^k * x) := by
  set c := (∑ i ∈ Finset.range k, q^(i+1) * slope (phaseLift ((V + digitPhase P (extZero p)) (Int.negSucc i))))
    - c0
  set g := slopeFun (K := K) P q (stateAt P V k p)
  have mg : Measurable g := measurable_slopeFun P q0 q1 _
  have maff : Measurable (fun x : ℝ => c + q^k * x) := by fun_prop
  have ms : Measurable (fun (u : ℕ → Fin K) (j : ℕ) => u (k + j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (k + j)
  have eq : ∀ u ∈ digitCyl k p, pastSlopeAt q (V + digitPhase P u) - c0 =
      (fun x => c + q^k * x) (g (fun j => u (k + j))) := by
    intro u hu
    rw [slope_on_cyl P q0 q1 V p hu]; simp only [c, g]; ring
  unfold digitNode slopeLaw
  rw [Measure.map_congr (g := (fun x => c + q^k * x) ∘ g ∘ (fun (u : ℕ → Fin K) (j : ℕ) => u (k + j)))
    ((ae_restrict_mem (measurableSet_digitCyl k p)).mono fun u hu => eq u hu)]
  rw [← Measure.map_map maff (mg.comp ms), ← Measure.map_map mg ms, ← Measure.map_smul, ← Measure.map_smul,
    digitLaw_cyl_shift]

/-! ### Variance of the slope law -/

/-- The variance of the slope law at a state. -/
def slopeVar (T : PhaseSpace) : ℝ := lawVar (slopeLaw (K := K) P q T)

/-- The slope law is invariant under translation of the state by a digit phase. -/
theorem slopeLaw_add {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (p0 : P.coeff 0 ≠ 0)
    (hK : K = (P.coeff 0).natAbs) (T : PhaseSpace) (a : ℕ → Fin K) :
    slopeLaw (K := K) P q (T + digitPhase P a) = slopeLaw (K := K) P q T := by
  have mZ : Measurable (fun W : PhaseSpace => pastSlopeAt q (T + W)) :=
    (measurable_pastSlopeAt q0 q1).comp (measurable_const.add measurable_id)
  have mA : Measurable (fun u : ℕ → Fin K => digitPhase P a + digitPhase P u) :=
    measurable_const.add (measurable_digitPhase P)
  unfold slopeLaw slopeFun
  have e1 : (fun u : ℕ → Fin K => pastSlopeAt q (T + digitPhase P a + digitPhase P u)) =
      (fun W => pastSlopeAt q (T + W)) ∘ (fun u : ℕ → Fin K => digitPhase P a + digitPhase P u) := by
    funext u; simp [add_assoc]
  have e2 : (fun u : ℕ → Fin K => pastSlopeAt q (T + digitPhase P u)) =
      (fun W => pastSlopeAt q (T + W)) ∘ digitPhase (K := K) P := rfl
  rw [e1, e2, ← Measure.map_map mZ mA, ← Measure.map_map mZ (measurable_digitPhase P),
    digitLaw_map_add P p0 hK a]

theorem slopeVar_add {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (p0 : P.coeff 0 ≠ 0)
    (hK : K = (P.coeff 0).natAbs) (T : PhaseSpace) (a : ℕ → Fin K) :
    slopeVar (K := K) P q (T + digitPhase P a) = slopeVar (K := K) P q T := by
  unfold slopeVar; rw [slopeLaw_add P q0 q1 p0 hK]

end Tree

/-! ### Spread from variance -/

theorem spread_map_affine (ν : Measure ℝ) {a p0 c lam : ℝ} (hlam : 0 < lam) (h : Spread ν a p0) :
    Spread (ν.map (fun x => c + lam * x)) (lam * a) p0 := by
  intro z
  have mg : Measurable (fun x : ℝ => c + lam * x) := by fun_prop
  have mS : MeasurableSet {y : ℝ | lam * a ≤ |y - z|} := measurableSet_le measurable_const (by fun_prop)
  rw [measureReal_def, Measure.map_apply mg mS, ← measureReal_def]
  have e : (fun x : ℝ => c + lam * x) ⁻¹' {y : ℝ | lam * a ≤ |y - z|} = {x | a ≤ |x - (z - c) / lam|} := by
    ext x
    simp only [mem_preimage, mem_setOf_eq]
    have : c + lam * x - z = lam * (x - (z - c) / lam) := by field_simp; ring
    rw [this, abs_mul, abs_of_pos hlam]
    exact ⟨fun h => le_of_mul_le_mul_left h hlam, fun h => mul_le_mul_of_nonneg_left h hlam.le⟩
  rw [e]; exact h _

theorem lawVar_le_moment (ν : Measure ℝ) [IsProbabilityMeasure ν] {B : ℝ} (hB : ∀ᵐ x ∂ν, |x| ≤ B) (z : ℝ) :
    lawVar ν ≤ ∫ x, (x - z) ^ 2 ∂ν := by
  have i : ∀ f : ℝ → ℝ, Continuous f → Integrable f ν := fun f hf => integrable_of_bdd hB hf
  set m := lawMean ν
  have e : ∀ x : ℝ, (x - z) ^ 2 = (x - m) ^ 2 + (2 * (m - z) * x + (z ^ 2 - m ^ 2)) := fun x => by ring
  simp_rw [e]
  rw [integral_add (i _ (by fun_prop)) (i _ (by fun_prop)), integral_add (i _ (by fun_prop)) (i _ (by fun_prop)),
    integral_const_mul, integral_const]
  have hm : ∫ x, x ∂ν = m := rfl
  rw [hm]
  simp only [measureReal_univ_eq_one, one_smul]
  unfold lawVar
  nlinarith [sq_nonneg (m - z)]

/-- A law of bounded support with variance at least `d` has spread `√(d/2)`. -/
theorem spread_of_var (ν : Measure ℝ) [IsProbabilityMeasure ν] {B d : ℝ} (hB : ∀ᵐ x ∂ν, |x| ≤ B)
    (hd : 0 < d) (hv : d ≤ lawVar ν) : Spread ν (Real.sqrt (d / 2)) (d / (18 * B ^ 2)) := by
  have i : ∀ f : ℝ → ℝ, Continuous f → Integrable f ν := fun f hf => integrable_of_bdd hB hf
  have VB : lawVar ν ≤ B ^ 2 := lawVar_le (m := 0) (by simpa using hB)
  have dB : d ≤ B ^ 2 := hv.trans VB
  have B2 : 0 < B ^ 2 := lt_of_lt_of_le hd dB
  set a := Real.sqrt (d / 2)
  have a2 : a ^ 2 = d / 2 := Real.sq_sqrt (by positivity)
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have aB : a ≤ |B| := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  intro z
  set S := {x : ℝ | a ≤ |x - z|}
  have mS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have p1 : d / (18 * B ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  by_cases far : 2 * |B| < |z|
  · have full : ∀ᵐ x ∂ν, x ∈ S := hB.mono fun x hx => by
      show a ≤ |x - z|
      have : |z| ≤ |x - z| + |x| := by
        calc |z| = |(z - x) + x| := by ring_nf
          _ ≤ |z - x| + |x| := abs_add _ _
          _ = |x - z| + |x| := by rw [abs_sub_comm]
      have : |x| ≤ |B| := hx.trans (le_abs_self B)
      linarith
    have : ν.real S = 1 := by
      rw [measureReal_def, measure_congr (ae_eq_univ.2 (by
        rw [ae_iff] at full; simpa [compl_setOf] using full)), measure_univ, ENNReal.one_toReal]
    rw [this]; exact p1
  · push_neg at far
    have bound : ∀ᵐ x ∂ν, (x - z) ^ 2 ≤ a ^ 2 + 9 * B ^ 2 * S.indicator 1 x := hB.mono fun x hx => by
      by_cases hS : x ∈ S
      · rw [indicator_of_mem hS, Pi.one_apply, mul_one]
        have : |x - z| ≤ 3 * |B| := by
          calc |x - z| ≤ |x| + |z| := abs_sub _ _
            _ ≤ |B| + 2 * |B| := by linarith [hx.trans (le_abs_self B)]
            _ = 3 * |B| := by ring
        have : (x - z) ^ 2 ≤ (3 * |B|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        nlinarith [sq_abs B, sq_nonneg a]
      · rw [indicator_of_not_mem hS, mul_zero, add_zero]
        simp only [S, mem_setOf_eq, not_le] at hS
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS.le 2
    have int := integral_mono_ae (i _ (by fun_prop))
      ((integrable_const (a ^ 2)).add (((integrable_const (1:ℝ)).indicator mS).const_mul (9 * B ^ 2))) bound
    have e : ∫ x, (((fun _ : ℝ => a ^ 2) + fun x : ℝ => 9 * B ^ 2 * S.indicator (fun _ => (1:ℝ)) x) : ℝ → ℝ) x ∂ν =
        a ^ 2 + 9 * B ^ 2 * ν.real S := by
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) (((integrable_const (1:ℝ)).indicator mS).const_mul _),
        integral_const_mul, integral_indicator_const _ mS, integral_const]
      simp
    rw [e] at int
    have := lawVar_le_moment ν hB z
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-! ### The backward shift -/

theorem backShift_phaseShift (W : PhaseSpace) : backShift 1 (phaseShift W) = W := by
  funext j; change W (j - 1 + 1) = W j; congr 1; ring

theorem phaseShift_backShift (W : PhaseSpace) : phaseShift (backShift 1 W) = W := by
  funext j; change W (j + 1 - 1) = W j; congr 1; ring

theorem measurable_backShift (k : ℕ) : Measurable (backShift k) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply (j - k)

theorem backShift_iterate (k : ℕ) (W : PhaseSpace) : (backShift 1)^[k] W = backShift k W := by
  induction k generalizing W with
  | zero => funext j; simp [backShift]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    funext j; simp only [backShift]; congr 1; push_cast; ring

theorem phaseShift_iterate_backShift (k : ℕ) (W : PhaseSpace) : phaseShift^[k] (backShift k W) = W := by
  induction k generalizing W with
  | zero => funext j; simp [backShift]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have : phaseShift (backShift (k+1) W) = backShift k W := by
      funext j; change W (j + 1 - (k+1:ℕ)) = W (j - k); congr 1; push_cast; ring
    rw [this, ih]

theorem phaseShift_add (V W : PhaseSpace) : phaseShift (V + W) = phaseShift V + phaseShift W := rfl

theorem phaseShift_iterate_add (k : ℕ) (V W : PhaseSpace) :
    phaseShift^[k] (V + W) = phaseShift^[k] V + phaseShift^[k] W := by
  induction k generalizing V W with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, phaseShift_add, ih]

/-- The backward shift as a measurable equivalence. -/
def shiftEquiv : PhaseSpace ≃ᵐ PhaseSpace where
  toFun := phaseShift
  invFun := backShift 1
  left_inv := backShift_phaseShift
  right_inv := phaseShift_backShift
  measurable_toFun := phaseShift.continuous.measurable
  measurable_invFun := measurable_backShift 1

theorem backShift_measurePreserving {b : ℝ} (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) :
    MeasurePreserving (backShift 1) (η : Measure PhaseSpace) η :=
  (MeasurePreserving.symm shiftEquiv (show MeasurePreserving shiftEquiv (η : Measure PhaseSpace) η from stat.1))

theorem backShift_ergodic {b : ℝ} (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (erg : Ergodic phaseShift (η : Measure PhaseSpace)) : Ergodic (backShift 1) (η : Measure PhaseSpace) where
  toMeasurePreserving := backShift_measurePreserving η stat
  aeconst_set := fun s hs h => by
    apply erg.aeconst_set hs
    ext W
    constructor
    · intro hW
      have : backShift 1 (phaseShift W) ∈ s := by rw [← h] at hW; exact hW
      rwa [backShift_phaseShift] at this
    · intro hW
      show phaseShift W ∈ s
      rw [← h]; show backShift 1 (phaseShift W) ∈ s
      rwa [backShift_phaseShift]

/-! ### The variance dichotomy -/

section Dichotomy
variable {K : ℕ} [NeZero K] (P : ℤ[X]) {q : ℝ}

theorem slopeFun_bound (q0 : 0 ≤ q) (q1 : q < 1) (T : PhaseSpace) :
    ∀ᵐ x ∂slopeLaw (K := K) P q T, |x| ≤ q / (1 - q) := by
  unfold slopeLaw
  rw [ae_map_iff (measurable_slopeFun P q0 q1 T).aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  exact Eventually.of_forall fun u => abs_pastSlopeAt_le q0 q1 _

theorem measurable_slopeVar (q0 : 0 ≤ q) (q1 : q < 1) : Measurable (slopeVar (K := K) P q) := by
  have mF : Measurable (fun z : PhaseSpace × (ℕ → Fin K) => pastSlopeAt q (z.1 + digitPhase P z.2)) :=
    (measurable_pastSlopeAt q0 q1).comp (measurable_fst.add ((measurable_digitPhase P).comp measurable_snd))
  have mM : Measurable (fun T : PhaseSpace => ∫ u, pastSlopeAt q (T + digitPhase P u) ∂digitLaw K) :=
    (mF.stronglyMeasurable.integral_prod_right' (ν := digitLaw K)).measurable
  have mG : Measurable (fun z : PhaseSpace × (ℕ → Fin K) =>
      (pastSlopeAt q (z.1 + digitPhase P z.2) - ∫ u, pastSlopeAt q (z.1 + digitPhase P u) ∂digitLaw K) ^ 2) :=
    (mF.sub (mM.comp measurable_fst)).pow_const 2
  have e : slopeVar (K := K) P q = fun T => ∫ u, (pastSlopeAt q (T + digitPhase P u) -
      ∫ u, pastSlopeAt q (T + digitPhase P u) ∂digitLaw K) ^ 2 ∂digitLaw K := by
    funext T
    unfold slopeVar lawVar lawMean slopeLaw
    have mg := measurable_slopeFun (K := K) P q0 q1 T
    rw [integral_map mg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map mg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    rfl
  rw [e]
  exact (mG.stronglyMeasurable.integral_prod_right' (ν := digitLaw K)).measurable

theorem slopeVar_nonneg (T : PhaseSpace) : 0 ≤ slopeVar (K := K) P q T :=
  integral_nonneg fun x => sq_nonneg _

/-- Zero variance means an almost surely constant past slope. -/
theorem slope_ae_const_of_var_zero (q0 : 0 ≤ q) (q1 : q < 1) {T : PhaseSpace}
    (h : slopeVar (K := K) P q T = 0) :
    ∀ᵐ u ∂digitLaw K, slopeFun P q T u = lawMean (slopeLaw (K := K) P q T) := by
  haveI := slopeLaw_prob (K := K) P q0 q1 T
  have i := integrable_of_bdd (slopeFun_bound (K := K) P q0 q1 T)
    (f := fun x => (x - lawMean (slopeLaw (K := K) P q T)) ^ 2) (by fun_prop)
  have z := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) i).1 h
  have z' : ∀ᵐ x ∂slopeLaw (K := K) P q T, x = lawMean (slopeLaw (K := K) P q T) :=
    z.mono fun x hx => by
      have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 hx; linarith
  unfold slopeLaw at z'
  have mset : MeasurableSet {x : ℝ | x = lawMean (slopeLaw (K := K) P q T)} := measurableSet_singleton _
  exact (ae_map_iff (measurable_slopeFun P q0 q1 T).aemeasurable mset).1 z'

theorem slopeVar_eq_zero_of_ae_const (q0 : 0 ≤ q) (q1 : q < 1) {T : PhaseSpace} {c : ℝ}
    (h : ∀ᵐ u ∂digitLaw K, slopeFun P q T u = c) : slopeVar (K := K) P q T = 0 := by
  have e : slopeLaw (K := K) P q T = Measure.dirac c := by
    unfold slopeLaw
    rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]
  unfold slopeVar lawVar lawMean
  rw [e]; simp

theorem digitPhase_zero : digitPhase P (fun _ : ℕ => (0 : Fin K)) = 0 := by
  funext j
  rcases j with n | n
  · rfl
  · rw [digitPhase_eq_iPhase, iPhase_negSucc, iLift_eq_zero_of_prefix P (m := n+1) (fun k _ => by simp) (n+1) le_rfl]
    simp

/-- Zero variance propagates one step into the past. -/
theorem slopeVar_backShift_zero (q0 : 0 ≤ q) (q1 : q < 1) (hq : 0 < q) {T : PhaseSpace}
    (h : slopeVar (K := K) P q T = 0) : slopeVar (K := K) P q (backShift 1 T) = 0 := by
  set p : Fin 1 → Fin K := fun _ => 0
  have ext0 : extZero p = fun _ => (0 : Fin K) := by
    funext j; simp only [extZero, p]; split_ifs <;> rfl
  have st : stateAt P T 1 p = backShift 1 T := by
    rw [stateAt, ext0, digitPhase_zero, add_zero]
  set m := lawMean (slopeLaw (K := K) P q T)
  set c := ∑ i ∈ Finset.range 1, q^(i+1) * slope (phaseLift ((T + digitPhase P (extZero p)) (Int.negSucc i)))
  have hc := slope_ae_const_of_var_zero P q0 q1 h
  have ms : Measurable (fun (u : ℕ → Fin K) (j : ℕ) => u (1 + j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (1 + j)
  have mset : MeasurableSet {u' : ℕ → Fin K | slopeFun P q (backShift 1 T) u' = (m - c) / q} :=
    measurableSet_eq_fun (measurable_slopeFun P q0 q1 _) measurable_const
  -- on the cylinder of the zero digit
  have onCyl : ∀ᵐ u ∂(digitLaw K).restrict (digitCyl 1 p),
      slopeFun P q (backShift 1 T) (fun j => u (1 + j)) = (m - c) / q := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem (measurableSet_digitCyl 1 p)] with u hu hmem
    have := slope_on_cyl P q0 q1 T p hmem
    rw [st, pow_one] at this
    change slopeFun P q T u = m at hu
    unfold slopeFun at hu
    rw [hu] at this
    field_simp; linarith
  have onMap : ∀ᵐ u' ∂((digitLaw K).restrict (digitCyl 1 p)).map (fun (u : ℕ → Fin K) (j : ℕ) => u (1 + j)),
      slopeFun P q (backShift 1 T) u' = (m - c) / q := by
    rw [ae_map_iff ms.aemeasurable mset]; exact onCyl
  have law := digitLaw_cyl_shift (K := K) 1 p
  have onLaw : ∀ᵐ u' ∂digitLaw K, slopeFun P q (backShift 1 T) u' = (m - c) / q := by
    rw [← law]
    exact (Measure.ae_smul_measure_iff (by simp [NeZero.ne K])).2 onMap
  exact slopeVar_eq_zero_of_ae_const P q0 q1 onLaw

/-- **Variance dichotomy.** For an ergodic stationary law, the variance of the
slope law is either almost surely positive or almost surely zero. -/
theorem slopeVar_dichotomy (q0 : 0 ≤ q) (q1 : q < 1) (hq : 0 < q) {b : ℝ}
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    (∀ᵐ T ∂(η : Measure PhaseSpace), 0 < slopeVar (K := K) P q T) ∨
      (∀ᵐ T ∂(η : Measure PhaseSpace), slopeVar (K := K) P q T = 0) := by
  set A := {T : PhaseSpace | 0 < slopeVar (K := K) P q T}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (measurable_slopeVar (K := K) P q0 q1)
  have pre : backShift 1 ⁻¹' A ⊆ A := by
    intro T hT
    simp only [A, mem_preimage, mem_setOf_eq] at hT ⊢
    rcases (slopeVar_nonneg (K := K) P (q := q) T).lt_or_eq with h | h
    · exact h
    · rw [slopeVar_backShift_zero P q0 q1 hq h.symm] at hT; exact absurd hT (lt_irrefl 0)
  rcases (backShift_ergodic η stat erg).ae_empty_or_univ_of_preimage_ae_le' mA.nullMeasurableSet
    (Eventually.of_forall pre) (measure_ne_top _ _) with h | h
  · right
    have : ∀ᵐ T ∂(η : Measure PhaseSpace), T ∉ A := measure_zero_iff_ae_nmem.1 (ae_eq_empty.1 h)
    exact this.mono fun T hT => le_antisymm (not_lt.1 hT) (slopeVar_nonneg (K := K) P T)
  · left
    have : ∀ᵐ T ∂(η : Measure PhaseSpace), T ∉ Aᶜ := measure_zero_iff_ae_nmem.1 (ae_eq_univ.1 h)
    exact this.mono fun T hT => not_not.1 hT

end Dichotomy

end Prof
end Takagi
