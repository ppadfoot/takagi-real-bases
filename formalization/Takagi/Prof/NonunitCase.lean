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

/-! ### Rare bad depths along digit paths -/

theorem exists_small_threshold {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (mf : Measurable f) (hpos : ∀ᵐ x ∂μ, 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ μ.real {x | f x < d} < ε := by
  set s : ℕ → Set α := fun n => {x | f x < 1 / ((n:ℝ) + 1)}
  have ms : ∀ n, MeasurableSet (s n) := fun n => measurableSet_lt mf measurable_const
  have anti : Antitone s := by
    intro n m hnm x hx
    simp only [s, mem_setOf_eq] at hx ⊢
    refine lt_of_lt_of_le hx ?_
    apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right hnm 1
  have inter : μ (⋂ n, s n) = 0 := by
    apply measure_mono_null _ (measure_zero_iff_ae_nmem.2 (hpos.mono fun x hx => not_le.2 hx) :
      μ {x | f x ≤ 0} = 0)
    intro x hx
    simp only [mem_iInter, s, mem_setOf_eq] at hx
    simp only [mem_setOf_eq]
    by_contra hneg; push_neg at hneg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hneg
    linarith [hx n]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun n => (ms n).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨1 / ((n:ℝ) + 1), by positivity, ?_⟩
  rw [measureReal_def]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hn |>.trans_le
    (by rw [ENNReal.toReal_ofReal hε.le])

section Digits
variable {K : ℕ} [NeZero K] (P : ℤ[X])

/-- A property of almost every phase holds after translation by almost every digit phase. -/
theorem ae_translate_digits {b : ℝ} (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (phys : ∀ u : ℕ → Fin K, digitPhase P u ∈ orbitGroup b) {Q : PhaseSpace → Prop}
    (h : ∀ᵐ W ∂(η : Measure PhaseSpace), Q W) :
    ∀ᵐ V ∂(η : Measure PhaseSpace), ∀ᵐ u ∂digitLaw K, Q (V + digitPhase P u) := by
  set N := toMeasurable (η : Measure PhaseSpace) {W | ¬ Q W}
  have hN : (η : Measure PhaseSpace) N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 h
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have mT : Measurable (fun z : PhaseSpace × (ℕ → Fin K) => z.1 + digitPhase P z.2) :=
    measurable_fst.add ((measurable_digitPhase P).comp measurable_snd)
  have null : ((η : Measure PhaseSpace).prod (digitLaw K)) ((fun z => z.1 + digitPhase P z.2) ⁻¹' N) = 0 := by
    rw [Measure.prod_apply_symm (mT mN)]
    have : ∀ u : ℕ → Fin K, (η : Measure PhaseSpace) ((fun V => (V, u)) ⁻¹' ((fun z : PhaseSpace × (ℕ → Fin K) =>
        z.1 + digitPhase P z.2) ⁻¹' N)) = 0 := by
      intro u
      have mp := stat.2 ⟨digitPhase P u, phys u⟩
      change (η : Measure PhaseSpace) ((fun V => V + digitPhase P u) ⁻¹' N) = 0
      rw [mp.measure_preimage mN.nullMeasurableSet, hN]
    simp [this]
  have ae := Measure.ae_ae_of_ae_prod (measure_zero_iff_ae_nmem.1 null)
  filter_upwards [ae] with V hV
  filter_upwards [hV] with u hu
  by_contra hq
  exact hu (subset_toMeasurable _ _ hq)

theorem slopeVar_backShift_eq {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (p0 : P.coeff 0 ≠ 0)
    (hK : K = (P.coeff 0).natAbs) (V : PhaseSpace) (u : ℕ → Fin K) (l : ℕ) :
    slopeVar (K := K) P q (backShift l (V + digitPhase P u)) =
      slopeVar (K := K) P q (stateAt P V l (fun j : Fin l => u j)) := by
  have e : backShift l (V + digitPhase P u) =
      stateAt P V l (fun j : Fin l => u j) + digitPhase P (fun j => u (l + j)) := by
    rw [stateAt, backShift_add, backShift_digitPhase P l u, backShift_add, ← add_assoc]
    congr 3
  rw [e, slopeVar_add P q0 q1 p0 hK]

end Digits

/-! ### Directions when the variance is positive -/

section Positive
variable {K : ℕ} [NeZero K] (P : ℤ[X])

/-- Every value of a function of the digits with cylinder diameters `D r^k` lies in
the essential support of its law. -/
theorem value_mem_essSupport {f : (ℕ → Fin K) → ℝ} (mf : Measurable f) {D r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (diam : ∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → |f v - f w| ≤ D * r ^ k) (u₀ : ℕ → Fin K) :
    ∀ s ∈ 𝓝 (f u₀), ((digitLaw K).map f) s ≠ 0 := by
  intro s hs
  obtain ⟨ε, εp, hε⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨M, hM⟩ : ∃ M : ℕ, D * r ^ M < ε := by
    have lim : Tendsto (fun M : ℕ => D * r ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul D
    exact (lim.eventually (gt_mem_nhds εp)).exists
  let u0 : Fin M → Fin K := fun i => u₀ i
  have sub : digitCyl M u0 ⊆ f ⁻¹' s := by
    intro u hu
    apply hε
    rw [mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt (diam M u u₀ (fun i hi => hu ⟨i, hi⟩)) hM
  intro zero
  have h0 : digitLaw K (f ⁻¹' s) = 0 :=
    le_antisymm ((Measure.le_map_apply mf.aemeasurable s).trans zero.le) (zero_le _)
  have h1 := measure_mono_null sub h0
  rw [digitLaw_cyl] at h1
  simp at h1


open Classical in
set_option maxHeartbeats 1600000 in
/-- **Directions with Fourier moments when the variance is positive.** -/
theorem nonunit_dir_of_pos {b q : ℝ} (q0' : 0 < q) (q1 : q < 1) (p0 : P.coeff 0 ≠ 0)
    (hK : K = (P.coeff 0).natAbs) (phys : ∀ u : ℕ → Fin K, digitPhase P u ∈ orbitGroup b)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (erg : Ergodic phaseShift (η : Measure PhaseSpace))
    (hpos : ∀ᵐ T ∂(η : Measure PhaseSpace), 0 < slopeVar (K := K) P q T) :
    ∀ᵐ V ∂(η : Measure PhaseSpace), ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ FourierMoments ω ∧
      ∀ᵐ a ∂ω, ∀ s ∈ 𝓝 a,
        ((digitLaw K).map (fun u => pastSlopeAt q (V + digitPhase P u) - pastSlopeAt q V)) s ≠ 0 := by
  have q0 := q0'.le
  set B := q / (1 - q)
  have Bp : 0 < B := div_pos q0' (by linarith)
  have mv := measurable_slopeVar (K := K) P q0 q1
  -- thresholds
  have thr : ∀ i : ℕ, ∃ d : ℝ, 0 < d ∧ (η : Measure PhaseSpace).real {T | slopeVar (K := K) P q T < d} <
      (1 / ((i:ℝ) + 1)) / 2 := fun i =>
    exists_small_threshold (η : Measure PhaseSpace) mv hpos (by positivity)
  choose d dpos dsmall using thr
  set ε : ℕ → ℝ := fun i => 1 / ((i:ℝ) + 1)
  have εpos : ∀ i, 0 < ε i := fun i => by positivity
  -- the ergodic theorem along the backward shift
  have erg' := backShift_ergodic η stat erg
  set g : ℕ → PhaseSpace → ℝ := fun i => {T | slopeVar (K := K) P q T < d i}.indicator 1
  have mg : ∀ i, Measurable (g i) := fun i =>
    measurable_one.indicator (measurableSet_lt mv measurable_const)
  have ig : ∀ i, Integrable (g i) (η : Measure PhaseSpace) := fun i =>
    (integrable_const (1:ℝ)).indicator (measurableSet_lt mv measurable_const)
  have intg : ∀ i, ∫ T, g i T ∂(η : Measure PhaseSpace) = (η : Measure PhaseSpace).real {T | slopeVar (K := K) P q T < d i} :=
    fun i => integral_indicator_one (measurableSet_lt mv measurable_const)
  have birk : ∀ᵐ W ∂(η : Measure PhaseSpace), ∀ i, Tendsto (fun n => timeMean (backShift 1) (g i) n W) atTop
      (𝓝 ((η : Measure PhaseSpace).real {T | slopeVar (K := K) P q T < d i})) := by
    rw [ae_all_iff]; intro i
    have := ergodic_timeMean erg' (mg i) (ig i)
    rwa [intg i] at this
  filter_upwards [ae_translate_digits P η stat phys birk] with V hV
  -- the bad-depth counts along a digit path
  set cnt : ℕ → ℕ → (ℕ → Fin K) → ℝ := fun i n u => ∑ l ∈ Finset.range n,
    (if slopeVar (K := K) P q (stateAt P V l (fun j : Fin l => u j)) < d i then (1:ℝ) else 0)
  have mcnt : ∀ i n, Measurable (cnt i n) := by
    intro i n
    apply Finset.measurable_sum; intro l _
    exact (measurable_of_countable (fun p : Fin l → Fin K =>
      if slopeVar (K := K) P q (stateAt P V l p) < d i then (1:ℝ) else 0)).comp
      (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  have cnt_eq : ∀ i n u, cnt i n u = birkhoffSum (backShift 1) (g i) n (V + digitPhase P u) := by
    intro i n u
    simp only [cnt, birkhoffSum, g]
    apply Finset.sum_congr rfl; intro l _
    rw [backShift_iterate, indicator_apply]
    simp only [mem_setOf_eq, Pi.one_apply]
    rw [slopeVar_backShift_eq P q0 q1 p0 hK V u l]
  have event : ∀ i, ∀ᵐ u ∂digitLaw K, ∃ N, ∀ n ≥ N, cnt i n u ≤ ε i * n := by
    intro i
    filter_upwards [hV] with u hu
    have lim := hu i
    have lt : (η : Measure PhaseSpace).real {T | slopeVar (K := K) P q T < d i} < ε i := by
      have := dsmall i; simp only [ε]; linarith [εpos i]
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds lt)).and (eventually_gt_atTop 0))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    have npos : (0:ℝ) < n := by exact_mod_cast h2
    rw [cnt_eq]
    unfold timeMean at h1
    rw [div_lt_iff₀ npos] at h1
    linarith
  -- the good sets
  set A : ℕ → ℕ → Set (ℕ → Fin K) := fun i N => {u | ∀ n ≥ N, cnt i n u ≤ ε i * n}
  have mA : ∀ i N, MeasurableSet (A i N) := by
    intro i N
    simp only [A, setOf_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (mcnt i n) measurable_const
  have mono : ∀ i, Monotone (A i) := fun i N N' h u hu n hn => hu n (le_trans h hn)
  set δ : ℕ → ℝ≥0∞ := fun i => (2⁻¹ : ℝ≥0∞) ^ (i + 2)
  have choiceN : ∀ i, ∃ N, digitLaw K (A i N)ᶜ ≤ δ i := by
    intro i
    have anti : Antitone fun N => (A i N)ᶜ := fun N N' h => compl_subset_compl.2 (mono i h)
    have lim := tendsto_measure_iInter_atTop (μ := digitLaw K) (fun N => (mA i N).compl.nullMeasurableSet)
      anti ⟨0, measure_ne_top _ _⟩
    have zero : digitLaw K (⋂ N, (A i N)ᶜ) = 0 := by
      rw [← compl_iUnion]
      apply measure_zero_iff_ae_nmem.2
      filter_upwards [event i] with u hu
      obtain ⟨N, hN⟩ := hu
      simp only [mem_compl_iff, not_not, mem_iUnion]
      exact ⟨N, hN⟩
    rw [zero] at lim
    have δp : 0 < δ i := ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.two_ne_top) _
    obtain ⟨N, hN⟩ := (lim.eventually (gt_mem_nhds δp)).exists
    exact ⟨N, hN.le⟩
  choose N hN using choiceN
  set F := ⋂ i, A i (N i)
  have mF : MeasurableSet F := MeasurableSet.iInter fun i => mA i (N i)
  have posF : digitLaw K F ≠ 0 := by
    have cF : digitLaw K Fᶜ ≤ 2⁻¹ := by
      rw [compl_iInter]
      refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hN).trans (le_of_eq ?_))
      simp only [δ, pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.two_ne_top, one_mul]
    intro h0
    have := prob_compl_eq_one_sub mF (μ := digitLaw K)
    rw [h0, tsub_zero] at this
    rw [this] at cF
    exact absurd cF (by norm_num)
  -- the slope function
  set f : (ℕ → Fin K) → ℝ := fun u => pastSlopeAt q (V + digitPhase P u) - pastSlopeAt q V
  have mf : Measurable f := ((measurable_pastSlopeAt q0 q1).comp
    (measurable_const.add (measurable_digitPhase P))).sub measurable_const
  have diam : ∀ k (v w : ℕ → Fin K), (∀ i < k, v i = w i) → |f v - f w| ≤ (2 * q / (1 - q)) * q ^ k := by
    intro k v w hvw
    simp only [f, sub_sub_sub_cancel_right]
    apply pastSlopeAt_agree q0 q1 k
    intro i hi
    simp only [Pi.add_apply, digitPhase_agree P hvw i hi]
  have rare : ∀ e > 0, ∃ (a p0 : ℝ) (good : ∀ k, (Fin k → Fin K) → Prop), 0 < a ∧ 0 < p0 ∧
      (∀ k p, good k p → Spread (digitNode f k p) (a * q ^ k) p0) ∧
      ∃ M : ℕ, ∀ u ∈ F, ∀ m ≥ M,
        (((Finset.range m).filter (fun l => ¬ good l (fun i => u i))).card : ℝ) ≤ e * m := by
    intro e he
    obtain ⟨i, hi⟩ : ∃ i : ℕ, ε i ≤ e := by
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt he
      exact ⟨i, by simp only [ε]; exact hi.le⟩
    refine ⟨Real.sqrt (d i / 2), d i / (18 * B ^ 2),
      fun k p => d i ≤ slopeVar (K := K) P q (stateAt P V k p),
      Real.sqrt_pos.2 (by linarith [dpos i]), by have := dpos i; positivity, ?_, N i, ?_⟩
    · intro k p hgood
      haveI := slopeLaw_prob (K := K) P q0 q1 (stateAt P V k p)
      have sp := spread_of_var (slopeLaw (K := K) P q (stateAt P V k p)) (slopeFun_bound P q0 q1 _)
        (dpos i) hgood
      have := spread_map_affine _ (c := (∑ j ∈ Finset.range k, q^(j+1) * slope (phaseLift
        ((V + digitPhase P (extZero p)) (Int.negSucc j)))) - pastSlopeAt q V) (pow_pos q0' k) sp
      rw [digitNode_eq P q0 q1 V (pastSlopeAt q V) p, mul_comm]
      exact this
    · intro u hu m hm
      have hA : u ∈ A i (N i) := mem_iInter.1 hu i
      have c1 := hA m hm
      have e1 : (((Finset.range m).filter (fun l => ¬ d i ≤ slopeVar (K := K) P q
          (stateAt P V l (fun j : Fin l => u j)))).card : ℝ) = cnt i m u := by
        rw [Finset.card_filter]; push_cast
        apply Finset.sum_congr rfl; intro l _
        simp only [not_le]
      rw [e1]
      calc cnt i m u ≤ ε i * m := c1
        _ ≤ e * m := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
  have D0 : 0 < 2 * q / (1 - q) := by have : 0 < 1 - q := by linarith
                                      positivity
  refine ⟨restrictedLaw f F, restrictedLaw_prob f mf F mF posF,
    fourierMoments_restricted f mf D0 q0' q1 diam F mF posF rare, ?_⟩
  -- the restricted law is carried by values of `f`
  have supp : ∀ u, ∀ s ∈ 𝓝 (f u), ((digitLaw K).map f) s ≠ 0 :=
    value_mem_essSupport mf q0 q1 diam
  have mS := (isClosed_essSupport ((digitLaw K).map f)).measurableSet
  unfold restrictedLaw
  rw [Measure.ae_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)),
    ae_map_iff mf.aemeasurable mS]
  exact Eventually.of_forall fun u => supp u

end Positive

/-! ### Tools on two-sided heights -/

section Heights
variable {b lam : ℝ}

theorem torusHeight_zero (V : PhaseSpace) : torusHeight b lam V 0 = 0 := by
  simp [torusHeight]

/-- Continuity in the phase at a fixed displacement. -/
theorem continuous_torusHeight_phase (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (t : ℝ) :
    Continuous (fun W : PhaseSpace => torusHeight b lam W t) := by
  have hb₀ := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb₀).trans hs
  apply continuous_tsum (u := envelope b lam t)
  · intro j
    exact continuous_const.mul ((continuous_ctent.comp ((continuous_apply j).add continuous_const)).sub
      (continuous_ctent.comp (continuous_apply j)))
  · exact summable_envelope hb hs h1 t
  · intro j W
    exact circle_increment_bound hb₀ hl (W j) t j

/-- The cocycle identity of two-sided heights. -/
theorem torusHeight_cocycle (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (W : PhaseSpace) (y t : ℝ) :
    torusHeight b lam (W + translationOrbit b y) t = torusHeight b lam W (y + t) - torusHeight b lam W y := by
  have b0 := (zero_lt_one.trans hb).ne'
  rw [torusHeight_eq_lift, torusHeight_eq_lift, torusHeight_eq_lift]
  rw [← height_translate tent_lipschitz tent_norm_le hb hs h1]
  have e : (fun j => phaseLift ((W + translationOrbit b y) j)) =
      fun j => phaseLift (W j) + b ^ j * y + ((fun j => phaseLift ((W + translationOrbit b y) j) -
        (phaseLift (W j) + b ^ j * y)) j) := by funext j; ring
  -- both sides are heights of lifts of the same circle phase
  have c1 := torusHeight_of_real b lam (fun j => phaseLift ((W + translationOrbit b y) j)) t
  have c2 := torusHeight_of_real b lam (physical (fun j => phaseLift (W j)) b y) t
  rw [← c1, ← c2]
  congr 1
  funext j
  simp only [physical, Pi.add_apply, (phaseLift_spec _).2, AddCircle.coe_add]
  rfl

/-- Scaling of two-sided heights by the shift. -/
theorem torusHeight_shift (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (V : PhaseSpace) (t : ℝ) :
    torusHeight b lam V t = lam * torusHeight b lam (phaseShift V) (b * t) := by
  have b0 := (zero_lt_one.trans hb).ne'
  have := torusHeight_branch hb hs h1 V 0 (b * t)
  rw [add_zero, mul_div_cancel_left₀ _ b0, map_zero, add_zero, torusHeight_zero, mul_zero, zero_add] at this
  exact this

theorem torusHeight_shift_iter (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (n : ℕ) (V : PhaseSpace) (t : ℝ) :
    torusHeight b lam V t = lam ^ n * torusHeight b lam (phaseShift^[n] V) (b ^ n * t) := by
  induction n generalizing V t with
  | zero => simp
  | succ n ih =>
    rw [ih, torusHeight_shift hb hs h1 _ (b ^ n * t), Function.iterate_succ_apply']
    ring_nf

theorem abs_torusHeight_le (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (W : PhaseSpace) (u : ℝ), |u| ≤ 1 → |torusHeight b lam W u| ≤ B := by
  obtain ⟨B, Bp, hB⟩ := tent_height_unit_bound hb hs h1
  exact ⟨B, Bp, fun W u hu => by rw [torusHeight_eq_lift]; exact hB _ u hu⟩

/-- A past perturbation changes the height by a Lipschitz function. -/
theorem pastPert_lipschitz (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (V w : PhaseSpace)
    (fut : ∀ n : ℕ, w n = 0) :
    ∃ C : ℝ≥0, LipschitzWith C (fun t => torusHeight b lam (V + w) t - torusHeight b lam V t) := by
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  set q := (b * lam)⁻¹
  have q0 : 0 < q := inv_pos.mpr (mul_pos b0 l0)
  have q1 : q < 1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  have q1' : 0 < 1 - q := by linarith
  refine ⟨⟨2 * q / (1 - q), by positivity⟩, LipschitzWith.of_dist_le_mul fun t s => ?_⟩
  simp only [NNReal.coe_mk, Real.dist_eq]
  set term : PhaseSpace → ℤ → ℝ → ℝ := fun W j u => lam^j * (ctent (W j + ((b^j*u:ℝ):PhaseCircle)) - ctent (W j))
  have sm : ∀ W u, Summable (fun j => term W j u) := fun W u =>
    (summable_envelope hb hs h1 u).of_norm_bounded _ fun j => circle_increment_bound b0 l0 (W j) u j
  set e : ℤ → ℝ := fun j => (term (V + w) j t - term V j t) - (term (V + w) j s - term V j s)
  have se : Summable e := (((sm _ t).sub (sm _ t)).sub ((sm _ s).sub (sm _ s)))
  have diff : (torusHeight b lam (V + w) t - torusHeight b lam V t) -
      (torusHeight b lam (V + w) s - torusHeight b lam V s) = ∑' j, e j := by
    unfold torusHeight
    rw [← (sm _ t).tsum_sub (sm _ t), ← (sm _ s).tsum_sub (sm _ s), ← ((sm _ t).sub (sm _ t)).tsum_sub
      ((sm _ s).sub (sm _ s))]
  have zero : ∀ n : ℕ, e n = 0 := fun n => by
    simp only [e, term, Pi.add_apply, fut n, add_zero]; ring
  have one : ∀ (W : PhaseSpace) (j : ℤ), |term W j t - term W j s| ≤ lam ^ j * (b ^ j * |t - s|) := by
    intro W j
    simp only [term]
    rw [show lam ^ j * (ctent (W j + ((b^j*t:ℝ):PhaseCircle)) - ctent (W j)) -
        lam ^ j * (ctent (W j + ((b^j*s:ℝ):PhaseCircle)) - ctent (W j)) =
        lam ^ j * (ctent ((W j + ((b^j*s:ℝ):PhaseCircle)) + ((b^j*(t-s):ℝ):PhaseCircle)) -
          ctent (W j + ((b^j*s:ℝ):PhaseCircle))) by
      rw [add_assoc, ← AddCircle.coe_add, show b^j*s + b^j*(t-s) = b^j*t by ring]; ring,
      abs_mul, abs_of_pos (zpow_pos l0 j)]
    apply mul_le_mul_of_nonneg_left _ (zpow_pos l0 j).le
    refine (abs_ctent_sub_le _ _).trans ?_
    refine (QuotientAddGroup.norm_mk_le_norm).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos b0 j)]
  have neg : ∀ n : ℕ, |e (-(n+1:ℤ))| ≤ 2 * |t - s| * q ^ (n+1) := by
    intro n
    have h1' := one (V + w) (-(n+1:ℤ))
    have h2' := one V (-(n+1:ℤ))
    have pw : lam ^ (-(n+1:ℤ)) * b ^ (-(n+1:ℤ)) = q ^ (n+1) := by
      rw [← mul_zpow, mul_comm lam b, zpow_neg, show ((n:ℤ)+1) = ((n+1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_pow]
    calc |e (-(n+1:ℤ))| ≤ |term (V + w) (-(n+1:ℤ)) t - term (V + w) (-(n+1:ℤ)) s| +
          |term V (-(n+1:ℤ)) t - term V (-(n+1:ℤ)) s| := by
          simp only [e]
          rw [show term (V + w) (-(n+1:ℤ)) t - term V (-(n+1:ℤ)) t - (term (V + w) (-(n+1:ℤ)) s -
            term V (-(n+1:ℤ)) s) = (term (V + w) (-(n+1:ℤ)) t - term (V + w) (-(n+1:ℤ)) s) -
            (term V (-(n+1:ℤ)) t - term V (-(n+1:ℤ)) s) by ring]
          exact abs_sub _ _
      _ ≤ 2 * (lam ^ (-(n+1:ℤ)) * (b ^ (-(n+1:ℤ)) * |t - s|)) := by linarith
      _ = 2 * |t - s| * q ^ (n+1) := by rw [← pw]; ring
  have G : Summable (fun n : ℕ => 2 * |t - s| * q ^ (n+1)) :=
    ((summable_geometric_of_lt_one q0.le q1).mul_left (2 * |t - s| * q)).congr fun n => by ring
  have Dnat : Summable (fun n : ℕ => e n) := se.comp_injective Nat.cast_injective
  have Dneg : Summable (fun n : ℕ => e (-(n+1:ℤ))) :=
    se.comp_injective (i := fun n : ℕ => -((n:ℤ)+1)) (by intro i j h; dsimp at h; omega)
  rw [diff, tsum_of_nat_of_neg_add_one Dnat Dneg]
  simp only [zero, tsum_zero, zero_add]
  calc |∑' n : ℕ, e (-(n+1:ℤ))| ≤ ∑' n : ℕ, 2 * |t - s| * q ^ (n+1) := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm Dneg.norm).trans (Dneg.norm.tsum_le_tsum (fun n => ?_) G)
        rw [Real.norm_eq_abs]; exact neg n
    _ = 2 * q / (1 - q) * |t - s| := by
        rw [show (fun n : ℕ => 2 * |t - s| * q ^ (n+1)) = fun n => (2 * |t - s| * q) * q ^ n by
          funext n; ring, tsum_mul_left, tsum_geometric_of_lt_one q0.le q1]
        field_simp; ring

end Heights

/-! ### The cancelling alternative -/

section Cancel
variable {K : ℕ} [NeZero K] (P : ℤ[X])

theorem measurable_slopeMean {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    Measurable (fun T => lawMean (slopeLaw (K := K) P q T)) := by
  have mF : Measurable (fun z : PhaseSpace × (ℕ → Fin K) => pastSlopeAt q (z.1 + digitPhase P z.2)) :=
    (measurable_pastSlopeAt q0 q1).comp (measurable_fst.add ((measurable_digitPhase P).comp measurable_snd))
  have e : (fun T => lawMean (slopeLaw (K := K) P q T)) =
      fun T => ∫ u, pastSlopeAt q (T + digitPhase P u) ∂digitLaw K := by
    funext T
    unfold lawMean slopeLaw
    rw [integral_map (f := fun x : ℝ => x) (measurable_slopeFun P q0 q1 T).aemeasurable
      (Continuous.aestronglyMeasurable continuous_id)]
    rfl
  rw [e]
  exact (mF.stronglyMeasurable.integral_prod_right' (ν := digitLaw K)).measurable

theorem shiftedUnit_mem {b : ℝ} (hb : b ≠ 0) (prim : P.IsPrimitive) (irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (root : aeval b P = 0) (p0 : P.coeff 0 ≠ 0) (h2 : 2 ≤ K) (p : ℕ × ℕ) :
    shiftedUnit P h2 p ∈ orbitGroup b := by
  apply relations_mem_orbitGroup hb prim irr root
  intro m
  have := relationPhase_relation P p0 (fun k _ => ((unitDigits h2 p.2 k : ℕ) : ℤ)) (m - p.1)
  rw [← this]
  apply Finset.sum_congr rfl; intro i _
  simp only [shiftedUnit, backShift]
  congr 2; ring

theorem unitSum_mem {b : ℝ} (hb : b ≠ 0) (prim : P.IsPrimitive) (irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (root : aeval b P = 0) (p0 : P.coeff 0 ≠ 0) (h2 : 2 ≤ K) (l : List (Bool × ℕ × ℕ)) :
    unitSum P h2 l ∈ orbitGroup b := by
  induction l with
  | nil => exact (orbitGroup b).zero_mem
  | cons x l ih =>
    rw [unitSum_cons]
    apply (orbitGroup b).add_mem _ ih
    split_ifs
    · exact shiftedUnit_mem P hb prim irr root p0 h2 x.2
    · exact (orbitGroup b).neg_mem (shiftedUnit_mem P hb prim irr root p0 h2 x.2)

variable {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)

include hb hs h1 in
/-- Zero variance makes past slopes invariant under each digit phase. -/
theorem slope_invariant_of_var_zero (p0 : P.coeff 0 ≠ 0) (hK : K = (P.coeff 0).natAbs)
    (phys : ∀ u : ℕ → Fin K, digitPhase P u ∈ orbitGroup b)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (hzero : ∀ᵐ T ∂(η : Measure PhaseSpace), slopeVar (K := K) P (b*lam)⁻¹ T = 0) (a : ℕ → Fin K) :
    ∀ᵐ V ∂(η : Measure PhaseSpace), pastSlopeAt (b*lam)⁻¹ (V + digitPhase P a) = pastSlopeAt (b*lam)⁻¹ V := by
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  set q := (b * lam)⁻¹
  have q0 : 0 < q := inv_pos.mpr (mul_pos b0 l0)
  have q1 : q < 1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  set m := fun T => lawMean (slopeLaw (K := K) P q T)
  have mm : Measurable m := measurable_slopeMean P q0.le q1
  have hm : ∀ T (a : ℕ → Fin K), m (T + digitPhase P a) = m T := fun T a => by
    simp only [m]; rw [slopeLaw_add P q0.le q1 p0 hK]
  set E := {W : PhaseSpace | pastSlopeAt q W ≠ m W}
  have mE : MeasurableSet E := (measurableSet_eq_fun (measurable_pastSlopeAt q0.le q1) mm).compl
  have mT : Measurable (fun z : PhaseSpace × (ℕ → Fin K) => z.1 + digitPhase P z.2) :=
    measurable_fst.add ((measurable_digitPhase P).comp measurable_snd)
  have inner : ∀ᵐ V ∂(η : Measure PhaseSpace), ∀ᵐ u ∂digitLaw K, V + digitPhase P u ∉ E := by
    filter_upwards [hzero] with V hV
    filter_upwards [slope_ae_const_of_var_zero P q0.le q1 hV] with u hu
    simp only [E, mem_setOf_eq, not_not]
    rw [hm V u]; exact hu
  have prod0 : ((η : Measure PhaseSpace).prod (digitLaw K)) ((fun z => z.1 + digitPhase P z.2) ⁻¹' E) = 0 := by
    rw [Measure.measure_prod_null (mT mE)]
    filter_upwards [inner] with V hV
    exact measure_zero_iff_ae_nmem.2 hV
  have ηE : (η : Measure PhaseSpace) E = 0 := by
    rw [Measure.prod_apply_symm (mT mE)] at prod0
    have : ∀ u : ℕ → Fin K, (η : Measure PhaseSpace) ((fun V => (V, u)) ⁻¹'
        ((fun z : PhaseSpace × (ℕ → Fin K) => z.1 + digitPhase P z.2) ⁻¹' E)) = (η : Measure PhaseSpace) E := by
      intro u
      exact (stat.2 ⟨digitPhase P u, phys u⟩).measure_preimage mE.nullMeasurableSet
    simp only [this, lintegral_const, measure_univ, mul_one] at prod0
    exact prod0
  have e1 : ∀ᵐ V ∂(η : Measure PhaseSpace), V ∉ E := measure_zero_iff_ae_nmem.1 ηE
  have e2 : ∀ᵐ V ∂(η : Measure PhaseSpace), V + digitPhase P a ∉ E :=
    (stat.2 ⟨digitPhase P a, phys a⟩).quasiMeasurePreserving.ae e1
  filter_upwards [e1, e2] with V h1' h2'
  simp only [E, mem_setOf_eq, not_not] at h1' h2'
  rw [h2', hm V a, ← h1']

include hb hs h1 in
/-- Zero variance makes the heights invariant under each digit phase. -/
theorem height_invariant_of_var_zero (p0 : P.coeff 0 ≠ 0) (hK : K = (P.coeff 0).natAbs)
    (phys : ∀ u : ℕ → Fin K, digitPhase P u ∈ orbitGroup b)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (hzero : ∀ᵐ T ∂(η : Measure PhaseSpace), slopeVar (K := K) P (b*lam)⁻¹ T = 0) (a : ℕ → Fin K) :
    ∀ᵐ V ∂(η : Measure PhaseSpace), ∀ t, torusHeight b lam (V + digitPhase P a) t = torusHeight b lam V t := by
  set w := digitPhase P a
  have fut : ∀ n : ℕ, w n = 0 := fun n => rfl
  set G := {V' : PhaseSpace | HasDerivAt (fun h => torusHeight b lam (V'+w) h - torusHeight b lam V' h)
      (pastSlopeAt (b*lam)⁻¹ (V'+w) - pastSlopeAt (b*lam)⁻¹ V') 0 ∧
      pastSlopeAt (b*lam)⁻¹ (V'+w) = pastSlopeAt (b*lam)⁻¹ V'}
  have hG : ∀ᵐ V' ∂(η : Measure PhaseSpace), V' ∈ G :=
    (pastPert_derivative hb hs h1 η stat (phys a) fut).and
      (slope_invariant_of_var_zero P hb hs h1 p0 hK phys η stat hzero a)
  set N := toMeasurable (η : Measure PhaseSpace) Gᶜ
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : (η : Measure PhaseSpace) N = 0 := by rw [measure_toMeasurable]; exact hG
  have cO : Continuous (translationOrbit b) :=
    continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  have mS : Measurable (fun z : PhaseSpace × ℝ => z.1 + translationOrbit b z.2) :=
    measurable_fst.add (cO.measurable.comp measurable_snd)
  have orbitMem : ∀ y, translationOrbit b y ∈ orbitGroup b := fun y =>
    (translationOrbit b).range.le_topologicalClosure ⟨y, rfl⟩
  have prod0 : ((η : Measure PhaseSpace).prod volume) ((fun z : PhaseSpace × ℝ => z.1 + translationOrbit b z.2) ⁻¹' N) = 0 := by
    rw [Measure.prod_apply_symm (mS mN)]
    have : ∀ y : ℝ, (η : Measure PhaseSpace) ((fun V => (V, y)) ⁻¹'
        ((fun z : PhaseSpace × ℝ => z.1 + translationOrbit b z.2) ⁻¹' N)) = 0 := by
      intro y
      change (η : Measure PhaseSpace) ((fun V => V + translationOrbit b y) ⁻¹' N) = 0
      rw [(stat.2 ⟨translationOrbit b y, orbitMem y⟩).measure_preimage mN.nullMeasurableSet, hN]
    simp [this]
  have ae2 := Measure.ae_ae_of_ae_prod (measure_zero_iff_ae_nmem.1 prod0)
  filter_upwards [ae2] with V hV
  intro t
  obtain ⟨C, lip⟩ := pastPert_lipschitz hb hs h1 V w fut
  set D := fun s => torusHeight b lam (V + w) s - torusHeight b lam V s
  set S := {y : ℝ | V + translationOrbit b y ∈ Nᶜ}
  have mS' : MeasurableSet S := mN.compl.preimage (measurable_const.add cO.measurable)
  have null : volume Sᶜ = 0 := by
    have : Sᶜ = {y : ℝ | V + translationOrbit b y ∈ N} := by ext y; simp [S]
    rw [this]; exact measure_zero_iff_ae_nmem.2 hV
  have deriv : ∀ y ∈ S, HasDerivAt D 0 y := by
    intro y hy
    have hG' : V + translationOrbit b y ∈ G := by
      by_contra h; exact hy (subset_toMeasurable _ _ h)
    obtain ⟨hd, heq⟩ := hG'
    rw [heq, sub_self] at hd
    set g := fun h => torusHeight b lam (V + translationOrbit b y + w) h -
      torusHeight b lam (V + translationOrbit b y) h
    have eq : D = fun x => g (x - y) + D y := by
      funext x
      simp only [g, D]
      rw [show V + translationOrbit b y + w = (V + w) + translationOrbit b y by abel,
        torusHeight_cocycle hb hs h1, torusHeight_cocycle hb hs h1, add_sub_cancel]
      ring
    rw [eq]
    have := (HasDerivAt.comp_sub_const y y (by rw [sub_self]; exact hd)).add_const (D y)
    simpa using this
  have := eq_of_lipschitz_deriv_zero lip mS' deriv null t 0
  simp only [D, torusHeight_zero, sub_zero] at this
  linarith

include hb hs h1 in
/-- Zero variance makes the heights invariant under every shifted unit digit phase. -/
theorem height_invariant_shifted (p0 : P.coeff 0 ≠ 0) (hK : K = (P.coeff 0).natAbs) (h2 : 2 ≤ K)
    (phys : ∀ u : ℕ → Fin K, digitPhase P u ∈ orbitGroup b)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (hzero : ∀ᵐ T ∂(η : Measure PhaseSpace), slopeVar (K := K) P (b*lam)⁻¹ T = 0) (p : ℕ × ℕ) :
    ∀ᵐ V ∂(η : Measure PhaseSpace), ∀ t,
      torusHeight b lam (V + shiftedUnit P h2 p) t = torusHeight b lam V t := by
  have good := height_invariant_of_var_zero P hb hs h1 p0 hK phys η stat hzero (unitDigits h2 p.2)
  have shifted := (stat.1.iterate p.1).quasiMeasurePreserving.ae good
  filter_upwards [shifted] with V hV t
  rw [torusHeight_shift_iter hb hs h1 p.1 (V + shiftedUnit P h2 p) t,
    torusHeight_shift_iter hb hs h1 p.1 V t, phaseShift_iterate_add]
  simp only [shiftedUnit]
  rw [phaseShift_iterate_backShift, hV]

include hb hs h1 in
/-- Zero variance makes the heights invariant under all physical translations. -/
theorem height_translation_invariant (prim : P.IsPrimitive) (irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (root : aeval b P = 0) (hK2 : 2 ≤ (P.coeff 0).natAbs) (hK : K = (P.coeff 0).natAbs)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (hzero : ∀ᵐ T ∂(η : Measure PhaseSpace), slopeVar (K := K) P (b*lam)⁻¹ T = 0) :
    ∀ᵐ V ∂(η : Measure PhaseSpace), ∀ s t,
      torusHeight b lam (V + translationOrbit b s) t = torusHeight b lam V t := by
  have b0 := zero_lt_one.trans hb
  have p0 : P.coeff 0 ≠ 0 := by intro h; simp [h] at hK2
  have h2 : 2 ≤ K := hK ▸ hK2
  have phys : ∀ u : ℕ → Fin K, digitPhase P u ∈ orbitGroup b := fun u =>
    relations_mem_orbitGroup b0.ne' prim irr root (relationPhase_relation P p0 _)
  set G0 := {V : PhaseSpace | ∀ p : ℕ × ℕ, ∀ t,
    torusHeight b lam (V + shiftedUnit P h2 p) t = torusHeight b lam V t}
  have hG0 : ∀ᵐ V ∂(η : Measure PhaseSpace), V ∈ G0 := by
    simp only [G0, mem_setOf_eq]
    rw [ae_all_iff]; intro p
    exact height_invariant_shifted P hb hs h1 p0 hK h2 phys η stat hzero p
  have hGood : ∀ᵐ V ∂(η : Measure PhaseSpace), ∀ l : List (Bool × ℕ × ℕ), V + unitSum P h2 l ∈ G0 := by
    rw [ae_all_iff]; intro l
    exact (stat.2 ⟨unitSum P h2 l, unitSum_mem P b0.ne' prim irr root p0 h2 l⟩).quasiMeasurePreserving.ae hG0
  filter_upwards [hGood] with V hV
  -- invariance along all signed sums
  have lists : ∀ l t, torusHeight b lam (V + unitSum P h2 l) t = torusHeight b lam V t := by
    intro l
    induction l with
    | nil => intro t; simp [unitSum_nil]
    | cons x l ih =>
      intro t
      rw [unitSum_cons]
      split_ifs with hx
      · rw [show V + (shiftedUnit P h2 x.2 + unitSum P h2 l) = (V + unitSum P h2 l) + shiftedUnit P h2 x.2 by abel,
          hV l x.2 t, ih t]
      · have W := hV ((false, x.2) :: l) x.2 t
        rw [unitSum_cons] at W
        simp only [Bool.false_eq_true, if_false] at W
        rw [show V + (-shiftedUnit P h2 x.2 + unitSum P h2 l) + shiftedUnit P h2 x.2 =
          V + unitSum P h2 l by abel, ih t] at W
        exact W.symm
  intro s t
  have closed : IsClosed {g : PhaseSpace | torusHeight b lam (V + g) t = torusHeight b lam V t} :=
    isClosed_eq ((continuous_torusHeight_phase hb hs h1 t).comp (continuous_const.add continuous_id))
      continuous_const
  have sub : range (unitSum P h2) ⊆ {g : PhaseSpace | torusHeight b lam (V + g) t = torusHeight b lam V t} := by
    rintro _ ⟨l, rfl⟩; exact lists l t
  exact closure_minimal sub closed (translation_mem_closure_unitSum b0.ne' prim irr root hK2 h2 s)

include hb hs h1 in
/-- A translation invariant phase has identically zero height. -/
theorem height_zero_of_translation_invariant (V : PhaseSpace)
    (inv : ∀ s t, torusHeight b lam (V + translationOrbit b s) t = torusHeight b lam V t) :
    ∀ t, torusHeight b lam V t = 0 := by
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  set F := torusHeight b lam V
  have add : ∀ s t, F (s + t) = F s + F t := by
    intro s t
    have := torusHeight_cocycle hb hs h1 V s t
    rw [inv] at this; simp only [F]; linarith
  have nat : ∀ (N : ℕ) x, F (N * x) = N * F x := by
    intro N x
    induction N with
    | zero => simp [F, torusHeight_zero]
    | succ N ih => rw [Nat.cast_succ, add_mul, add_mul, one_mul, add, ih, one_mul]
  obtain ⟨B, Bp, hB⟩ := abs_torusHeight_le hb hs h1
  have scale : ∀ (n : ℕ) (x : ℝ), |x| ≤ b ^ n → |F x| ≤ (lam ^ n)⁻¹ * B := by
    intro n x hx
    have bn : 0 < b ^ n := pow_pos b0 n
    have e := torusHeight_shift_iter hb hs h1 n (backShift n V) (x / b ^ n)
    rw [phaseShift_iterate_backShift, mul_div_cancel₀ _ bn.ne'] at e
    have hu : |x / b ^ n| ≤ 1 := by rw [abs_div, abs_of_pos bn, div_le_one bn]; exact hx
    have := hB (backShift n V) _ hu
    rw [e, abs_mul, abs_of_pos (pow_pos l0 n)] at this
    rw [le_inv_mul_iff₀ (pow_pos l0 n)]
    exact this
  have small : ∀ x, |x| ≤ 1 → F x = 0 := by
    intro x hx
    set q := (b * lam)⁻¹
    have q0 : 0 < q := inv_pos.mpr (mul_pos b0 l0)
    have q1 : q < 1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
    have bound : ∀ n : ℕ, |F x| ≤ 2 * B * q ^ n := by
      intro n
      have bn1 : 1 ≤ b ^ n := one_le_pow₀ hb.le
      set N := ⌊b ^ n⌋₊
      have N1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast bn1)
      have Nle : (N:ℝ) ≤ b ^ n := Nat.floor_le (by positivity)
      have Nge : b ^ n ≤ 2 * N := by
        have := Nat.lt_floor_add_one (b ^ n)
        have : (1:ℝ) ≤ N := by exact_mod_cast N1
        linarith
      have hNx : |(N:ℝ) * x| ≤ b ^ n := by
        rw [abs_mul, Nat.abs_cast]
        calc (N:ℝ) * |x| ≤ N * 1 := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
          _ ≤ b ^ n := by rw [mul_one]; exact Nle
      have := scale n _ hNx
      rw [nat, abs_mul, Nat.abs_cast] at this
      have Np : (0:ℝ) < N := by exact_mod_cast N1
      have q_eq : q ^ n = (lam ^ n)⁻¹ * (b ^ n)⁻¹ := by
        simp only [q, inv_pow, mul_pow]; ring
      rw [q_eq]
      calc |F x| ≤ (lam ^ n)⁻¹ * B / N := by rw [le_div_iff₀ Np, mul_comm]; exact this
        _ ≤ (lam ^ n)⁻¹ * B / (b ^ n / 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
        _ = 2 * B * ((lam ^ n)⁻¹ * (b ^ n)⁻¹) := by field_simp; ring
    have lim : Tendsto (fun n : ℕ => 2 * B * q ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).const_mul (2 * B)
    have : |F x| ≤ 0 := ge_of_tendsto' lim bound
    exact abs_nonpos_iff.1 this
  intro t
  set M := ⌈|t|⌉₊ + 1
  have Mp : (0:ℝ) < M := by positivity
  have ht : |t / M| ≤ 1 := by
    rw [abs_div, Nat.abs_cast, div_le_one Mp]
    have := Nat.le_ceil |t|; push_cast [M]; linarith
  have := nat M (t / M)
  rw [mul_div_cancel₀ _ Mp.ne', small _ ht, mul_zero] at this
  exact this

include hb hs h1 in
/-- **The cancelling alternative is excluded.** Under `NoCancel`, the variance of the
slope law cannot vanish almost surely. -/
theorem not_var_zero [NoCancel b lam] (prim : P.IsPrimitive) (irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (root : aeval b P = 0) (hK2 : 2 ≤ (P.coeff 0).natAbs) (hK : K = (P.coeff 0).natAbs)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (hzero : ∀ᵐ T ∂(η : Measure PhaseSpace), slopeVar (K := K) P (b*lam)⁻¹ T = 0) : False := by
  obtain ⟨V, hV⟩ := (height_translation_invariant P hb hs h1 prim irr root hK2 hK η stat hzero).exists
  have zero := height_zero_of_translation_invariant hb hs h1 V hV
  obtain ⟨t, ht⟩ := NoCancel.out (b := b) (lam := lam) (fun j => phaseLift (V j))
  apply ht
  rw [← torusHeight_eq_lift]
  exact zero t

end Cancel

set_option maxHeartbeats 800000 in
/-- **Height one at a base with `|P(0)| ≥ 2`** for piecewise affine profiles without
cancelling phases. -/
theorem nonunit_ergodic_height_one {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    {P : ℤ[X]} (prim : P.IsPrimitive) (irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (root : aeval b P = 0) (hK2 : 2 ≤ (P.coeff 0).natAbs)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    HeightOneForLaw b lam η ∧
      ∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs h1 V) 1 := by
  set K := (P.coeff 0).natAbs
  haveI : NeZero K := ⟨by omega⟩
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  set q := (b*lam)⁻¹
  have q0 : 0 < q := inv_pos.mpr (mul_pos b0 l0)
  have q1 : q < 1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  have p0 : P.coeff 0 ≠ 0 := by intro h; simp [K, h] at hK2
  have phys : ∀ u : ℕ → Fin K, digitPhase P u ∈ orbitGroup b := fun u =>
    relations_mem_orbitGroup b0.ne' prim irr root (relationPhase_relation P p0 _)
  rcases slopeVar_dichotomy (K := K) P q0.le q1 q0 η stat erg with hpos | hzero
  · let A (p : PhaseSpace × (ℕ → Fin K)) := pastSlopeAt q (p.1 + digitPhase P p.2) - pastSlopeAt q p.1
    have mZ := measurable_pastSlopeAt q0.le q1
    have mA : Measurable A :=
      (mZ.comp (measurable_fst.add ((measurable_digitPhase P).comp measurable_snd))).sub (mZ.comp measurable_fst)
    apply height_one_of_supported_perturbations hb hs h1 η stat erg (digitLaw K) (digitPhase P) phys mA
    · exact Eventually.of_forall fun u => pastPert_derivative hb hs h1 η stat (phys u) (fun n => rfl)
    · exact nonunit_dir_of_pos P q0 q1 p0 rfl phys η stat erg hpos
  · exact (not_var_zero (K := K) P hb hs h1 prim irr root hK2 rfl η stat hzero).elim

end Prof
end Takagi
