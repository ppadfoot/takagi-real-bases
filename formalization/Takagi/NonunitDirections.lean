import Takagi.NonunitPhases
import Takagi.DirectionMoments
import Takagi.ConjugateDirectionLaw

/-! # Sign-controlled past phases at a non-unit algebraic base

Let `P` be the primitive minimal relation of `b` with `|P(0)| ≥ 2`. Going
backwards in time, each relation leaves `|p₀|` equally spaced choices for the
newest past coordinate, and among them both tent slopes occur. Choosing the
slope `+1` at all levels except a sparse arithmetic progression, where the
slope is a fair sign, turns the past slope into a constant plus a separated
signed digit series. Its law has Fourier moments, and lies in the essential
support of the past slopes of the physical digit phases. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric Polynomial
open scoped ENNReal Topology

/-! ## Selecting the slope at one level -/

/-- A digit in `[0, |p₀|)` placing `v + (y + j)/p₀` in a prescribed half period. -/
def selectDigit (p0 : ℤ) (v y : ℝ) (s : Bool) : ℤ :=
  (Int.sign p0 * ⌈((if s then 0 else 1/2) - (v + y / p0)) * p0.natAbs⌉) % (p0.natAbs : ℤ)

theorem selectDigit_spec {p0 : ℤ} (hK : 2 ≤ p0.natAbs) (v y : ℝ) (s : Bool) :
    0 ≤ selectDigit p0 v y s ∧ selectDigit p0 v y s < p0.natAbs ∧
      tentSlope (v + (y + selectDigit p0 v y s) / p0) = if s then 1 else -1 := by
  have Kpos : (0:ℤ) < p0.natAbs := by omega
  have p0ne : p0 ≠ 0 := by intro h; simp [h] at hK
  set K : ℤ := (p0.natAbs : ℤ)
  set ε : ℤ := Int.sign p0
  set t0 : ℝ := if s then 0 else 1/2
  set a : ℝ := v + y / p0
  set m : ℤ := ⌈(t0 - a) * p0.natAbs⌉
  have hεK : ε * p0 = K := by
    rcases lt_trichotomy p0 0 with h | h | h
    · simp only [ε, K, Int.sign_eq_neg_one_of_neg h]; omega
    · exact absurd h p0ne
    · simp only [ε, K, Int.sign_eq_one_of_pos h]; omega
  have hε2 : ε * ε = 1 := by
    rcases Int.sign_trichotomy p0 with h | h | h
    · simp [ε, h]
    · exact absurd (Int.sign_eq_zero_iff_zero.1 h) p0ne
    · simp [ε, h]
  refine ⟨Int.emod_nonneg _ Kpos.ne', Int.emod_lt_of_pos _ Kpos, ?_⟩
  have Kr : (K:ℝ) = p0.natAbs := by simp only [K, Int.cast_natCast]
  have Kr0 : (0:ℝ) < K := by exact_mod_cast Kpos
  have p0r : (p0:ℝ) ≠ 0 := by exact_mod_cast p0ne
  have εp : (ε:ℝ) * p0 = K := by exact_mod_cast hεK
  have εε : (ε:ℝ) * ε = 1 := by exact_mod_cast hε2
  -- the digit is `ε m` reduced modulo `K`
  have dig : (selectDigit p0 v y s : ℝ) = ε * m - K * ((ε * m) / K : ℤ) := by
    have := Int.emod_def (ε * m) K
    simp only [selectDigit] at this ⊢
    rw [this]; push_cast; ring
  set n : ℤ := (ε * m) / K
  have e1 : (ε:ℝ) / p0 = 1 / K := by
    rw [div_eq_div_iff p0r Kr0.ne', ← εp]; linear_combination (p0:ℝ) * εε
  have e2 : (K:ℝ) / p0 = ε := by rw [div_eq_iff p0r, ← εp]
  have key : v + (y + selectDigit p0 v y s) / p0 = (a + m / K) + ((-(ε * n) : ℤ) : ℝ) := by
    rw [dig]
    have : (y + ((ε:ℝ) * m - K * n)) / p0 = y / p0 + ((ε:ℝ) / p0) * m - ((K:ℝ) / p0) * n := by ring
    rw [this, e1, e2]; simp only [a]; push_cast; ring
  have shift := tentSlope_add_int (a + m / K) (-(ε * n))
  rw [key, shift]
  have lo : t0 ≤ a + m / K := by
    have := Int.le_ceil ((t0 - a) * p0.natAbs)
    rw [← Kr] at this
    have : t0 - a ≤ m / K := by rw [le_div_iff₀ Kr0]; exact this
    linarith
  have hi : a + m / K < t0 + 1 / K := by
    have := Int.ceil_lt_add_one ((t0 - a) * p0.natAbs)
    rw [← Kr] at this
    have : (m:ℝ) / K < t0 - a + 1 / K := by
      rw [div_lt_iff₀ Kr0, add_mul, one_div_mul_cancel Kr0.ne']; exact this
    linarith
  have half : 1 / (K:ℝ) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (2:ℝ) ≤ p0.natAbs := by exact_mod_cast hK
    rwa [Kr]
  unfold tentSlope
  cases s
  · simp only [t0, if_false, Bool.false_eq_true] at lo hi ⊢
    have : ⌊2 * (a + m / K)⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; norm_num
  · simp only [t0, if_true] at lo hi ⊢
    have : ⌊2 * (a + m / K)⌋ = 0 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; norm_num

/-! ## Realized digits -/

theorem relationLift_realized (P : ℤ[X]) (c c' : ℕ → ℝ → ℤ)
    (hc' : ∀ k y, c' k y = c k (relationKnown P c k)) : ∀ m, relationLift P c m = relationLift P c' m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | k
    · simp [relationLift]
    · have known : relationKnown P c k = relationKnown P c' k := by
        unfold relationKnown
        congr 1; apply Finset.sum_congr rfl; intro i _
        split_ifs with hi
        · rw [ih (k - i) (by omega)]
        · rfl
      rw [relationLift_succ, relationLift_succ, ← known, hc']

/-- Two choice functions with the same values before `n` give the same lifts up to `n`. -/
theorem relationLift_congr (P : ℤ[X]) {c c' : ℕ → ℝ → ℤ} {n : ℕ} (h : ∀ k < n, ∀ y, c k y = c' k y) :
    ∀ m ≤ n, relationLift P c m = relationLift P c' m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases m with _ | k
    · simp [relationLift]
    · have known : relationKnown P c k = relationKnown P c' k := by
        unfold relationKnown
        congr 1; apply Finset.sum_congr rfl; intro i _
        split_ifs with hi
        · rw [ih (k - i) (by omega) (by omega)]
        · rfl
      rw [relationLift_succ, relationLift_succ, known, h k (by omega)]

/-- The physical past phase of a digit sequence. -/
def digitPhase (P : ℤ[X]) {K : ℕ} (u : ℕ → Fin K) : PhaseSpace :=
  relationPhase P (fun k _ => ((u k : ℕ) : ℤ))

/-- The target slope: `+1` off the progression `L ℕ`, the sign of `e` on it. -/
def signTarget (L : ℕ) (e : ℕ → Fin 2) (k : ℕ) : Bool := if L ∣ k then decide (e (k / L) = 0) else true

/-- The slope-controlling choice at the phase `V`. -/
def signedChoice (P : ℤ[X]) (V : PhaseSpace) (L : ℕ) (e : ℕ → Fin 2) : ℕ → ℝ → ℤ :=
  fun k y => selectDigit (P.coeff 0) (phaseLift (V (Int.negSucc k))) y (signTarget L e k)

/-- The realized digits of the slope-controlling choice. -/
def signedDigits (P : ℤ[X]) (hK : 2 ≤ (P.coeff 0).natAbs) (V : PhaseSpace) (L : ℕ) (e : ℕ → Fin 2) :
    ℕ → Fin (P.coeff 0).natAbs := fun k =>
  ⟨(signedChoice P V L e k (relationKnown P (signedChoice P V L e) k)).toNat, by
    have h := selectDigit_spec hK (phaseLift (V (Int.negSucc k))) (relationKnown P (signedChoice P V L e) k)
      (signTarget L e k)
    have : (signedChoice P V L e k (relationKnown P (signedChoice P V L e) k)) < (P.coeff 0).natAbs := h.2.1
    omega⟩

theorem digitPhase_signedDigits (P : ℤ[X]) (hK : 2 ≤ (P.coeff 0).natAbs) (V : PhaseSpace) (L : ℕ)
    (e : ℕ → Fin 2) : digitPhase P (signedDigits P hK V L e) = relationPhase P (signedChoice P V L e) := by
  have lifts : ∀ m, relationLift P (fun k _ => (((signedDigits P hK V L e) k : ℕ) : ℤ)) m =
      relationLift P (signedChoice P V L e) m := by
    intro m
    symm
    apply relationLift_realized P (signedChoice P V L e)
    intro k y
    have h := selectDigit_spec hK (phaseLift (V (Int.negSucc k))) (relationKnown P (signedChoice P V L e) k)
      (signTarget L e k)
    simp only [signedDigits, Fin.val_mk]
    exact Int.toNat_of_nonneg h.1
  funext j
  rcases j with n | n
  · rfl
  · simp only [digitPhase, relationPhase, lifts]

/-! ## The past slope of the controlled phase -/

/-- The past slope of a phase. -/
def pastSlopeOf (q : ℝ) (W : PhaseSpace) : ℝ := pastSlopeValue q (fun j => phaseLift (W j))

theorem slope_of_shift (V W : PhaseSpace) (k : ℕ) (r : ℝ) (hW : W (Int.negSucc k) = (r : PhaseCircle)) :
    tentSlope (phaseLift ((V + W) (Int.negSucc k))) = tentSlope (phaseLift (V (Int.negSucc k)) + r) := by
  apply slope_of_circle_eq
  rw [(phaseLift_spec _).2, Pi.add_apply, hW, AddCircle.coe_add, (phaseLift_spec _).2]

theorem signed_level_slope (P : ℤ[X]) (hK : 2 ≤ (P.coeff 0).natAbs) (V : PhaseSpace) (L : ℕ)
    (e : ℕ → Fin 2) (k : ℕ) :
    tentSlope (phaseLift ((V + relationPhase P (signedChoice P V L e)) (Int.negSucc k))) =
      if signTarget L e k then 1 else -1 := by
  rw [slope_of_shift V _ k (relationLift P (signedChoice P V L e) (k+1)) rfl, relationLift_succ]
  exact (selectDigit_spec hK _ _ _).2.2

/-- Tail bound for past slopes agreeing on the first `M` levels. -/
theorem pastSlopeValue_close {q : ℝ} (hq : 0 < q) (h1 : q < 1) (U U' : ℤ → ℝ) (M : ℕ)
    (agree : ∀ k < M, tentSlope (U (Int.negSucc k)) = tentSlope (U' (Int.negSucc k))) :
    |pastSlopeValue q U - pastSlopeValue q U'| ≤ 2 * q ^ (M+1) / (1 - q) := by
  let f (W : ℤ → ℝ) (k : ℕ) := q^(k+1)*tentSlope (W (Int.negSucc k))
  have unit (W : ℤ → ℝ) (k : ℕ) : |tentSlope (W (Int.negSucc k))| = 1 := by
    simp [tentSlope, ← Real.norm_eq_abs, norm_zpow]
  have sum (W : ℤ → ℝ) : Summable (f W) := ((summable_geometric_of_lt_one hq.le h1).mul_right q).of_norm_bounded _
    (fun n => by simp [f,tentSlope,norm_mul,norm_zpow,pow_succ,Real.norm_of_nonneg (pow_nonneg hq.le _),Real.norm_of_nonneg hq.le])
  let d (k : ℕ) := f U k - f U' k
  have sd : Summable d := (sum U).sub (sum U')
  have dle (k : ℕ) : |d k| ≤ 2 * q^(k+1) := by
    simp only [d, f, ← mul_sub, abs_mul, abs_pow, abs_of_pos hq]
    have := abs_sub (tentSlope (U (Int.negSucc k))) (tentSlope (U' (Int.negSucc k)))
    rw [unit, unit] at this
    nlinarith [pow_pos hq (k+1)]
  have diff : pastSlopeValue q U - pastSlopeValue q U' = ∑' k, d k := by
    unfold pastSlopeValue; rw [← (sum U).tsum_sub (sum U')]
  have head : ∑ k ∈ Finset.range M, d k = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [d, f, agree k (Finset.mem_range.1 hk)]
  rw [diff, ← sd.sum_add_tsum_nat_add M, head, zero_add]
  have S : Summable (fun k : ℕ => 2 * q ^ (k + M + 1)) :=
    ((summable_geometric_of_lt_one hq.le h1).mul_left (2 * q ^ (M+1))).congr (fun k => by ring)
  calc |∑' k, d (k + M)| ≤ ∑' k, ‖d (k + M)‖ := by
        rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm (S.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact dle _))
    _ ≤ ∑' k, 2 * q ^ (k + M + 1) := (S.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact dle _)).tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact dle _) S
    _ = 2 * q ^ (M+1) / (1 - q) := by
        rw [show (fun k : ℕ => 2 * q ^ (k + M + 1)) = (fun k : ℕ => (2 * q ^ (M+1)) * q ^ k) by
          funext k; ring, tsum_mul_left, tsum_geometric_of_lt_one hq.le h1]; ring

/-- The past slope of the controlled phase is a constant plus a sparse signed digit series. -/
theorem signed_slope_code {q : ℝ} (hq : 0 < q) (h1 : q < 1) {L : ℕ} (hL : 0 < L)
    (P : ℤ[X]) (hK : 2 ≤ (P.coeff 0).natAbs) (V : PhaseSpace) (e : ℕ → Fin 2) :
    pastSlopeOf q (V + relationPhase P (signedChoice P V L e)) =
      q / (1 - q) + q * (signedDigitCode (q^L) (fun _ => 1) e - signedDigitCode (q^L) (fun _ => 1) (fun _ => 0)) := by
  let W := V + relationPhase P (signedChoice P V L e)
  let f (k : ℕ) := q^(k+1)*tentSlope (phaseLift (W (Int.negSucc k)))
  let g (k : ℕ) := q^(k+1)
  have sg : Summable g := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le h1)
  have sf : Summable f := sg.of_norm_bounded _
    (fun n => by simp [f,g,tentSlope,norm_mul,norm_zpow,Real.norm_of_nonneg (pow_nonneg hq.le _)])
  let D (k : ℕ) := f k - g k
  have subset : Function.support D ⊆ range (fun n : ℕ => n*L) := by
    intro k hk
    by_contra miss
    have no : ¬L∣k := fun ⟨j,h⟩ => miss ⟨j,by simpa only [Nat.mul_comm] using h.symm⟩
    apply hk
    simp only [D, f, g]
    rw [signed_level_slope P hK V L e k]
    simp [signTarget, no]
  have inj : Function.Injective (fun n : ℕ => n*L) := fun _ _ h => Nat.eq_of_mul_eq_mul_right hL h
  have id (n : ℕ) : D (n*L) = q*((q^L)^n*1*digitSign (e n)-(q^L)^n*1*digitSign 0) := by
    have div : n*L/L=n := Nat.mul_div_cancel _ hL
    have mul : q^(n*L+1)=q*(q^L)^n := by rw [pow_succ,←pow_mul,Nat.mul_comm]; ring
    simp only [D, f, g]
    rw [signed_level_slope P hK V L e (n*L)]
    simp only [signTarget, Nat.dvd_mul_left, if_true, div, mul]
    by_cases zero : e n = 0
    · simp [zero, digitSign]
    · simp [zero, digitSign]; ring
  have sp := pow_lt_one₀ hq.le h1 hL.ne'
  have unit (n : ℕ) : |(fun _ : ℕ => (1:ℝ)) n| = 1 := by simp
  have total : ∑' k, g k = q / (1 - q) := by
    simp only [g, pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hq.le h1]; field_simp
  change (∑' k, f k) = _
  rw [show (∑' k, f k) = (∑' k, g k) + ∑' k, D k by
    rw [← sg.tsum_add (sf.sub sg)]; congr 1; funext k; simp [D], total]
  congr 1
  rw [← inj.tsum_eq subset]
  change (∑' n, D (n*L))=_
  simp_rw [id]
  unfold signedDigitCode
  rw [tsum_mul_left,(summable_signedDigit (pow_nonneg hq.le _) sp unit e).tsum_sub
    (summable_signedDigit (pow_nonneg hq.le _) sp unit (fun _ => 0))]

/-! ## Fourier moments and support -/

theorem fourierMoments_signedCode {q : ℝ} (hq : 0<q) (h1 : q<1) {L : ℕ} (pos : 0<L) (lt : q^L<1/2)
    (C : ℝ) : FourierMoments (flipLaw.map (fun e => C + q * (signedDigitCode (q^L) (fun _ => 1) e -
      signedDigitCode (q^L) (fun _ => 1) (fun _ => 0)))) := by
  set p := q ^ L
  have p0 : 0 < p := pow_pos hq L
  have p1 : p < 1 := by linarith
  let s (_ : ℕ) : ℝ := 1
  have unit (n : ℕ) : |s n| = 1 := by simp [s]
  let g (v : FlipAddress) := C + q * (signedDigitCode p s v - signedDigitCode p s (fun _ => 0))
  have mg : Measurable g := (continuous_const.add (continuous_const.mul
    ((continuous_signedDigitCode p0.le p1 unit).sub continuous_const))).measurable
  change FourierMoments ((digitLaw 2).map g)
  have q1 : 0 < 1 - p := by linarith
  have e (v w : FlipAddress) : g v - g w = q * (signedDigitCode p s v - signedDigitCode p s w) := by
    simp only [g]; ring
  apply fourierMoments_of_digits le_rfl g mg (D := q * (2 / (1 - p))) (g := q * (2 * (1 - 2 * p) / (1 - p)))
    (by positivity) (by have : 0 < 1 - 2 * p := by linarith
                        positivity) p0 p1
  · intro k v w hvw
    have := (signedDigitCode_bounds p0 lt unit k v w hvw).1
    rw [e, abs_mul, abs_of_pos hq, mul_assoc]
    exact mul_le_mul_of_nonneg_left this hq.le
  · intro k v w hvw hk
    have := (signedDigitCode_bounds p0 lt unit k v w hvw).2 hk
    rw [e, abs_mul, abs_of_pos hq, mul_assoc]
    exact mul_le_mul_of_nonneg_left this hq.le

/-- Lifts of digit phases depend only on the corresponding prefix. -/
theorem digitPhase_agree (P : ℤ[X]) {K : ℕ} {u u' : ℕ → Fin K} {M : ℕ} (h : ∀ k < M, u k = u' k)
    (k : ℕ) (hk : k < M) : digitPhase P u (Int.negSucc k) = digitPhase P u' (Int.negSucc k) := by
  simp only [digitPhase, relationPhase]
  rw [relationLift_congr P (n := M) (fun i hi _ => by rw [h i hi]) (k+1) hk]

/-- Every past slope of a digit phase lies in the essential support of the
past slopes of digit phases under the uniform digit law. -/
theorem digit_slope_support {q : ℝ} (hq : 0 < q) (h1 : q < 1) (P : ℤ[X]) {K : ℕ} [NeZero K]
    (V : PhaseSpace) (mA : Measurable (fun u : ℕ → Fin K => pastSlopeOf q (V + digitPhase P u)))
    (u₀ : ℕ → Fin K) (c : ℝ) :
    ∀ s ∈ 𝓝 (pastSlopeOf q (V + digitPhase P u₀) - c),
      ((digitLaw K).map (fun u => pastSlopeOf q (V + digitPhase P u) - c)) s ≠ 0 := by
  intro s hs
  obtain ⟨r, rp, hr⟩ := Metric.mem_nhds_iff.1 hs
  have lim : Tendsto (fun M : ℕ => 2 * q ^ (M+1) / (1 - q)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).comp (tendsto_add_atTop_nat 1)).const_mul (2 / (1 - q))
    simp only [mul_zero] at this
    exact this.congr (fun M => by simp only [Function.comp]; ring)
  obtain ⟨M, hM⟩ := (lim.eventually (gt_mem_nhds rp)).exists
  let u0 : Fin M → Fin K := fun i => u₀ i
  let f := fun u : ℕ → Fin K => pastSlopeOf q (V + digitPhase P u) - c
  have sub : digitCyl M u0 ⊆ f ⁻¹' ball (pastSlopeOf q (V + digitPhase P u₀) - c) r := by
    intro u hu
    rw [mem_preimage, mem_ball, Real.dist_eq, sub_sub_sub_cancel_right]
    apply lt_of_le_of_lt _ hM
    apply pastSlopeValue_close hq h1 _ _ M
    intro k hk
    have : digitPhase P u (Int.negSucc k) = digitPhase P u₀ (Int.negSucc k) :=
      digitPhase_agree P (fun i hi => hu ⟨i, hi⟩) k hk
    simp only [Pi.add_apply, this]
  have mf : Measurable f := mA.sub_const c
  intro zero
  have ball0 := measure_mono_null hr zero
  rw [Measure.map_apply mf measurableSet_ball] at ball0
  have cyl0 := measure_mono_null sub ball0
  rw [digitLaw_cyl] at cyl0
  simp at cyl0

end Takagi
