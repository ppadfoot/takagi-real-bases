import Takagi.Resonance
import Takagi.Returns
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The frequency-one test on the closure of the actual translation orbit.
The circle norm at period one is precisely the tent wave. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Measure Filter AddCircle
open scoped ENNReal Topology

abbrev PhaseCircle := AddCircle (1 : ℝ)
abbrev PhaseSpace := ℤ → PhaseCircle

def translationOrbit (b : ℝ) : ℝ →+ PhaseSpace where
  toFun x j := ↑(b^j*x)
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp [mul_add]

def orbitGroup (b : ℝ) : AddSubgroup PhaseSpace := (translationOrbit b).range.topologicalClosure

instance orbitGroupCompact (b : ℝ) : CompactSpace (orbitGroup b) :=
  isCompact_iff_compactSpace.mp (translationOrbit b).range.isClosed_topologicalClosure.isCompact

private def orbitPoint (b x : ℝ) : orbitGroup b :=
  ⟨translationOrbit b x, (translationOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩

private def coord (b : ℝ) (j : ℤ) : orbitGroup b →+ PhaseCircle where
  toFun z := z.val j
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem cont_coord (b : ℝ) (j : ℤ) : Continuous (coord b j) :=
  (continuous_apply j).comp continuous_subtype_val

local instance (b : ℝ) : MeasurableSpace (orbitGroup b) := borel _
local instance (b : ℝ) : BorelSpace (orbitGroup b) := ⟨rfl⟩

def orbitHaar (b : ℝ) : Measure (orbitGroup b) := addHaarMeasure ⊤
local instance (b : ℝ) : (orbitHaar b).IsAddHaarMeasure := by unfold orbitHaar; infer_instance
local instance (b : ℝ) : IsProbabilityMeasure (orbitHaar b) := ⟨addHaarMeasure_self⟩

private theorem coord_map {b : ℝ} (hb : 0 < b) (j : ℤ) :
    (orbitHaar b).map (coord b j) = haarAddCircle := by
  have sur : Function.Surjective (coord b j) := by
    intro w
    induction w using QuotientAddGroup.induction_on with
    | _ t =>
      refine ⟨orbitPoint b (t/b^j),?_⟩
      change ((b^j * (t/b^j) : ℝ) : PhaseCircle) = t
      congr 1; field_simp [(zpow_pos hb j).ne']
  letI := isProbabilityMeasure_map (μ:=orbitHaar b) (cont_coord b j).measurable.aemeasurable
  letI := isAddHaarMeasure_map_of_isFiniteMeasure (orbitHaar b) (coord b j) (cont_coord b j) sur
  apply isAddHaarMeasure_eq_of_isProbabilityMeasure

private theorem circle_wave_add (k : ℤ) (x y : PhaseCircle) :
    fourier k (x+y) = fourier k x * fourier k y := by
  simp only [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]

private theorem circle_coeff (k : ℕ) :
    fourierCoeff (fun x : PhaseCircle => (‖x‖:ℂ)) (k:ℤ) = tentCoeff k := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,tentCoeff,fourierCoeffOn_eq_integral]
  norm_num only [zero_add, sub_zero, div_one, one_smul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [fourier_coe_apply,sub_zero,div_one,AddCircle.norm_eq,inv_one,one_mul,mul_one,tent_eq_round]

private theorem shifted_coeff (k : ℕ) (s : PhaseCircle) :
    (∫ x : PhaseCircle, fourier (-(k:ℤ)) x * (‖x+s‖:ℂ) ∂haarAddCircle) =
    fourier (k:ℤ) s * tentCoeff k := by
  have h (x : PhaseCircle) :
      fourier (-(k:ℤ)) x = fourier (k:ℤ) s * fourier (-(k:ℤ)) (x+s) := by
    rw [circle_wave_add, mul_left_comm, ← fourier_add, add_neg_cancel, fourier_zero, mul_one]
  calc
    _ = fourier (k:ℤ) s * ∫ x : PhaseCircle, fourier (-(k:ℤ)) (x+s) * (‖x+s‖:ℂ) ∂haarAddCircle := by
      rw [← integral_const_mul]; apply integral_congr_ae; filter_upwards with x
      conv_lhs => rw [h x]
      ring
    _ = _ := by
      rw [integral_add_right_eq_self (fun x : PhaseCircle => fourier (-(k:ℤ)) x * (‖x‖:ℂ)) s]
      exact congrArg _ (circle_coeff k)

private def oneMode (b : ℝ) (j : ℤ) (s : PhaseCircle) : ℂ :=
  ∫ z : orbitGroup b, fourier (-1) (coord b 0 z) * (‖coord b j z + s‖:ℂ) ∂orbitHaar b

private theorem coord_resonant {b : ℝ} (hb : 0 < b) {j : ℤ} {k : ℕ}
    (hk : (b^j)⁻¹ = k) (z : orbitGroup b) : coord b 0 z = k • coord b j z := by
  have he : IsClosed {z : PhaseSpace | z 0 = k • z j} :=
    isClosed_eq (continuous_apply _) ((continuous_apply _).const_smul _)
  have hz : z.val ∈ closure (Set.range (translationOrbit b)) := z.property
  apply closure_minimal _ he hz
  rintro _ ⟨x,rfl⟩
  change ((b^(0:ℤ)*x:ℝ):PhaseCircle) = k • ((b^j*x : ℝ):PhaseCircle)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← hk, ← mul_assoc, inv_mul_cancel₀ (zpow_pos hb j).ne', zpow_zero]

private theorem oneMode_hit {b : ℝ} (hb : 0 < b) {j : ℤ} {k : ℕ}
    (hk : (b^j)⁻¹ = k) (s : PhaseCircle) :
    oneMode b j s = fourier (k:ℤ) s * tentCoeff k := by
  let f (w : PhaseCircle) := fourier (-(k:ℤ)) w * (‖w+s‖:ℂ)
  have hc : Continuous f := (fourier _).continuous.mul
    (Complex.continuous_ofReal.comp ((continuous_id.add continuous_const).norm))
  have h (z : orbitGroup b) : fourier (-1) (coord b 0 z) = fourier (-(k:ℤ)) (coord b j z) := by
    rw [coord_resonant hb hk z]
    simp [fourier_apply]
  unfold oneMode
  simp_rw [h]
  change (∫ z, f (coord b j z) ∂orbitHaar b) = _
  rw [← integral_map (cont_coord b j).measurable.aemeasurable hc.aestronglyMeasurable, coord_map hb j]
  exact shifted_coeff k s

private theorem oneMode_miss {b : ℝ} (hb : 0 < b) {j : ℤ}
    (hn : ¬ ∃ k : ℕ, (b^j)⁻¹ = k) (s : PhaseCircle) : oneMode b j s = 0 := by
  let t := (b^j)⁻¹
  let v := orbitPoint b t
  have h0 : coord b 0 v = (t:PhaseCircle) := by change ((b^(0:ℤ)*t:ℝ):PhaseCircle) = t; simp
  have hj : coord b j v = 0 := by
    change ((b^j*(b^j)⁻¹:ℝ):PhaseCircle) = 0
    rw [mul_inv_cancel₀ (zpow_pos hb j).ne']; exact AddCircle.coe_period _
  have hnz : fourier (-1) (t:PhaseCircle) ≠ 1 := by
    intro eq
    have eq' : AddCircle.toCircle (-(t:PhaseCircle)) = AddCircle.toCircle (0:PhaseCircle) := by
      apply Subtype.ext
      simpa only [fourier_apply, neg_one_zsmul, AddCircle.toCircle_zero, OneMemClass.coe_one] using eq
    have he := AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0) eq'
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (neg_eq_zero.mp he)
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk0 : 0 ≤ k := by exact_mod_cast ((inv_pos.mpr (zpow_pos hb j)).le.trans_eq hk.symm)
    exact hn ⟨k.toNat, hk.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg hk0).symm : (k:ℝ) = k.toNat)⟩
  have hi := integral_add_left_eq_self (μ:=orbitHaar b)
    (fun z : orbitGroup b => fourier (-1) (coord b 0 z) * (‖coord b j z + s‖:ℂ)) v
  simp only [map_add, circle_wave_add, h0, hj, zero_add,mul_assoc,integral_const_mul] at hi
  by_cases hn' : oneMode b j s = 0
  · exact hn'
  · exact (hnz (mul_right_cancel₀ hn' (hi.trans (one_mul (oneMode b j s)).symm))).elim


private theorem oneMode_translate (b : ℝ) (j : ℤ) (s : PhaseCircle) (u : ℝ) :
    oneMode b j (s + (↑(b^j*u) : PhaseCircle)) = fourier 1 (u:PhaseCircle) * oneMode b j s := by
  let v := orbitPoint b u
  have h0 : coord b 0 v = (u:PhaseCircle) := by change ((b^(0:ℤ)*u:ℝ):PhaseCircle) = u; simp
  have hj : coord b j v = (↑(b^j*u):PhaseCircle) := rfl
  have hi := integral_add_left_eq_self (μ:=orbitHaar b)
    (fun z : orbitGroup b => fourier (-1) (coord b 0 z) * (‖coord b j z + s‖:ℂ)) v
  have hn : fourier 1 (u:PhaseCircle) * fourier (-1) (u:PhaseCircle) = 1 := by
    rw [← fourier_add]; norm_num [fourier_zero]
  have hi' : fourier (-1) (u:PhaseCircle) * oneMode b j (s + (↑(b^j*u):PhaseCircle)) = oneMode b j s := by
    unfold oneMode
    rw [← integral_const_mul,← hi]
    apply integral_congr_ae; filter_upwards with z
    simp only [map_add,circle_wave_add,h0,hj]
    rw [show (↑(b^j*u):PhaseCircle) + coord b j z + s = coord b j z + (s + (↑(b^j*u):PhaseCircle)) by abel]
    ring
  rw [← hi', ← mul_assoc, hn,one_mul]

private def envelope (b lam u : ℝ) (j : ℤ) := lam^j * min 1 (b^j*|u|)

private theorem summable_envelope {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (u : ℝ) : Summable (envelope b lam u) := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have hp := (inv_lt_iff_one_lt_mul₀' hb0).mp hs
  have pos (j : ℤ) : 0 ≤ envelope b lam u j :=
    mul_nonneg (zpow_pos hl _).le (le_min zero_le_one (mul_nonneg (zpow_pos hb0 _).le (abs_nonneg _)))
  apply Summable.of_nat_of_neg
  · apply (summable_geometric_of_lt_one hl.le h1).of_nonneg_of_le (fun n : ℕ => pos (n:ℤ))
    intro n; dsimp [envelope]; rw [zpow_natCast]
    exact mul_le_of_le_one_right (pow_nonneg hl.le _) (min_le_left _ _)
  · apply ((summable_geometric_of_lt_one (inv_nonneg.mpr (mul_pos hb0 hl).le)
      ((inv_lt_one₀ (mul_pos hb0 hl)).mpr hp)).mul_right |u|).of_nonneg_of_le (fun n : ℕ => pos (-(n:ℤ)))
    intro n
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (zpow_pos hl _).le).trans
    simp only [mul_inv_rev, mul_pow, zpow_neg, zpow_natCast,inv_pow]
    apply le_of_eq; ring

/-- The two-sided height on a coset of the translation orbit, written intrinsically
on the unit circles. At a real translation t it is F(t+u)-F(t). -/
def orbitTerm (b lam : ℝ) (V : ℤ → ℝ) (u : ℝ) (j : ℤ) (z : orbitGroup b) : ℝ :=
  lam^j * (‖coord b j z + ((V j : ℝ) : PhaseCircle) + ((b^j*u:ℝ):PhaseCircle)‖ -
    ‖coord b j z + ((V j : ℝ):PhaseCircle)‖)

private theorem cont_term (b lam : ℝ) (V : ℤ → ℝ) (u : ℝ) (j : ℤ) :
    Continuous (orbitTerm b lam V u j) :=
  continuous_const.mul ((((cont_coord b j).add continuous_const).add continuous_const).norm.sub
    (((cont_coord b j).add continuous_const).norm))

private theorem circle_increment_bound {b lam : ℝ} (hb : 0 < b) (hl : 0 < lam)
    (a : PhaseCircle) (u : ℝ) (j : ℤ) :
    ‖lam^j * (‖a+((b^j*u:ℝ):PhaseCircle)‖-‖a‖)‖ ≤ envelope b lam u j := by
  let d := ((b^j*u:ℝ):PhaseCircle)
  change ‖lam^j * (‖a+d‖ - ‖a‖)‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (zpow_pos hl _).le]
  apply mul_le_mul_of_nonneg_left _ (zpow_pos hl _).le
  apply le_min
  · have H (v : PhaseCircle) : ‖v‖ ≤ 1/2 := by simpa using AddCircle.norm_le_half_period (1:ℝ) (x:=v) one_ne_zero
    rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [H a,H (a+d),norm_nonneg a,norm_nonneg (a+d)]
  · have h := abs_norm_sub_norm_le (a+d) a
    rw [add_sub_cancel_left] at h
    have hc : ‖d‖ ≤ ‖b^j*u‖ := QuotientAddGroup.norm_mk_le_norm
    exact h.trans (hc.trans_eq (by rw [norm_mul, Real.norm_of_nonneg (zpow_pos hb _).le,Real.norm_eq_abs]))

private theorem bound_term {b lam : ℝ} (hb : 0 < b) (hl : 0 < lam) (V : ℤ → ℝ)
    (u : ℝ) (j : ℤ) (z : orbitGroup b) : ‖orbitTerm b lam V u j z‖ ≤ envelope b lam u j :=
  circle_increment_bound hb hl _ u j

def orbitHeight (b lam : ℝ) (V : ℤ → ℝ) (u : ℝ) (z : orbitGroup b) : ℝ :=
  ∑' j, orbitTerm b lam V u j z

theorem continuous_orbitHeight {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (V : ℤ → ℝ) (u : ℝ) : Continuous (orbitHeight b lam V u) := by
  have hb0 := zero_lt_one.trans hb
  exact continuous_tsum (cont_term b lam V u) (summable_envelope hb hs h1 u)
    (bound_term hb0 ((inv_pos.mpr hb0).trans hs) V u)

private theorem height_at_translation {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam)
    (h1 : lam < 1) (V : ℤ → ℝ) (u x : ℝ) :
    orbitHeight b lam V u (orbitPoint b x) = height tent b lam V (x+u) - height tent b lam V x := by
  rw [← height_translate tent_lipschitz tent_norm_le hb hs h1]
  apply tsum_congr; intro j
  change lam^j * (‖((b^j*x:ℝ):PhaseCircle) + (V j:PhaseCircle) + ((b^j*u:ℝ):PhaseCircle)‖ -
    ‖((b^j*x:ℝ):PhaseCircle) + (V j:PhaseCircle)‖) = _
  simp only [← AddCircle.coe_add,AddCircle.norm_eq,inv_one,one_mul,mul_one,
    incrementTerm,physical,tent_eq_round,add_comm (V j) (b^j*x)]


private def weighted (b lam : ℝ) (V : ℤ → ℝ) (u : ℝ) (j : ℤ) (z : orbitGroup b) : ℂ :=
  fourier (-1) (coord b 0 z) * (orbitTerm b lam V u j z : ℂ)

private theorem integral_weighted (b lam : ℝ) (V : ℤ → ℝ) (u : ℝ) (j : ℤ) :
    (∫ z, weighted b lam V u j z ∂orbitHaar b) =
    (fourier 1 (u:PhaseCircle)-1) * ((lam:ℂ)^j * oneMode b j (V j : PhaseCircle)) := by
  let s := (V j : PhaseCircle)
  let d := ((b^j*u:ℝ):PhaseCircle)
  let f (t : PhaseCircle) (z : orbitGroup b) := fourier (-1) (coord b 0 z) * (‖coord b j z + t‖:ℂ)
  have hc (t : PhaseCircle) : Continuous (f t) := ((fourier _).continuous.comp (cont_coord b 0)).mul
    (Complex.continuous_ofReal.comp (((cont_coord b j).add continuous_const).norm))
  have hi (t : PhaseCircle) : Integrable (f t) (orbitHaar b) :=
    (hc t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (z : orbitGroup b) : weighted b lam V u j z = (lam:ℂ)^j * (f (s+d) z - f s z) := by
    simp only [weighted,orbitTerm,f,s,d,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_zpow,add_assoc]
    ring
  simp_rw [eq]
  rw [integral_const_mul,integral_sub (hi _) (hi _)]
  change (lam:ℂ)^j * (oneMode b j (s+d) - oneMode b j s) = _
  rw [oneMode_translate]
  dsimp only [s]; ring

private def phaseFactor (b : ℝ) (V : ℤ → ℝ) (n : ℕ) :=
  Complex.exp (((2*Real.pi*b^n*V (-(n:ℤ)):ℝ):ℂ)*Complex.I)

private theorem weight_neg {b lam : ℝ} (hb : 0 < b) (V : ℤ → ℝ) (n : ℕ) :
    (lam:ℂ)^(-(n:ℤ)) * oneMode b (-(n:ℤ)) (V (-(n:ℤ)):PhaseCircle) =
    firstTerm b lam (phaseFactor b V) n := by
  classical
  by_cases H : IntegralPower b n
  · obtain ⟨k,hk⟩ := H
    have H' : (b^(-(n:ℤ)))⁻¹ = k := by simpa using hk
    rw [oneMode_hit hb H',firstTerm_eq (phaseFactor b V) hk]
    simp only [phaseFactor,fourier_coe_apply,div_one,Int.cast_natCast,zpow_neg,zpow_natCast,inv_pow]
    have hk' : (b:ℂ)^n = k := by exact_mod_cast hk
    push_cast; rw [hk']; ring_nf
  · have H' : ¬∃ k : ℕ, (b^(-(n:ℤ)))⁻¹ = k := by simpa [IntegralPower] using H
    simp [oneMode_miss hb H' _,firstTerm,H]

private theorem weight_pos {b : ℝ} (hb : 1 < b) {j : ℤ} (hj : 0 < j) (s : PhaseCircle) :
    oneMode b j s = 0 := by
  apply oneMode_miss (zero_lt_one.trans hb)
  rintro ⟨k,hk⟩
  have hpos := inv_pos.mpr (zpow_pos (zero_lt_one.trans hb) j)
  have hlt : (b^j)⁻¹ < 1 := (inv_lt_one₀ (zpow_pos (zero_lt_one.trans hb) _)).mpr (one_lt_zpow₀ hb hj)
  rw [hk] at hpos hlt
  have hpos' : 0 < k := by exact_mod_cast hpos
  have hlt' : k < 1 := by exact_mod_cast hlt
  omega

/-- The actual Haar Fourier test of the two-sided increment on the phase-orbit
closure, against the physical frequency one. -/
def orbitTest (b lam : ℝ) (V : ℤ → ℝ) (u : ℝ) : ℂ :=
  ∫ z : orbitGroup b, fourier (-1) (coord b 0 z) * (orbitHeight b lam V u z:ℂ) ∂orbitHaar b

theorem orbitTest_eq_first_harmonic {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (V : ℤ → ℝ) (u : ℝ) : orbitTest b lam V u =
    (fourier 1 (u:PhaseCircle)-1) * ∑' n : ℕ, firstTerm b lam
      (fun m => Complex.exp (((2*Real.pi*b^m*V (-(m:ℤ)):ℝ):ℂ)*Complex.I)) n := by
  classical
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have hc (j : ℤ) : Continuous (weighted b lam V u j) :=
    ((fourier _).continuous.comp (cont_coord b 0)).mul (Complex.continuous_ofReal.comp (cont_term _ _ _ _ _))
  have hi (j : ℤ) : Integrable (weighted b lam V u j) (orbitHaar b) :=
    (hc j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bound (j : ℤ) (z : orbitGroup b) : ‖weighted b lam V u j z‖ ≤ envelope b lam u j := by
    simpa [weighted,fourier_apply,norm_mul,Complex.norm_real] using bound_term hb0 hl V u j z
  have sums : Summable (fun j => ∫ z, ‖weighted b lam V u j z‖ ∂orbitHaar b) := by
    apply (summable_envelope hb hs h1 u).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro j
    calc
      _ ≤ ∫ _ : orbitGroup b, envelope b lam u j ∂orbitHaar b :=
        integral_mono (hi j).norm (integrable_const _) (bound j)
      _ = _ := by simp
  unfold orbitTest orbitHeight
  simp_rw [Complex.ofReal_tsum]
  conv_lhs =>
    enter [2,z]
    rw [← tsum_mul_left]
  change (∫ z, ∑' j, weighted b lam V u j z ∂orbitHaar b) = _
  rw [← integral_tsum_of_summable_integral_norm hi sums]
  simp_rw [integral_weighted]
  rw [tsum_mul_left]
  congr 1
  let f (j : ℤ) := (lam:ℂ)^j * oneMode b j (V j : PhaseCircle)
  have inj : Function.Injective (fun n : ℕ => -(n:ℤ)) := fun i j h => by dsimp at h; omega
  have supp : Function.support f ⊆ Set.range (fun n : ℕ => -(n:ℤ)) := by
    intro j hj
    by_cases h : j ≤ 0
    · exact ⟨(-j).toNat, by change -(((-j).toNat:ℕ):ℤ) = j; rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    · exact (hj (by simp [f,weight_pos hb (by omega : 0 < j)])).elim
  change (∑' j, f j) = _
  rw [← inj.tsum_eq supp]
  exact tsum_congr (weight_neg hb0 V)

private theorem orbit_dense (b : ℝ) : DenseRange (orbitPoint b) := by
  intro z
  rw [closure_subtype]
  change z.val ∈ closure (Subtype.val '' Set.range (orbitPoint b))
  rw [← Set.range_comp]
  exact z.property

private theorem half_wave : fourier 1 ((1/2:ℝ):PhaseCircle) = -1 := by
  rw [fourier_coe_apply]
  convert Complex.exp_pi_mul_I using 2
  push_cast; ring

/-- The uniform lower bound is a bound for a Fourier coefficient of the
actual height increment, independently of the prescribed phases. -/
theorem orbitTest_half_lower {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (V : ℤ → ℝ) : (Real.pi^2)⁻¹ ≤ ‖orbitTest b lam V (1/2)‖ := by
  rw [orbitTest_eq_first_harmonic hb hs h1,half_wave,norm_mul]
  have h := phase_first_harmonic_lower hb hs V
  have h2 : ‖(-1:ℂ)-1‖ = 2 := by norm_num [show (-1:ℂ)-1 = -2 by norm_num,norm_neg]
  rw [h2]
  rw [mul_inv_rev] at h
  linarith

/-- The lower bound is witnessed to arbitrary precision by real translations. -/
theorem tent_half_increment_gt {b lam c : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (hc : c < (Real.pi^2)⁻¹) (V : ℤ → ℝ) :
    ∃ t : ℝ, c < |height tent b lam V (t+1/2) - height tent b lam V t| := by
  by_contra! h
  have bound (z : orbitGroup b) : |orbitHeight b lam V (1/2) z| ≤ c := by
    apply closure_minimal (s := Set.range (orbitPoint b))
      (t := {z | |orbitHeight b lam V (1/2) z| ≤ c}) _
      (isClosed_le (continuous_orbitHeight hb hs h1 _ _).abs continuous_const) (orbit_dense b z)
    rintro _ ⟨t,rfl⟩
    change |orbitHeight b lam V (1/2) (orbitPoint b t)| ≤ c
    rw [height_at_translation hb hs h1]; exact h t
  have hi : ‖orbitTest b lam V (1/2)‖ ≤ c := by
    unfold orbitTest
    apply (norm_integral_le_of_norm_le_const (C:=c) (μ:=orbitHaar b) _).trans_eq (by simp)
    filter_upwards with z
    simpa only [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_eq_abs] using bound z
  exact (not_le_of_gt hc) ((orbitTest_half_lower hb hs h1 V).trans hi)

/-- No prescribed two-sided phase can cancel the tent. Some physical
translation has a nonzero increment over a half-unit displacement. -/
theorem tent_no_cancelling_phase {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (V : ℤ → ℝ) : ∃ t : ℝ, height tent b lam V (t+1/2) ≠ height tent b lam V t := by
  obtain ⟨t,ht⟩ := tent_half_increment_gt hb hs h1 (by positivity : 0 < (Real.pi^2)⁻¹) V
  exact ⟨t,sub_ne_zero.mp (abs_pos.mp ht)⟩

private theorem at_zero_term (b lam u : ℝ) (V : ℤ → ℝ) (j : ℤ) :
    incrementTerm tent b lam V j u = orbitTerm b lam V u j (orbitPoint b 0) := by
  change _ = _ * (‖((b^j*0:ℝ):PhaseCircle) + (V j:PhaseCircle) + ((b^j*u:ℝ):PhaseCircle)‖ -
    ‖((b^j*0:ℝ):PhaseCircle) + (V j:PhaseCircle)‖)
  simp only [mul_zero,AddCircle.coe_zero,zero_add,← AddCircle.coe_add,AddCircle.norm_eq,
    inv_one,one_mul,mul_one,incrementTerm,tent_eq_round]

theorem continuous_tent_height_phase {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam)
    (h1 : lam < 1) (u : ℝ) : Continuous (fun V : ℤ → ℝ => height tent b lam V u) := by
  have hb0 := zero_lt_one.trans hb
  apply continuous_tsum (u := envelope b lam u)
  · intro j
    exact continuous_const.mul ((tent_lipschitz.continuous.comp
      ((continuous_apply j).add continuous_const)).sub (tent_lipschitz.continuous.comp (continuous_apply j)))
  · exact summable_envelope hb hs h1 u
  · intro j V
    rw [at_zero_term]
    exact bound_term hb0 ((inv_pos.mpr hb0).trans hs) _ _ _ _

/-- A single bound for all phases and all displacements in the unit window. -/
theorem tent_height_unit_bound {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (V : ℤ → ℝ) (u : ℝ), |u| ≤ 1 → |height tent b lam V u| ≤ B := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  let B := ∑' j, envelope b lam 1 j
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun V u hu => ?_⟩
  apply le_trans _ (le_max_right _ _)
  change ‖∑' j, incrementTerm tent b lam V j u‖ ≤ B
  apply tsum_of_norm_bounded (summable_envelope hb hs h1 1).hasSum
  intro j
  rw [at_zero_term]
  apply (bound_term hb0 hl V u j _).trans
  unfold envelope
  rw [abs_one]
  gcongr

/-- The two-sided tent height on the full phase torus. -/
def torusHeight (b lam : ℝ) (V : PhaseSpace) (u : ℝ) : ℝ :=
  ∑' j : ℤ, lam^j * (‖V j + ((b^j*u:ℝ):PhaseCircle)‖ - ‖V j‖)

theorem torusHeight_of_real (b lam : ℝ) (V : ℤ → ℝ) (u : ℝ) :
    torusHeight b lam (fun j => (V j : PhaseCircle)) u = height tent b lam V u := by
  apply tsum_congr; intro j
  simp only [← AddCircle.coe_add,AddCircle.norm_eq,inv_one,one_mul,mul_one,incrementTerm,tent_eq_round]

theorem continuous_torusHeight_window {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    Continuous (fun z : PhaseSpace × Set.Icc (-1:ℝ) 1 => torusHeight b lam z.1 z.2) := by
  have hb₀ := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb₀).trans hs
  apply continuous_tsum (u := envelope b lam 1)
  · intro j
    have hc : Continuous (fun z : PhaseSpace × Set.Icc (-1:ℝ) 1 => z.1 j) :=
      (continuous_apply j).comp continuous_fst
    have hu : Continuous (fun z : PhaseSpace × Set.Icc (-1:ℝ) 1 => (z.2:ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_const.mul ((hc.add ((AddCircle.continuous_mk' 1).comp
      (continuous_const.mul hu))).norm.sub hc.norm)
  · exact summable_envelope hb hs h1 1
  · intro j z
    apply (circle_increment_bound hb₀ hl (z.1 j) z.2 j).trans
    have hu : |(z.2:ℝ)| ≤ 1 := abs_le.mpr z.2.property
    unfold envelope
    rw [abs_one]
    gcongr

/-- Joint Borel measurability on the full real input line. -/
theorem measurable_torusHeight {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    Measurable (fun z : PhaseSpace × ℝ => torusHeight b lam z.1 z.2) := by
  let f (j : ℤ) (z : PhaseSpace × ℝ) :=
    lam^j * (‖z.1 j + ((b^j*z.2:ℝ):PhaseCircle)‖ - ‖z.1 j‖)
  have hc (j : ℤ) : Continuous (f j) := by
    have coord : Continuous (fun z : PhaseSpace × ℝ => z.1 j) := (continuous_apply j).comp continuous_fst
    exact continuous_const.mul ((coord.add ((AddCircle.continuous_mk' 1).comp
      (continuous_const.mul continuous_snd))).norm.sub coord.norm)
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ))
    (f := fun I z => ∑ j ∈ I, f j z) _ (tendsto_pi_nhds.2 (fun z => ?_))
  · intro I; exact (continuous_finset_sum I (fun j _ => hc j)).measurable
  · have h := zero_lt_one.trans hb
    exact (Summable.of_norm_bounded (f := fun j => f j z) _ (summable_envelope hb hs h1 z.2)
      (fun j => circle_increment_bound h ((inv_pos.mpr h).trans hs) (z.1 j) z.2 j)).hasSum

end Takagi
