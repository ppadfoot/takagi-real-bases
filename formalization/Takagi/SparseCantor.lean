import Takagi.SparseUpper
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.PiNat

/-! # The Cantor construction for sparse graphs

At level `k` the term `λ^{n_k} q(w_k + b^{n_k} x)` is affine with slope `c (bλ)^{n_k}`
on the good intervals `[(p₀+m-w_k)/b^{n_k}, (p₀+ℓ+m-w_k)/b^{n_k}]`. Inside each
good interval of level `k` we keep a fixed number of good intervals of level
`k+1` and code the resulting Cantor set by sequences of choices. The uniform
product measure on the choices gives the measure for the mass distribution. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

/-- Hypotheses for the lower bound of a sparse graph. -/
structure SparseLowerHyp (q : ℝ → ℝ) (K : ℝ≥0) (M b lam : ℝ) (n : ℕ → ℕ) (p0 ℓ c : ℝ) : Prop where
  per : Function.Periodic q 1
  lip : LipschitzWith K q
  bdd : ∀ t, |q t| ≤ M
  hb : 1 < b
  hs : b⁻¹ < lam
  h1 : lam < 1
  mono : StrictMono n
  gaps : Tendsto (fun k => n (k+1) - n k) atTop atTop
  ℓ_pos : 0 < ℓ
  ℓ_le : ℓ ≤ 1/2
  c_pos : 0 < c
  affine : ∀ t ∈ Icc p0 (p0 + ℓ), q t = q p0 + c * (t - p0)

namespace SparseLowerHyp
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {p0 ℓ c : ℝ}
  (H : SparseLowerHyp q K M b lam n p0 ℓ c)
include H

theorem b0 : 0 < b := zero_lt_one.trans H.hb
theorem l0 : 0 < lam := (inv_pos.2 H.b0).trans H.hs
theorem ρ1 : 1 < b * lam := by
  have := mul_lt_mul_of_pos_left H.hs H.b0; rwa [mul_inv_cancel₀ H.b0.ne'] at this
theorem M0 : 0 ≤ M := (abs_nonneg _).trans (H.bdd 0)
theorem B0 (k : ℕ) : 0 < b ^ n k := pow_pos H.b0 _

/-- The level-`k` term is affine on good intervals. -/
theorem term_on_good (w : ℕ → ℝ) {k : ℕ} {m : ℤ} {x : ℝ}
    (hx : x ∈ Icc ((p0 + m - w k) / b ^ n k) ((p0 + m - w k) / b ^ n k + ℓ / b ^ n k)) :
    q (w k + b ^ n k * x) = q p0 + c * (w k + b ^ n k * x - p0 - m) := by
  have B := H.B0 k
  have h1 : p0 + m ≤ w k + b ^ n k * x := by
    have := mul_le_mul_of_nonneg_left hx.1 B.le
    rw [mul_div_cancel₀ _ B.ne'] at this; linarith
  have h2 : w k + b ^ n k * x ≤ p0 + m + ℓ := by
    have := mul_le_mul_of_nonneg_left hx.2 B.le
    rw [mul_add, mul_div_cancel₀ _ B.ne', mul_div_cancel₀ _ B.ne'] at this; linarith
  have per : q (w k + b ^ n k * x) = q (w k + b ^ n k * x - m) := by
    have := H.per.sub_int_mul_eq (x := w k + b ^ n k * x) m
    rw [mul_one] at this; exact this.symm
  rw [per, H.affine _ ⟨by linarith, by linarith⟩]; ring

end SparseLowerHyp

/-! ### Levels and children -/

section levels
variable (b : ℝ) (n : ℕ → ℕ) (w : ℕ → ℝ) (p0 ℓ : ℝ)

/-- Left endpoint of the good interval `m` at level `k`. -/
def goodLeft (k : ℕ) (m : ℤ) : ℝ := (p0 + m - w k) / b ^ n k

/-- Index of the first level-`k+1` good interval starting at or after `s`. -/
def firstChild (k : ℕ) (s : ℝ) : ℤ := ⌈b ^ n (k+1) * s - p0 + w (k+1)⌉

/-- Number of kept children of a level-`k` good interval. -/
def nChild (k : ℕ) : ℕ := ⌊ℓ * b ^ n (k+1) / (4 * b ^ n k)⌋₊ + 1

instance (k : ℕ) : NeZero (nChild b n ℓ k) := ⟨Nat.succ_ne_zero _⟩

end levels

/-- A level with a large gap to the next exponent. -/
def BigGap (K : ℝ≥0) (b lam : ℝ) (n : ℕ → ℕ) (ℓ c : ℝ) (k : ℕ) : Prop :=
  8 / ℓ ≤ b ^ (n (k+1) - n k) ∧ 2 * K * (b * lam) / (c * (b * lam - 1)) ≤ (b * lam) ^ (n (k+1) - n k) ∧
    1 / (2 * ℓ) ≤ (b * lam) ^ (n (k+1) - n k)

namespace SparseLowerHyp
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {p0 ℓ c : ℝ}
  (H : SparseLowerHyp q K M b lam n p0 ℓ c) (w : ℕ → ℝ)
include H

theorem eventually_bigGap : ∀ᶠ k in atTop, BigGap K b lam n ℓ c k := by
  have T1 : Tendsto (fun k => b ^ (n (k+1) - n k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt H.hb).comp H.gaps
  have T2 : Tendsto (fun k => (b * lam) ^ (n (k+1) - n k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt H.ρ1).comp H.gaps
  filter_upwards [T1.eventually_ge_atTop (8 / ℓ), T2.eventually_ge_atTop (2 * K * (b * lam) / (c * (b * lam - 1))),
    T2.eventually_ge_atTop (1 / (2 * ℓ))] with k h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem pow_gap (k : ℕ) : b ^ n (k+1) = b ^ n k * b ^ (n (k+1) - n k) := by
  rw [← pow_add]; congr 1; have : n k < n (k+1) := H.mono (Nat.lt_succ_self k); omega

theorem rpow_gap (k : ℕ) : (b * lam) ^ n (k+1) = (b * lam) ^ n k * (b * lam) ^ (n (k+1) - n k) := by
  rw [← pow_add]; congr 1; have : n k < n (k+1) := H.mono (Nat.lt_succ_self k); omega

theorem nChild_bounds {k : ℕ} (hk : BigGap K b lam n ℓ c k) :
    ℓ * b ^ n (k+1) / (4 * b ^ n k) ≤ nChild b n ℓ k ∧
      (nChild b n ℓ k : ℝ) + ℓ ≤ ℓ * b ^ n (k+1) / (2 * b ^ n k) := by
  have B := H.B0 k
  have ratio : ℓ * b ^ n (k+1) / (4 * b ^ n k) = ℓ * b ^ (n (k+1) - n k) / 4 := by
    rw [H.pow_gap k]; field_simp; ring
  have ratio2 : ℓ * b ^ n (k+1) / (2 * b ^ n k) = 2 * (ℓ * b ^ (n (k+1) - n k) / 4) := by
    rw [H.pow_gap k]; field_simp; ring
  have big : 2 ≤ ℓ * b ^ (n (k+1) - n k) / 4 := by
    have := hk.1
    rw [div_le_iff₀ H.ℓ_pos] at this
    linarith
  have fl := Nat.floor_le (show 0 ≤ ℓ * b ^ n (k+1) / (4 * b ^ n k) from
    div_nonneg (mul_nonneg H.ℓ_pos.le (H.B0 _).le) (by linarith))
  have fl2 := Nat.lt_floor_add_one (ℓ * b ^ n (k+1) / (4 * b ^ n k))
  unfold nChild
  push_cast
  rw [ratio2]
  rw [ratio] at fl fl2 ⊢
  constructor
  · linarith
  · have := H.ℓ_le; linarith

/-- The kept children fit inside their parent. -/
theorem child_fit {k : ℕ} (hk : BigGap K b lam n ℓ c k) (s : ℝ) (i : ℕ) (hi : i < nChild b n ℓ k) :
    s ≤ goodLeft b n w p0 (k+1) (firstChild b n w p0 k s + i) ∧
      goodLeft b n w p0 (k+1) (firstChild b n w p0 k s + i) + ℓ / b ^ n (k+1) ≤ s + ℓ / b ^ n k := by
  have B := H.B0 (k+1)
  have B' := H.B0 k
  have ce := Int.le_ceil (b ^ n (k+1) * s - p0 + w (k+1))
  have ce2 := Int.ceil_lt_add_one (b ^ n (k+1) * s - p0 + w (k+1))
  unfold goodLeft firstChild
  push_cast
  constructor
  · rw [le_div_iff₀ B]
    have : (0:ℝ) ≤ i := Nat.cast_nonneg _
    linarith
  · have hb := (H.nChild_bounds hk).2
    have hi' : (i:ℝ) + 1 ≤ nChild b n ℓ k := by exact_mod_cast hi
    have key : (p0 + (⌈b ^ n (k+1) * s - p0 + w (k+1)⌉ + i) - w (k+1)) + ℓ ≤ b ^ n (k+1) * s +
        ℓ * b ^ n (k+1) / b ^ n k := by
      have : ℓ * b ^ n (k+1) / (2 * b ^ n k) ≤ ℓ * b ^ n (k+1) / b ^ n k := by
        apply div_le_div_of_nonneg_left (by have := H.ℓ_pos; positivity) B' (by linarith)
      linarith
    rw [div_add_div_same, div_le_iff₀ B, add_mul, div_mul_eq_mul_div, mul_comm s]
    linarith

omit H in
theorem goodLeft_succ (k : ℕ) (m : ℤ) :
    goodLeft b n w p0 k (m + 1) = goodLeft b n w p0 k m + 1 / b ^ n k := by
  unfold goodLeft; push_cast; rw [div_add_div_same]; ring_nf

omit H in
theorem goodLeft_add (k : ℕ) (m : ℤ) (i : ℕ) :
    goodLeft b n w p0 k (m + i) = goodLeft b n w p0 k m + i / b ^ n k := by
  unfold goodLeft; push_cast; rw [div_add_div_same]; ring_nf

end SparseLowerHyp

/-! ### The coding of the Cantor set -/

section coding
variable (b : ℝ) (n : ℕ → ℕ) (w : ℕ → ℝ) (p0 ℓ : ℝ) (k0 : ℕ)

/-- Choices of children below level `k₀`. -/
abbrev Address := (i : ℕ) → Fin (nChild b n ℓ (k0 + i))

/-- The index of the chosen good interval at depth `j`. -/
def addrIdx (m0 : ℤ) (ω : Address b n ℓ k0) : ℕ → ℤ
  | 0 => m0
  | j+1 => firstChild b n w p0 (k0 + j) (goodLeft b n w p0 (k0 + j) (addrIdx m0 ω j)) + (ω j : ℕ)

/-- Left endpoint at depth `j`. -/
def addrLeft (m0 : ℤ) (ω : Address b n ℓ k0) (j : ℕ) : ℝ :=
  goodLeft b n w p0 (k0 + j) (addrIdx b n w p0 ℓ k0 m0 ω j)

/-- The coded point. -/
def addrPoint (m0 : ℤ) (ω : Address b n ℓ k0) : ℝ := ⨆ j, addrLeft b n w p0 ℓ k0 m0 ω j

/-- The uniform choice law. -/
def addrLaw : Measure (Address b n ℓ k0) :=
  Measure.infinitePi (fun i => (PMF.uniformOfFintype (Fin (nChild b n ℓ (k0 + i)))).toMeasure)

instance : IsProbabilityMeasure (addrLaw b n ℓ k0) := by unfold addrLaw; infer_instance

end coding

/-! ### Geometry of the coding -/

namespace SparseLowerHyp
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {p0 ℓ c : ℝ}
  (H : SparseLowerHyp q K M b lam n p0 ℓ c) (w : ℕ → ℝ) {k0 : ℕ} (m0 : ℤ)
  (hbig : ∀ j, BigGap K b lam n ℓ c (k0 + j))
include H hbig

theorem addrLeft_step (ω : Address b n ℓ k0) (j : ℕ) :
    addrLeft b n w p0 ℓ k0 m0 ω j ≤ addrLeft b n w p0 ℓ k0 m0 ω (j+1) ∧
      addrLeft b n w p0 ℓ k0 m0 ω (j+1) + ℓ / b ^ n (k0 + (j+1)) ≤
        addrLeft b n w p0 ℓ k0 m0 ω j + ℓ / b ^ n (k0 + j) := by
  have := H.child_fit w (hbig j) (addrLeft b n w p0 ℓ k0 m0 ω j) (ω j) (ω j).isLt
  simp only [addrLeft, addrIdx] at this ⊢
  rw [show k0 + (j+1) = k0 + j + 1 by ring]
  exact this

omit hbig in
theorem len_pos (k : ℕ) : 0 < ℓ / b ^ n k := div_pos H.ℓ_pos (H.B0 k)

theorem addrLeft_mono (ω : Address b n ℓ k0) : Monotone (addrLeft b n w p0 ℓ k0 m0 ω) :=
  monotone_nat_of_le_succ fun j => (H.addrLeft_step w m0 hbig ω j).1

theorem addrLeft_upper (ω : Address b n ℓ k0) {j j' : ℕ} (h : j ≤ j') :
    addrLeft b n w p0 ℓ k0 m0 ω j' + ℓ / b ^ n (k0 + j') ≤ addrLeft b n w p0 ℓ k0 m0 ω j + ℓ / b ^ n (k0 + j) := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih => exact (H.addrLeft_step w m0 hbig ω j').2.trans ih

theorem addrPoint_mem (ω : Address b n ℓ k0) (j : ℕ) :
    addrPoint b n w p0 ℓ k0 m0 ω ∈ Icc (addrLeft b n w p0 ℓ k0 m0 ω j)
      (addrLeft b n w p0 ℓ k0 m0 ω j + ℓ / b ^ n (k0 + j)) := by
  have bdd : BddAbove (range (addrLeft b n w p0 ℓ k0 m0 ω)) := by
    refine ⟨addrLeft b n w p0 ℓ k0 m0 ω 0 + ℓ / b ^ n (k0 + 0), ?_⟩
    rintro _ ⟨j', rfl⟩
    have := H.addrLeft_upper w m0 hbig ω (Nat.zero_le j')
    have := H.len_pos (k0 + j')
    linarith
  constructor
  · exact le_ciSup bdd j
  · apply ciSup_le
    intro j'
    rcases le_total j j' with h | h
    · have := H.addrLeft_upper w m0 hbig ω h
      have := H.len_pos (k0 + j')
      linarith
    · have := H.addrLeft_mono w m0 hbig ω h
      have := H.len_pos (k0 + j)
      linarith

omit H hbig in
theorem addrIdx_eq_of_agree {ω ω' : Address b n ℓ k0} {j : ℕ} (h : ∀ i < j, ω i = ω' i) :
    addrIdx b n w p0 ℓ k0 m0 ω j = addrIdx b n w p0 ℓ k0 m0 ω' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [addrIdx]
    rw [ih (fun i hi => h i (by omega)), h j (by omega)]

omit H hbig in
theorem addrLeft_eq_of_agree {ω ω' : Address b n ℓ k0} {j : ℕ} (h : ∀ i < j, ω i = ω' i) :
    addrLeft b n w p0 ℓ k0 m0 ω j = addrLeft b n w p0 ℓ k0 m0 ω' j := by
  simp only [addrLeft, addrIdx_eq_of_agree w m0 h]

/-- Points of different children are far apart. -/
theorem addrPoint_sep {ω ω' : Address b n ℓ k0} {j : ℕ} (h : ∀ i < j, ω i = ω' i) (hj : ω j ≠ ω' j) :
    (1 - ℓ) / b ^ n (k0 + (j+1)) ≤ |addrPoint b n w p0 ℓ k0 m0 ω - addrPoint b n w p0 ℓ k0 m0 ω'| := by
  have key : ∀ {ω ω' : Address b n ℓ k0}, (∀ i < j, ω i = ω' i) → (ω j : ℕ) < ω' j →
      (1 - ℓ) / b ^ n (k0 + (j+1)) ≤ addrPoint b n w p0 ℓ k0 m0 ω' - addrPoint b n w p0 ℓ k0 m0 ω := by
    intro ω ω' h hlt
    have e : addrIdx b n w p0 ℓ k0 m0 ω' (j+1) = addrIdx b n w p0 ℓ k0 m0 ω (j+1) + ((ω' j : ℕ) - (ω j : ℕ) : ℕ) := by
      simp only [addrIdx]
      rw [addrIdx_eq_of_agree w m0 h]
      push_cast [Nat.cast_sub hlt.le]; ring
    have hl : addrLeft b n w p0 ℓ k0 m0 ω' (j+1) = addrLeft b n w p0 ℓ k0 m0 ω (j+1) +
        (((ω' j : ℕ) - (ω j : ℕ) : ℕ) : ℝ) / b ^ n (k0 + (j+1)) := by
      simp only [addrLeft]; rw [e, goodLeft_add]
    have d1 : (1:ℝ) ≤ (((ω' j : ℕ) - (ω j : ℕ) : ℕ) : ℝ) := by
      have : 1 ≤ (ω' j : ℕ) - (ω j : ℕ) := by omega
      exact_mod_cast this
    have m1 := H.addrPoint_mem w m0 hbig ω (j+1)
    have m2 := H.addrPoint_mem w m0 hbig ω' (j+1)
    have B := H.B0 (k0 + (j+1))
    have : 1 / b ^ n (k0 + (j+1)) ≤ (((ω' j : ℕ) - (ω j : ℕ) : ℕ) : ℝ) / b ^ n (k0 + (j+1)) :=
      div_le_div_of_nonneg_right d1 B.le
    rw [sub_div]
    linarith [m1.2, m2.1]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hlt
  · exact (key h hlt).trans (le_abs_self _ |>.trans_eq (abs_sub_comm _ _))
  · exact (key (fun i hi => (h i hi).symm) hlt).trans (le_abs_self _)

/-- Close points share their first coordinates. -/
theorem agree_of_close {ω ω' : Address b n ℓ k0} {j : ℕ}
    (hc : |addrPoint b n w p0 ℓ k0 m0 ω - addrPoint b n w p0 ℓ k0 m0 ω'| < (1 - ℓ) / b ^ n (k0 + j)) :
    ∀ i < j, ω i = ω' i := by
  by_contra hne
  push_neg at hne
  obtain ⟨i, hi, hne⟩ := hne
  classical
  let i0 := Nat.find (⟨i, hi, hne⟩ : ∃ i, i < j ∧ ω i ≠ ω' i)
  obtain ⟨hi0, hne0⟩ := Nat.find_spec (⟨i, hi, hne⟩ : ∃ i, i < j ∧ ω i ≠ ω' i)
  have before : ∀ i' < i0, ω i' = ω' i' := by
    intro i' hi'
    by_contra h'
    exact Nat.find_min (⟨i, hi, hne⟩ : ∃ i, i < j ∧ ω i ≠ ω' i) hi' ⟨by omega, h'⟩
  have sep := H.addrPoint_sep w m0 hbig before hne0
  have mono : b ^ n (k0 + (i0+1)) ≤ b ^ n (k0 + j) :=
    pow_le_pow_right₀ H.hb.le (H.mono.monotone (by omega))
  have : (1 - ℓ) / b ^ n (k0 + j) ≤ (1 - ℓ) / b ^ n (k0 + (i0+1)) :=
    div_le_div_of_nonneg_left (by linarith [H.ℓ_le]) (H.B0 _) mono
  linarith

end SparseLowerHyp

/-! ### Measure and continuity -/

section measure
variable (b : ℝ) (n : ℕ → ℕ) (w : ℕ → ℝ) (p0 ℓ : ℝ) (k0 : ℕ)

/-- Mass of a cylinder of depth `j`. -/
def cylMass (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, 1 / (nChild b n ℓ (k0 + i) : ℝ)

theorem cylMass_pos (j : ℕ) : 0 < cylMass b n ℓ k0 j :=
  Finset.prod_pos fun i _ => one_div_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))

theorem cylMass_succ (j : ℕ) : cylMass b n ℓ k0 (j+1) = cylMass b n ℓ k0 j / nChild b n ℓ (k0 + j) := by
  rw [cylMass, Finset.prod_range_succ, ← cylMass]; ring

theorem addrLaw_cylinder (ω : Address b n ℓ k0) (j : ℕ) :
    addrLaw b n ℓ k0 (PiNat.cylinder ω j) = ENNReal.ofReal (cylMass b n ℓ k0 j) := by
  rw [PiNat.cylinder_eq_pi, addrLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [cylMass, ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply,
    Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)),
    ENNReal.ofReal_natCast]

theorem continuous_addrIdx (m0 : ℤ) (j : ℕ) : Continuous (addrIdx b n w p0 ℓ k0 m0 · j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    have h1 : Continuous fun ω : Address b n ℓ k0 =>
        firstChild b n w p0 (k0 + j) (goodLeft b n w p0 (k0 + j) (addrIdx b n w p0 ℓ k0 m0 ω j)) :=
      (continuous_of_discreteTopology
        (f := fun m : ℤ => firstChild b n w p0 (k0 + j) (goodLeft b n w p0 (k0 + j) m))).comp ih
    have h2 : Continuous fun ω : Address b n ℓ k0 => (((ω j : Fin _) : ℕ) : ℤ) :=
      (continuous_of_discreteTopology (f := fun i : Fin (nChild b n ℓ (k0 + j)) => ((i : ℕ) : ℤ))).comp
        (continuous_apply j)
    exact h1.add h2

theorem continuous_addrLeft (m0 : ℤ) (j : ℕ) : Continuous (addrLeft b n w p0 ℓ k0 m0 · j) :=
  continuous_of_discreteTopology.comp (continuous_addrIdx b n w p0 ℓ k0 m0 j)

end measure

namespace SparseLowerHyp
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {p0 ℓ c : ℝ}
  (H : SparseLowerHyp q K M b lam n p0 ℓ c) (w : ℕ → ℝ) {k0 : ℕ} (m0 : ℤ)
  (hbig : ∀ j, BigGap K b lam n ℓ c (k0 + j))
include H hbig

theorem continuous_addrPoint : Continuous (addrPoint b n w p0 ℓ k0 m0) := by
  have unif : TendstoUniformly (fun j ω => addrLeft b n w p0 ℓ k0 m0 ω j) (addrPoint b n w p0 ℓ k0 m0) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have T : Tendsto (fun j => ℓ / b ^ n (k0 + j)) atTop (𝓝 0) := by
      have : Tendsto (fun j => b ^ n (k0 + j)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt H.hb).comp
          (H.mono.tendsto_atTop.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
            (fun j => ⟨j, by omega⟩)))
      exact this.const_div_atTop ℓ
    filter_upwards [T.eventually (gt_mem_nhds hε)] with j hj ω
    have := H.addrPoint_mem w m0 hbig ω j
    rw [Real.dist_eq, abs_of_nonneg (by linarith [this.1])]
    linarith [this.2]
  exact unif.continuous (.of_forall fun j => continuous_addrLeft b n w p0 ℓ k0 m0 j)

end SparseLowerHyp

theorem continuous_sparseSeries {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} (lip : LipschitzWith K q)
    (hM : ∀ t, |q t| ≤ M) (hl : 0 ≤ lam) (h1 : lam < 1) {n : ℕ → ℕ} (hn : StrictMono n) (w : ℕ → ℝ) :
    Continuous (sparseSeries q b lam n w) := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine continuous_tsum (u := fun k => M * lam ^ k) (fun k => ?_)
    ((summable_geometric_of_lt_one hl h1).mul_left M) (fun k x => ?_)
  · exact continuous_const.mul (lip.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))
  · rw [Real.norm_eq_abs]
    refine (sparse_term_abs hM hl k x).trans (mul_le_mul_of_nonneg_left ?_ M0)
    exact pow_le_pow_of_le_one hl h1.le (strictMono_le_self hn k)

/-! ### Counting monotone points in a window -/

theorem card_window_le {N : ℕ} (v : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (spread : ∀ i i', i ≤ i' → i' < N → σ * (i' - i) ≤ v i' - v i) (a W : ℝ) (hW : 0 ≤ W) :
    (((Finset.range N).filter (fun i => v i ∈ Icc a (a + W))).card : ℝ) ≤ W / σ + 1 := by
  classical
  set S := (Finset.range N).filter (fun i => v i ∈ Icc a (a + W))
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]; have := div_nonneg hW hσ.le; linarith
  set i0 := S.min' h
  have hi0 := Finset.mem_filter.1 (S.min'_mem h)
  have sub : S ⊆ Finset.Icc i0 (i0 + ⌊W / σ⌋₊) := by
    intro i hi
    have hi' := Finset.mem_filter.1 hi
    have le : i0 ≤ i := S.min'_le i hi
    rw [Finset.mem_Icc]
    refine ⟨le, ?_⟩
    have sp := spread i0 i le (Finset.mem_range.1 hi'.1)
    have : σ * ((i:ℝ) - i0) ≤ W := by linarith [hi'.2.1, hi'.2.2, hi0.2.1, hi0.2.2]
    have : ((i - i0 : ℕ) : ℝ) ≤ W / σ := by
      rw [Nat.cast_sub le, le_div_iff₀ hσ]; linarith
    have := Nat.le_floor this
    omega
  have := Finset.card_le_card sub
  rw [Nat.card_Icc] at this
  have fl := Nat.floor_le (div_nonneg hW hσ.le)
  have : (S.card : ℝ) ≤ ⌊W / σ⌋₊ + 1 := by exact_mod_cast (by omega : S.card ≤ ⌊W / σ⌋₊ + 1)
  linarith

end Takagi
