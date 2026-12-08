import Takagi.Prof.KinkJump
import Takagi.ComplexKinks

/-! Unmatched jump knots for rotating complex conjugates, for a piecewise affine
profile. A transverse slice avoids countably many intersections. Each knot of
each parallel competing level eliminates at most one candidate in the chosen
level. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
open Set MeasureTheory Filter
open scoped Topology

variable [PLProfile]

/-- The knot locus of level `j` of the complex past-slope function. -/
def complexKinkLevel (c : ℂ) (u : ℝ) (j : ℕ) : Set ℂ :=
  {w | ∃ (i : Fin PLProfile.N) (k : ℤ), u+(w/c^j).re = PLProfile.knot i + k}

private lemma level_ratio_not_rational {c : ℂ} (nz : c ≠ 0)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ))
    {i j : ℕ} (diff : i ≠ j) (r : ℚ) : c^j/c^i ≠ (r:ℂ) := by
  have asc (a b : ℕ) (lt : a<b) (t : ℚ) : c^b/c^a ≠ (t:ℂ) := by
    have split : c^b = c^(b-a)*c^a := by rw [← pow_add,Nat.sub_add_cancel lt.le]
    simpa [split,mul_div_cancel_right₀ _ (pow_ne_zero a nz)] using
      (show c^(b-a) ≠ (t:ℂ) from irr _ (Nat.sub_pos_of_lt lt) t)
  rcases lt_or_gt_of_ne diff with h | h
  · exact asc i j h r
  · intro eq
    apply asc j i h r⁻¹
    simpa [inv_div] using congrArg Inv.inv eq

private lemma transverse_parameter (U : ℕ → ℝ) (R : ℕ → ℂ) (s : ℕ → ℝ) (u : ℝ) :
    ∃ t : ℝ, |t-u| < 1 ∧ ∀ i a : ℕ, (R i).im ≠ 0 → ∀ (m : Fin PLProfile.N) (k : ℤ),
      U i+(R i).re*s a-(R i).im*t ≠ PLProfile.knot m + k := by
  let f (v : ℕ × ℕ × Fin PLProfile.N × ℤ) :=
    (U v.1+(R v.1).re*s v.2.1-(PLProfile.knot v.2.2.1 + v.2.2.2))/(R v.1).im
  have null := (countable_range f).measure_zero (volume : Measure ℝ)
  have pos : 0 < volume (Ioo (u-1) (u+1)) := by
    rw [Real.volume_Ioo,ENNReal.ofReal_pos]; linarith
  obtain ⟨t,ht,miss⟩ : (Ioo (u-1) (u+1) \ range f).Nonempty :=
    nonempty_of_measure_ne_zero (by rw [measure_diff_null null]; exact pos.ne')
  refine ⟨t,abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  intro i a im m k eq
  apply miss
  refine ⟨(i,a,m,k),?_⟩
  change _ / (R i).im = t
  apply (div_eq_iff im).2
  linarith

private lemma parallel_index_unique (R : ℂ) (irr : ∀ r : ℚ, R ≠ (r:ℂ))
    (flat : R.im = 0) (u s : ℝ) (m : Fin PLProfile.N) {a b : ℕ}
    (ha : ∃ k : ℤ, u+R.re*(s+a)=PLProfile.knot m + k)
    (hb : ∃ k : ℤ, u+R.re*(s+b)=PLProfile.knot m + k) : a=b := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  by_contra diff
  have nz : (a:ℝ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast diff)
  apply irr (((k:ℚ)-l)/((a:ℚ)-b))
  have realEq : R.re = ((k:ℝ)-l)/((a:ℝ)-b) := by
    apply (eq_div_iff nz).2
    linear_combination hk-hl
  have castEq : ((((k:ℚ)-l)/((a:ℚ)-b):ℚ):ℂ) =
      (((((k:ℝ)-l)/((a:ℝ)-b)):ℝ):ℂ) := by push_cast; rfl
  calc
    R = Complex.ofReal (((k:ℝ)-l)/((a:ℝ)-b)) := Complex.ext realEq flat
    _ = _ := castEq.symm

/-- Every open complex disc contains a translate of the jump point at level `j`
missed by all knots of the other levels through `j+h`, for all sufficiently
large `j`, uniformly in the phases. -/
theorem unmatched_complex_kink {c : ℂ} (nz : c ≠ 0) (hc : ‖c‖ < 1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) (h : ℕ) (x : ℂ) (r : ℝ) (hr : 0<r) :
    ∀ᶠ j : ℕ in atTop, ∀ U : ℕ → ℝ, ∃ y ∈ Metric.ball x r,
      (∃ k : ℤ, U j + (y/c^j).re = jumpPt + k) ∧
      ∀ i ≤ j+h, i ≠ j → y ∉ complexKinkLevel c (U i) i := by
  classical
  set N := PLProfile.N
  have lim : Tendsto (fun j : ℕ => ‖c‖^j*(((j:ℝ)+h+1)*N+4)) atTop (𝓝 0) := by
    have A := (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg c) hc).mul_const (N:ℝ)
    have B := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc).mul_const (((h:ℝ)+1)*N+4)
    convert A.add B using 1
    · ext j; ring
    · ring
  filter_upwards [lim.eventually (gt_mem_nhds hr)] with j size
  intro U
  let z := x/c^j
  let k := round (U j+z.re-jumpPt)
  let s := jumpPt+(k:ℝ)-U j
  let R (i : ℕ) := c^j/c^i
  let S (a : ℕ) := s+(a:ℝ)
  obtain ⟨t,near,transv⟩ := transverse_parameter U R S z.im
  let Y (a : ℕ) := c^j*Complex.mk (S a) t
  have phase (i a : ℕ) : (Y a/c^i).re = (R i).re*S a-(R i).im*t := by
    have eq : Y a/c^i = R i*Complex.mk (S a) t := by dsimp [Y,R]; ring
    rw [eq,Complex.mul_re]
  let lev := (Finset.range (j+h+1)).erase j
  let A := (j+h+1)*N+1
  let cand := Finset.range A
  let hit (p : ℕ × Fin N) := cand.filter (fun a => ∃ k : ℤ, U p.1+(Y a/c^p.1).re = PLProfile.knot p.2 + k)
  have counted (p : ℕ × Fin N) (hp : p ∈ lev ×ˢ (Finset.univ : Finset (Fin N))) : (hit p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨l,hl⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨l',hp'⟩ := (Finset.mem_filter.mp hb).2
    rw [phase] at hl hp'
    have hi : p.1 ∈ lev := (Finset.mem_product.1 hp).1
    by_cases flat : (R p.1).im=0
    · apply parallel_index_unique (R p.1) (level_ratio_not_rational nz irr (Finset.ne_of_mem_erase hi)) flat (U p.1) s p.2
      · exact ⟨l,by simpa [flat,S] using hl⟩
      · exact ⟨l',by simpa [flat,S] using hp'⟩
    · exact (transv p.1 a flat p.2 l (by linarith)).elim
  have bound : ((lev ×ˢ (Finset.univ : Finset (Fin N))).biUnion hit).card ≤ (j+h+1)*N := calc
    _ ≤ (lev ×ˢ (Finset.univ : Finset (Fin N))).card*1 := Finset.card_biUnion_le_card_mul _ _ _ counted
    _ ≤ _ := by
      rw [mul_one, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      apply Nat.mul_le_mul_right
      simpa [lev] using Finset.card_le_card (Finset.erase_subset j (Finset.range (j+h+1)))
  have miss : ¬ cand ⊆ (lev ×ˢ (Finset.univ : Finset (Fin N))).biUnion hit := by
    intro sub; have := Finset.card_le_card sub; rw [Finset.card_range] at this; omega
  obtain ⟨a,ha,miss⟩ := Finset.not_subset.mp miss
  have ha' : a < A := Finset.mem_range.mp ha
  have sclose : |s-z.re| ≤ 1 := by
    have roundBound := abs_sub_round (U j+z.re-jumpPt)
    have := abs_le.mp roundBound
    dsimp [s,k]; apply abs_le.mpr; constructor <;> linarith [this.1,this.2]
  have distance : ‖Complex.mk (S a) t-z‖ ≤ ((j:ℝ)+h+1)*N+4 := by
    have id : Complex.mk (S a) t-z = (((S a-z.re):ℝ):ℂ)+((t-z.im:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp
    rw [id]
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have ax : (a:ℝ) ≤ ((j:ℝ)+h+1)*N := by
      have : a ≤ (j+h+1)*N := by omega
      exact_mod_cast this
    have shift : |S a-z.re| ≤ |s-z.re| + (a:ℝ) := by
      rw [show S a-z.re=(s-z.re)+(a:ℝ) by dsimp [S]; ring]
      simpa only [abs_of_nonneg (show (0:ℝ)≤a by positivity)] using abs_add_le (s-z.re) ((a:ℝ))
    linarith
  refine ⟨Y a,?_,?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm]
    have id : Y a-x=c^j*(Complex.mk (S a) t-z) := by dsimp [Y,z]; field_simp [pow_ne_zero j nz]; ring
    rw [id,norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left distance (pow_nonneg (norm_nonneg c) j)).trans_lt size
  · refine ⟨k+(a:ℤ),?_⟩
    simp [Y,mul_div_cancel_left₀ _ (pow_ne_zero j nz),S,s]; ring
  · intro i hi diff bad
    obtain ⟨m, l, hl⟩ := bad
    exact miss (Finset.mem_biUnion.mpr ⟨(i,m),Finset.mem_product.2 ⟨Finset.mem_erase.mpr ⟨diff,Finset.mem_range.mpr (by omega)⟩,
      Finset.mem_univ _⟩, Finset.mem_filter.mpr ⟨ha,l,hl⟩⟩)

end Takagi.Prof
