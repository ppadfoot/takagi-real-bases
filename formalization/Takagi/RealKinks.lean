import Takagi.ConjugatePhase
import Mathlib.Analysis.SpecificLimits.Normed

/-! Isolating a slope jump on the real contracting line. Breakpoints of level j
form a shifted lattice of spacing |c|^j/2. Uniformity includes arbitrary phases. -/
noncomputable section
namespace Takagi
open Set Filter
open scoped Topology

/-- Precisely the points where U + x/c^j is an integer or a half-integer. -/
def kinkLattice (c U : ℝ) (j : ℕ) : Set ℝ :=
  Set.range (fun k : ℤ => c^j*((k:ℝ)/2-U))

theorem mem_kinkLattice_iff {c U x : ℝ} (hc : c ≠ 0) (j : ℕ) :
    x ∈ kinkLattice c U j ↔ ∃ k : ℤ, 2*(U+x/c^j) = k := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,by field_simp [pow_ne_zero j hc]; ring⟩
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    field_simp [pow_ne_zero j hc] at h; linarith

/-- Two distinct levels have at most one common kink. -/
theorem real_kink_intersection {c : ℝ} (irr : ∀ n : ℕ, 0 < n → Irrational (c^n))
    (U : ℕ → ℝ) {i j : ℕ} (hij : i ≠ j) :
    (kinkLattice c (U i) i ∩ kinkLattice c (U j) j).Subsingleton := by
  have hc : c ≠ 0 := by
    intro hz; simpa [hz] using irr 1 (by decide)
  have ordered (i j : ℕ) (hlt : i < j) :
      (kinkLattice c (U i) i ∩ kinkLattice c (U j) j).Subsingleton := by
    rintro x ⟨⟨a,ha⟩,⟨d,hd⟩⟩ y ⟨⟨a',ha'⟩,⟨d',hd'⟩⟩
    by_cases same : d = d'
    · simp only [←hd,←hd',same]
    have D : ((d-d':ℤ):ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr same
    have H : c^i*((a-a':ℤ):ℝ) = c^j*((d-d':ℤ):ℝ) := by
      push_cast; linarith
    have hpow : c^j = c^i*c^(j-i) := by rw [← pow_add,Nat.add_sub_of_le hlt.le]
    rw [hpow,mul_assoc] at H
    have eq := mul_left_cancel₀ (pow_ne_zero i hc) H
    apply False.elim
    apply irr (j-i) (Nat.sub_pos_of_lt hlt)
    exact ⟨((a-a':ℤ):ℚ)/(d-d':ℤ),by push_cast; apply (div_eq_iff (by exact_mod_cast sub_ne_zero.mpr same)).mpr; push_cast at eq; exact eq⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered i j h
  · simpa only [inter_comm] using ordered j i h

private theorem many_nearby_kinks {c : ℝ} (hc : c ≠ 0) (j M : ℕ) (u x : ℝ) :
    ∃ S : Finset ℝ, S.card = M+1 ∧ ∀ y ∈ S, y ∈ kinkLattice c u j ∧
      |y-x| ≤ |c|^j*((M:ℝ)+1) := by
  let d := c^j
  have hd : d ≠ 0 := pow_ne_zero j hc
  let v := 2*(u+x/d)
  let k := round v
  let f (i : ℕ) := d*((((k:ℝ)+i)/2)-u)
  have inj : Function.Injective f := by
    intro i l eq
    have H := mul_left_cancel₀ hd eq
    have h : (i:ℝ) = l := by linarith
    exact_mod_cast h
  let S := (Finset.range (M+1)).image f
  refine ⟨S,by simp [S,Finset.card_image_of_injective _ inj],?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨⟨k+(i:ℤ),by simp [f,d]⟩,?_⟩
  have herr : |(k:ℝ)-v| ≤ 1/2 := by rw [abs_sub_comm]; exact abs_sub_round v
  have id : f i - x = (d/2)*(((k:ℝ)-v)+i) := by dsimp [v,f]; field_simp; ring
  have hiM : (i:ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [id,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (|d|/2)*(|(k:ℝ)-v| + |(i:ℝ)|) := by gcongr; exact abs_add_le _ _
    _ ≤ (|d|/2)*(1/2+M) := by rw [abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)]; gcongr
    _ ≤ |c|^j*((M:ℝ)+1) := by rw [show |d| = |c|^j by simp [d,abs_pow]]; nlinarith [pow_nonneg (abs_nonneg c) j, mul_nonneg (pow_nonneg (abs_nonneg c) j) (Nat.cast_nonneg M)]

/-- In every open interval, at every sufficiently large j, one level-j kink
avoids all other levels up to j+h. The cutoff is independent of the phases. -/
theorem unmatched_real_kink {c : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0 < n → Irrational (c^n)) (h : ℕ) (x r : ℝ) (hr : 0 < r) :
    ∀ᶠ j : ℕ in atTop, ∀ U : ℕ → ℝ, ∃ y : ℝ, |y-x| < r ∧ y ∈ kinkLattice c (U j) j ∧
      ∀ i ≤ j+h, i ≠ j → y ∉ kinkLattice c (U i) i := by
  classical
  have nz : c ≠ 0 := by intro e; simpa [e] using irr 1 (by decide)
  have lim : Tendsto (fun j : ℕ => |c|^j*((j:ℝ)+h+2)) atTop (𝓝 0) := by
    have A := tendsto_self_mul_const_pow_of_lt_one (abs_nonneg c) hc
    have B := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg c) hc).mul_const ((h:ℝ)+2)
    convert A.add B using 1
    · ext j; ring
    · ring
  filter_upwards [lim.eventually (gt_mem_nhds hr)] with j size
  intro U
  let M := j+h+1
  obtain ⟨S,card,near⟩ := many_nearby_kinks nz j M (U j) x
  let levels := (Finset.range (j+h+1)).erase j
  let hit (i : ℕ) := S.filter (fun y => y ∈ kinkLattice c (U i) i)
  have small (i : ℕ) (hi : i ∈ levels) : (hit i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨hyS,hyI⟩ := Finset.mem_filter.mp hy
    obtain ⟨hzS,hzI⟩ := Finset.mem_filter.mp hz
    exact real_kink_intersection irr U (Finset.ne_of_mem_erase hi)
      ⟨hyI,(near y hyS).1⟩ ⟨hzI,(near z hzS).1⟩
  have count : (levels.biUnion hit).card ≤ M := calc
    _ ≤ levels.card*1 := Finset.card_biUnion_le_card_mul _ _ _ small
    _ ≤ M := by simpa [levels,M] using (Finset.card_le_card (Finset.erase_subset j (Finset.range (j+h+1))))
  have missing : ¬ S ⊆ levels.biUnion hit := by
    intro all; have := Finset.card_le_card all; omega
  obtain ⟨y,hy,miss⟩ := Finset.not_subset.mp missing
  refine ⟨y,(near y hy).2.trans_lt ?_,(near y hy).1,?_⟩
  · convert size using 1; dsimp [M]; push_cast; ring
  · intro i hi ne hyi
    exact miss (Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨ne,Finset.mem_range.mpr (by omega)⟩,
      Finset.mem_filter.mpr ⟨hy,hyi⟩⟩)

/-- A rational power would have the same value under both embeddings, although
one modulus expands and the other contracts. -/
theorem real_conjugate_powers_irrational {K : Type*} [Field K] [CharZero K]
    (σ τ : K →+* ℝ) (u : K) (hb : 1 < σ u) (hc : |τ u| < 1) :
    ∀ n : ℕ, 0 < n → Irrational ((τ u)^n) := by
  intro n hn
  rintro ⟨r,e⟩
  have inside : (r:K) = u^n := τ.injective (by simpa using e)
  have outside : (r:ℝ) = (σ u)^n := by simpa using congrArg σ inside
  have big := one_lt_pow₀ hb hn.ne'
  have small := pow_lt_one₀ (abs_nonneg (τ u)) hc hn.ne'
  rw [←abs_pow,←e, outside,abs_of_pos (by positivity : 0 < (σ u)^n)] at small
  linarith

/-- All positive powers of the contracting golden conjugate are irrational. -/
theorem goldenConj_powers_irrational : ∀ n : ℕ, 0<n → Irrational (goldenConj^n) := by
  intro n hn
  rintro ⟨q,hq⟩
  apply gold_irrational
  have hf := Nat.fib_pos.mpr hn
  refine ⟨((Nat.fib (n+1):ℚ)-q)/Nat.fib n,?_⟩
  push_cast
  apply (div_eq_iff (by exact_mod_cast hf.ne' : (Nat.fib n:ℝ) ≠ 0)).mpr
  linarith [fib_golden_conj_exp n]

/-- The arithmetic condition on the kink lattices holds at the golden ratio. -/
theorem golden_unmatched_kink (h : ℕ) (x r : ℝ) (hr : 0 < r) :
    ∀ᶠ j : ℕ in atTop, ∀ U : ℕ → ℝ, ∃ y : ℝ, |y-x| < r ∧
      y ∈ kinkLattice goldenConj (U j) j ∧
      ∀ i ≤ j+h, i ≠ j → y ∉ kinkLattice goldenConj (U i) i :=
  unmatched_real_kink (abs_lt.mpr ⟨neg_one_lt_goldConj,goldConj_neg.trans zero_lt_one⟩)
    goldenConj_powers_irrational h x r hr

end Takagi
