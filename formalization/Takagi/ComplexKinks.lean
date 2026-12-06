import Takagi.KinkJump

/-! Unmatched kinks for rotating complex conjugates. A transverse slice
avoids countably many intersections. Each parallel competing level then
eliminates at most one candidate in the chosen level. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Filter
open scoped Topology

/-- The kink locus of level j of the complex past-slope function. -/
def complexKinkLevel (c : ℂ) (u : ℝ) (j : ℕ) : Set ℂ :=
  {w | ∃ k : ℤ, 2*(u+(w/c^j).re) = k}

theorem conjugate_powers_not_rational {K : Type*} [Field K] [CharZero K]
    (σ : K →+* ℝ) (τ : K →+* ℂ) (u : K) (hb : 1 < σ u) (hc : ‖τ u‖ < 1)
    (n : ℕ) (hn : 0<n) (r : ℚ) : (τ u)^n ≠ (r:ℂ) := by
  intro eq
  have inside : u^n = (r:K) := τ.injective (by simpa using eq)
  have outside : (σ u)^n = (r:ℝ) := by simpa using congrArg σ inside
  have small := pow_lt_one₀ (norm_nonneg (τ u)) hc hn.ne'
  rw [← norm_pow,eq] at small
  have big := one_lt_pow₀ hb hn.ne'
  have nr : ‖(r:ℂ)‖ = |(r:ℝ)| := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  rw [nr,←outside,abs_of_pos (by positivity)] at small
  linarith

/-- The arithmetic split supplies the same complex number for the true
phase translations and the noncoincidence of the kink levels. -/
theorem remote_conjugate_directions {b ξ : ℝ} (hb : 1<b) (hξ : ξ≠0)
    (tail : ∀ n : ℕ, FutureFrequency b n ξ) :
    ∃ c : ℂ, c≠0 ∧ ‖c‖<1 ∧ (∀ n : ℕ, 0<n → ∀ r : ℚ, c^n≠(r:ℂ)) ∧
      ∀ z : ℂ, (fun j : ℤ => (((z*c^j).re:ℝ):PhaseCircle)) ∈ orbitGroup b := by
  obtain ⟨P,c,_,irr,br,cr,pos,small,translations⟩ :=
    contracting_phase_of_remote_frequency hb hξ tail
  let f := P.map (algebraMap ℤ ℚ)
  letI : Fact (Irreducible f) := ⟨irr⟩
  have r : f.eval₂ (algebraMap ℚ ℝ) b = 0 := (Polynomial.aeval_map_algebraMap ℚ b P).trans br
  have s : f.eval₂ (algebraMap ℚ ℂ) c = 0 := (Polynomial.aeval_map_algebraMap ℚ c P).trans cr
  let σ := AdjoinRoot.lift (algebraMap ℚ ℝ) b r
  let τ := AdjoinRoot.lift (algebraMap ℚ ℂ) c s
  refine ⟨c,norm_pos_iff.mp pos,small,?_,translations⟩
  simpa only [σ,τ,AdjoinRoot.lift_root] using conjugate_powers_not_rational σ τ (AdjoinRoot.root f)
    (by simpa only [σ,AdjoinRoot.lift_root] using hb) (by simpa only [τ,AdjoinRoot.lift_root] using small)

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
    ∃ t : ℝ, |t-u| < 1 ∧ ∀ i a : ℕ, (R i).im ≠ 0 → ∀ k : ℤ,
      2*(U i+(R i).re*s a-(R i).im*t) ≠ k := by
  let f (v : ℕ × ℕ × ℤ) := (U v.1+(R v.1).re*s v.2.1-(v.2.2:ℝ)/2)/(R v.1).im
  have null := (countable_range f).measure_zero (volume : Measure ℝ)
  have pos : 0 < volume (Ioo (u-1) (u+1)) := by
    rw [Real.volume_Ioo,ENNReal.ofReal_pos]; linarith
  obtain ⟨t,ht,miss⟩ : (Ioo (u-1) (u+1) \ range f).Nonempty :=
    nonempty_of_measure_ne_zero (by rw [measure_diff_null null]; exact pos.ne')
  refine ⟨t,abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  intro i a im k eq
  apply miss
  refine ⟨(i,a,k),?_⟩
  change _ / (R i).im = t
  apply (div_eq_iff im).2
  linarith

private lemma parallel_index_unique (R : ℂ) (irr : ∀ r : ℚ, R ≠ (r:ℂ))
    (flat : R.im = 0) (u s : ℝ) {a b : ℕ}
    (ha : ∃ k : ℤ, 2*(u+R.re*(s+a/2))=k)
    (hb : ∃ k : ℤ, 2*(u+R.re*(s+b/2))=k) : a=b := by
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

/-- Every open complex disc contains a level-j kink missed by all other
levels through j+h, for all sufficiently large j uniformly in the phases.
The witness avoids the intersections with every transverse level at once. -/
theorem unmatched_complex_kink {c : ℂ} (nz : c ≠ 0) (hc : ‖c‖ < 1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) (h : ℕ) (x : ℂ) (r : ℝ) (hr : 0<r) :
    ∀ᶠ j : ℕ in atTop, ∀ U : ℕ → ℝ, ∃ y ∈ Metric.ball x r,
      y ∈ complexKinkLevel c (U j) j ∧
      ∀ i ≤ j+h, i ≠ j → y ∉ complexKinkLevel c (U i) i := by
  classical
  have lim : Tendsto (fun j : ℕ => ‖c‖^j*((j:ℝ)+h+4)) atTop (𝓝 0) := by
    have A := tendsto_self_mul_const_pow_of_lt_one (norm_nonneg c) hc
    have B := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc).mul_const ((h:ℝ)+4)
    convert A.add B using 1
    · ext j; ring
    · ring
  filter_upwards [lim.eventually (gt_mem_nhds hr)] with j size
  intro U
  let z := x/c^j
  let k := round (2*(U j+z.re))
  let s := (k:ℝ)/2-U j
  let R (i : ℕ) := c^j/c^i
  let S (a : ℕ) := s+(a:ℝ)/2
  obtain ⟨t,near,transv⟩ := transverse_parameter U R S z.im
  let Y (a : ℕ) := c^j*Complex.mk (S a) t
  have phase (i a : ℕ) : (Y a/c^i).re = (R i).re*S a-(R i).im*t := by
    have eq : Y a/c^i = R i*Complex.mk (S a) t := by dsimp [Y,R]; ring
    rw [eq,Complex.mul_re]
  let lev := (Finset.range (j+h+1)).erase j
  let cand := Finset.range (j+h+2)
  let hit (i : ℕ) := cand.filter (fun a => Y a ∈ complexKinkLevel c (U i) i)
  have counted (i : ℕ) (hi : i ∈ lev) : (hit i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨l,hl⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hb).2
    rw [phase] at hl hp
    by_cases flat : (R i).im=0
    · apply parallel_index_unique (R i) (level_ratio_not_rational nz irr (Finset.ne_of_mem_erase hi)) flat (U i) s
      · exact ⟨l,by simpa [flat,S] using hl⟩
      · exact ⟨p,by simpa [flat,S] using hp⟩
    · exact (transv i a flat l (by linarith)).elim
  have bound : (lev.biUnion hit).card ≤ j+h+1 := calc
    _ ≤ lev.card*1 := Finset.card_biUnion_le_card_mul _ _ _ counted
    _ ≤ _ := by simpa [lev] using Finset.card_le_card (Finset.erase_subset j (Finset.range (j+h+1)))
  have miss : ¬ cand ⊆ lev.biUnion hit := by
    intro sub; have := Finset.card_le_card sub; simp [cand] at this; omega
  obtain ⟨a,ha,miss⟩ := Finset.not_subset.mp miss
  have ha' : a < j+h+2 := Finset.mem_range.mp ha
  have sclose : |s-z.re| ≤ 1 := by
    have roundBound := abs_sub_round (2*(U j+z.re))
    have := abs_le.mp roundBound
    dsimp [s,k]; apply abs_le.mpr; constructor <;> linarith [this.1,this.2]
  have distance : ‖Complex.mk (S a) t-z‖ ≤ (j:ℝ)+h+4 := by
    have id : Complex.mk (S a) t-z = (((S a-z.re):ℝ):ℂ)+((t-z.im:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp
    rw [id]
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have ax : (a:ℝ) ≤ (j:ℝ)+h+2 := by exact_mod_cast ha'.le
    have shift : |S a-z.re| ≤ |s-z.re| + (a:ℝ)/2 := by
      rw [show S a-z.re=(s-z.re)+(a:ℝ)/2 by dsimp [S]; ring]
      simpa only [abs_of_nonneg (show (0:ℝ)≤a/2 by positivity)] using abs_add_le (s-z.re) ((a:ℝ)/2)
    linarith [show (0:ℝ) ≤ j by positivity, show (0:ℝ) ≤ h by positivity]
  refine ⟨Y a,?_,?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm]
    have id : Y a-x=c^j*(Complex.mk (S a) t-z) := by dsimp [Y,z]; field_simp [pow_ne_zero j nz]; ring
    rw [id,norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left distance (pow_nonneg (norm_nonneg c) j)).trans_lt size
  · refine ⟨k+(a:ℤ),?_⟩
    simp [Y,mul_div_cancel_left₀ _ (pow_ne_zero j nz),S,s]; ring
  · intro i hi diff bad
    exact miss (Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨diff,Finset.mem_range.mpr (by omega)⟩,
      Finset.mem_filter.mpr ⟨ha,bad⟩⟩)

end Takagi
