import Takagi.Prof.Basic
import Takagi.PhaseMarginals
import Takagi.ParentPastCells

/-! # Piecewise affine profiles

A normalized profile is *piecewise affine* when finitely many knots per
period cut the line into pieces on which it is affine. Its right slope is
then a bounded measurable step function. For a stationary law, all past
coordinates stay inside their pieces throughout a common neighbourhood of
the origin, so a perturbation of the past changes the two-sided height by an
exactly linear function there, with the difference of the past slopes as
derivative. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- A normalized profile with finitely many affine pieces per period. -/
class PLProfile extends Profile where
  /-- number of knots per period -/
  N : ℕ
  /-- the knots in one period -/
  knot : Fin N → ℝ
  knot_mem : ∀ i, knot i ∈ Ico (0:ℝ) 1
  /-- the right slope -/
  slope : ℝ → ℝ
  measurable_slope : Measurable slope
  slope_add_one : ∀ x, slope (x+1) = slope x
  /-- affine on every piece, with the right slope -/
  incr : ∀ x y, (∀ i (k : ℤ), knot i + k ∉ Ioc (min x y) (max x y)) → fn y - fn x = slope x * (y - x)
  /-- the slope is not constant -/
  slope_ne : ∃ x y, slope x ≠ slope y

namespace Prof
variable [PLProfile]

/-- Two points lie in one affine piece. -/
def SamePiece (x y : ℝ) : Prop := ∀ i (k : ℤ), PLProfile.knot i + k ∉ Ioc (min x y) (max x y)

/-- The right slope of the profile. -/
def slope (x : ℝ) : ℝ := PLProfile.slope x

theorem measurable_slope : Measurable slope := PLProfile.measurable_slope

theorem slope_add_one (x : ℝ) : slope (x+1) = slope x := PLProfile.slope_add_one x

theorem slope_add_int (x : ℝ) (k : ℤ) : slope (x + k) = slope x := by
  induction k using Int.induction_on with
  | hz => simp
  | hp n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, slope_add_one, ih]
  | hn n ih =>
    rw [← ih, ← slope_add_one]; congr 1; push_cast; ring

theorem increment_on_piece {x y : ℝ} (h : SamePiece x y) : tent y - tent x = slope x * (y - x) :=
  PLProfile.incr x y h

theorem samePiece_comm {x y : ℝ} : SamePiece x y ↔ SamePiece y x := by
  simp only [SamePiece, min_comm, max_comm]

/-- To the right of every point there is a knot-free interval. -/
theorem exists_clear_right (x : ℝ) : ∃ ε > 0, ∀ i (k : ℤ), PLProfile.knot i + k ∉ Ioc x (x+ε) := by
  classical
  let S : Finset ℝ := (Finset.univ : Finset (Fin PLProfile.N)).image
    (fun i => PLProfile.knot i + (⌊x - PLProfile.knot i⌋ + 1 : ℤ))
  have pos : ∀ s ∈ S, x < s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have := Int.lt_floor_add_one (x - PLProfile.knot i)
    push_cast; linarith
  by_cases ne : S.Nonempty
  · refine ⟨(S.min' ne - x)/2, half_pos (sub_pos.2 (pos _ (S.min'_mem ne))), ?_⟩
    intro i k hk
    have mem : PLProfile.knot i + (⌊x - PLProfile.knot i⌋ + 1 : ℤ) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have le := S.min'_le _ mem
    have k1 : ⌊x - PLProfile.knot i⌋ + 1 ≤ k := by
      have : x - PLProfile.knot i < k := by linarith [hk.1]
      have := Int.floor_lt.2 (show x - PLProfile.knot i < (k:ℝ) from this)
      omega
    have : ((⌊x - PLProfile.knot i⌋ + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast k1
    linarith [hk.2, pos _ (S.min'_mem ne)]
  · refine ⟨1, one_pos, fun i k _ => ne ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩

theorem samePiece_of_clear {x ε y : ℝ} (hc : ∀ i (k : ℤ), PLProfile.knot i + k ∉ Ioc x (x+ε))
    (h0 : x ≤ y) (h1 : y ≤ x + ε) : SamePiece x y ∧ SamePiece y (x+ε) := by
  constructor
  · intro i k hk
    rw [min_eq_left h0, max_eq_right h0] at hk
    exact hc i k ⟨hk.1, hk.2.trans h1⟩
  · intro i k hk
    rw [min_eq_left h1, max_eq_right h1] at hk
    exact hc i k ⟨lt_of_le_of_lt h0 hk.1, hk.2⟩

/-- The right slope is at most one in modulus. -/
theorem abs_slope_le (x : ℝ) : |slope x| ≤ 1 := by
  obtain ⟨ε, εp, hc⟩ := exists_clear_right x
  have hε := (samePiece_of_clear hc le_rfl (by linarith)).2
  have e := increment_on_piece hε
  have l := abs_tent_sub_le (x + ε) x
  rw [e, abs_mul, show x + ε - x = ε by ring, abs_of_pos εp] at l
  exact le_of_mul_le_mul_right (by linarith) εp

/-- The right slope is constant on a right neighbourhood of every point. -/
theorem slope_right_const (x : ℝ) : ∃ ε > 0, ∀ y, x ≤ y → y < x + ε → slope y = slope x := by
  obtain ⟨ε, εp, hc⟩ := exists_clear_right x
  refine ⟨ε, εp, fun y h0 h1 => ?_⟩
  obtain ⟨p1, p2⟩ := samePiece_of_clear hc h0 h1.le
  have e1 := increment_on_piece p1
  have e2 := increment_on_piece p2
  have e3 := increment_on_piece (samePiece_of_clear hc le_rfl (by linarith)).2
  have : (slope y - slope x) * (x + ε - y) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

theorem slope_circle {x y : ℝ} (h : (x : PhaseCircle) = (y : PhaseCircle)) : slope x = slope y := by
  obtain ⟨k, hk⟩ := circle_lifts_int h
  rw [hk, slope_add_int]

/-! ### The piece index -/

/-- The piece index: the number of knot points up to `x`, normalized so that it
jumps exactly at the knots. Two points lie in one piece iff their indices agree. -/
def pidx (x : ℝ) : ℤ := ∑ i, ⌊x - PLProfile.knot i⌋

theorem pidx_add_int (x : ℝ) (k : ℤ) : pidx (x + k) = pidx x + PLProfile.N * k := by
  simp only [pidx]
  rw [show (∑ i, ⌊x + k - PLProfile.knot i⌋) = ∑ i, (⌊x - PLProfile.knot i⌋ + k) by
    apply Finset.sum_congr rfl; intro i _; rw [show x + k - PLProfile.knot i = (x - PLProfile.knot i) + k by ring,
      Int.floor_add_intCast]]
  rw [Finset.sum_add_distrib]; simp [mul_comm]

theorem pidx_mono : Monotone pidx := fun x y h =>
  Finset.sum_le_sum fun i _ => Int.floor_mono (by linarith)

theorem measurable_pidx : Measurable pidx :=
  Finset.measurable_sum _ fun i _ => Int.measurable_floor.comp (measurable_id.sub measurable_const)

theorem samePiece_iff_pidx {x y : ℝ} : SamePiece x y ↔ pidx x = pidx y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [samePiece_comm, this (le_of_not_le hxy), eq_comm]
  have each : SamePiece x y ↔ ∀ i, ⌊x - PLProfile.knot i⌋ = ⌊y - PLProfile.knot i⌋ := by
    simp only [SamePiece, min_eq_left hxy, max_eq_right hxy]
    constructor
    · intro h i
      apply le_antisymm (Int.floor_mono (by linarith))
      by_contra lt; push_neg at lt
      -- the integer ⌊y - κ⌋ lies in (x - κ, y - κ]
      apply h i ⌊y - PLProfile.knot i⌋
      constructor
      · have := Int.lt_floor_add_one (x - PLProfile.knot i)
        have : ((⌊x - PLProfile.knot i⌋ + 1 : ℤ) : ℝ) ≤ ⌊y - PLProfile.knot i⌋ := by exact_mod_cast lt
        push_cast at this; linarith
      · linarith [Int.floor_le (y - PLProfile.knot i)]
    · intro h i k hk
      have a := h i
      have l1 : k ≤ ⌊y - PLProfile.knot i⌋ := Int.le_floor.2 (by linarith [hk.2])
      have l2 : ⌊x - PLProfile.knot i⌋ < k := Int.floor_lt.2 (by linarith [hk.1])
      omega
  rw [each]
  constructor
  · intro h; simp only [pidx]; exact Finset.sum_congr rfl fun i _ => h i
  · intro h i
    have le : ∀ j, ⌊x - PLProfile.knot j⌋ ≤ ⌊y - PLProfile.knot j⌋ := fun j => Int.floor_mono (by linarith)
    by_contra ne
    have lt : ∑ j, ⌊x - PLProfile.knot j⌋ < ∑ j, ⌊y - PLProfile.knot j⌋ :=
      Finset.sum_lt_sum (fun j _ => le j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (le i) ne⟩
    simp only [pidx] at h
    omega

theorem increment_of_pidx {x y : ℝ} (h : pidx y = pidx x) : tent y - tent x = slope x * (y - x) :=
  increment_on_piece (samePiece_iff_pidx.2 h.symm)

theorem slope_eq_of_samePiece {x y : ℝ} (h : SamePiece x y) : slope y = slope x := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this (samePiece_comm.1 h) (le_of_not_le hxy)).symm
  obtain ⟨ε, εp, hc⟩ := exists_clear_right y
  have h2 : SamePiece x (y + ε) := by
    intro i k hk
    rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hk
    rcases le_or_lt (PLProfile.knot i + k) y with le | lt
    · exact h i k (by rw [min_eq_left hxy, max_eq_right hxy]; exact ⟨hk.1, le⟩)
    · exact hc i k ⟨lt, hk.2⟩
  have e1 := increment_on_piece h
  have e2 := increment_on_piece h2
  have e3 := increment_on_piece (samePiece_of_clear hc le_rfl (by linarith)).2
  have : (slope y - slope x) * ε = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

theorem slope_eq_of_pidx {x y : ℝ} (h : pidx x = pidx y) : slope x = slope y :=
  (slope_eq_of_samePiece (samePiece_iff_pidx.2 h)).symm

/-- Away from the knots the piece index is locally constant. -/
theorem pidx_eventually_eq {x : ℝ} (hx : ∀ i (k : ℤ), x ≠ PLProfile.knot i + k) :
    ∀ᶠ y in 𝓝 x, pidx y = pidx x := by
  have each : ∀ i, ∀ᶠ y in 𝓝 x, ⌊y - PLProfile.knot i⌋ = ⌊x - PLProfile.knot i⌋ := by
    intro i
    have lo : (⌊x - PLProfile.knot i⌋ : ℝ) < x - PLProfile.knot i :=
      lt_of_le_of_ne (Int.floor_le _) (fun e => hx i ⌊x - PLProfile.knot i⌋ (by linarith))
    have hi := Int.lt_floor_add_one (x - PLProfile.knot i)
    have c : ContinuousAt (fun y : ℝ => y - PLProfile.knot i) x := by fun_prop
    filter_upwards [c (isOpen_Ioo.mem_nhds ⟨lo, hi⟩)] with y hy
    exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
  filter_upwards [(Filter.eventually_all.2 each)] with y hy
  simp only [pidx]; exact Finset.sum_congr rfl fun i _ => hy i

theorem slope_eventually_eq {x : ℝ} (hx : ∀ i (k : ℤ), x ≠ PLProfile.knot i + k) :
    ∀ᶠ y in 𝓝 x, slope y = slope x := by
  filter_upwards [pidx_eventually_eq hx] with y hy using slope_eq_of_pidx hy

/-! ### A knot with a slope jump -/

/-- To the left of every point there is a knot-free interval. -/
theorem exists_clear_left (x : ℝ) : ∃ ε > 0, ∀ i (k : ℤ), PLProfile.knot i + k ∉ Ico (x-ε) x := by
  classical
  let S : Finset ℝ := (Finset.univ : Finset (Fin PLProfile.N)).image
    (fun i => PLProfile.knot i + (⌈x - PLProfile.knot i⌉ - 1 : ℤ))
  have neg : ∀ s ∈ S, s < x := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have := Int.ceil_lt_add_one (x - PLProfile.knot i)
    push_cast; linarith
  by_cases ne : S.Nonempty
  · refine ⟨(x - S.max' ne)/2, half_pos (sub_pos.2 (neg _ (S.max'_mem ne))), ?_⟩
    intro i k hk
    have mem : PLProfile.knot i + (⌈x - PLProfile.knot i⌉ - 1 : ℤ) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have le := S.le_max' _ mem
    have k1 : k ≤ ⌈x - PLProfile.knot i⌉ - 1 := by
      have : (k:ℝ) < x - PLProfile.knot i := by linarith [hk.2]
      have := Int.lt_ceil.2 this
      omega
    have : (k:ℝ) ≤ ((⌈x - PLProfile.knot i⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast k1
    linarith [hk.1, neg _ (S.max'_mem ne)]
  · exact ⟨1, one_pos, fun i k _ => ne ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩

/-- The slope is constant on a left neighbourhood of every point. -/
theorem slope_left_const (x : ℝ) : ∃ ε > 0, ∀ y, x - ε < y → y < x → slope y = slope (x - ε/2) := by
  obtain ⟨ε, εp, hc⟩ := exists_clear_left x
  refine ⟨ε, εp, fun y h0 h1 => slope_eq_of_samePiece ?_⟩
  intro i k hk
  apply hc i k
  constructor
  · exact le_of_lt (lt_of_le_of_lt (le_min (by linarith) h0.le) hk.1)
  · exact lt_of_le_of_lt hk.2 (max_lt (by linarith) h1)

/-- Some point carries a genuine jump of the slope. -/
theorem exists_jump : ∃ κ ε sl sr : ℝ, 0 < ε ∧ sl ≠ sr ∧
    (∀ y, κ - ε < y → y < κ → slope y = sl) ∧ (∀ y, κ ≤ y → y < κ + ε → slope y = sr) := by
  by_contra no
  push_neg at no
  -- then the slope is locally constant, hence constant
  have loc : IsLocallyConstant slope := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨ε₁, p₁, h₁⟩ := slope_left_const x
    obtain ⟨ε₂, p₂, h₂⟩ := slope_right_const x
    have same : slope (x - ε₁/2) = slope x := by
      by_contra ne
      obtain ⟨y, a, b, c⟩ := no x (min ε₁ ε₂) (slope (x - ε₁/2)) (slope x) (lt_min p₁ p₂) ne
        (fun y a b => h₁ y (by linarith [min_le_left ε₁ ε₂]) b)
      exact c (h₂ y a (b.trans_le (by linarith [min_le_right ε₁ ε₂])))
    filter_upwards [Ioo_mem_nhds (show x - ε₁ < x by linarith) (show x < x + ε₂ by linarith)] with y hy
    rcases lt_or_ge y x with lt | ge
    · rw [h₁ y hy.1 lt, same]
    · exact h₂ y ge hy.2
  obtain ⟨x, y, ne⟩ := PLProfile.slope_ne
  exact ne (loc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y))

/-! ### Clearance of the knots -/

/-- The cut points used for clearance: knots, knots shifted by one, `0` and `1`. -/
def cutPoint : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2 → ℝ
  | .inl i => PLProfile.knot i
  | .inr (.inl i) => PLProfile.knot i + 1
  | .inr (.inr j) => j.val

/-- If neither of two nearby points, one of them in `(0,1]`, lies on the other
side of a cut, they are in the same piece. -/
theorem samePiece_of_cuts {z w : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) (hwz : |w - z| < 1)
    (h : ∀ c, (w < cutPoint c ↔ z < cutPoint c) ∧ w ≠ cutPoint c) : SamePiece z w := by
  intro i k hk
  have k0 := (PLProfile.knot_mem i)
  have w0 : 0 < w := by
    have := (h (.inr (.inr 0))).1; simp only [cutPoint, Fin.val_zero, Nat.cast_zero] at this
    rcases lt_or_ge w 0 with hw | hw
    · exact absurd (this.1 hw) (not_lt.2 hz.1.le)
    · exact lt_of_le_of_ne hw (fun e => (h (.inr (.inr 0))).2 (by simp [cutPoint, e]))
  have ab := abs_lt.1 hwz
  have lo : 0 < PLProfile.knot i + k := lt_of_le_of_lt (le_min hz.1.le w0.le) hk.1
  have hi : PLProfile.knot i + k < 2 := lt_of_le_of_lt hk.2 (max_lt (by linarith [hz.2]) (by linarith [hz.2]))
  have kk : k = 0 ∨ k = 1 := by
    have a : (-1:ℝ) < k := by linarith [k0.2]
    have b' : (k:ℝ) < 2 := by linarith [k0.1]
    have a' : -1 < k := by exact_mod_cast a
    have b'' : k < 2 := by exact_mod_cast b'
    omega
  let c : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2 := if k = 0 then .inl i else .inr (.inl i)
  have ec : cutPoint c = PLProfile.knot i + k := by
    rcases kk with rfl | rfl <;> simp [c, cutPoint]
  obtain ⟨iff, ne⟩ := h c
  rw [ec] at iff ne
  rcases le_total z w with hzw | hzw
  · rw [min_eq_left hzw, max_eq_right hzw] at hk
    have : PLProfile.knot i + k < w := lt_of_le_of_ne hk.2 (Ne.symm ne)
    exact (not_lt.2 this.le) (iff.2 hk.1)
  · rw [min_eq_right hzw, max_eq_left hzw] at hk
    exact (not_lt.2 hk.2) (iff.1 hk.1)

/-- At almost every phase of a translation invariant law, the past coordinates
stay in their affine pieces throughout one neighbourhood of the origin. -/
theorem stationary_past_samePiece {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ d : ℝ, 0<d ∧ ∀ t, |t|<d → ∀ n : ℕ,
      SamePiece (phaseLift (V (Int.negSucc n))) (phaseLift (V (Int.negSucc n))+b^(Int.negSucc n)*t) := by
  have b0 := zero_lt_one.trans hb
  let u (n : ℕ) (_ : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) (V : PhaseSpace) := phaseLift (V (Int.negSucc n))
  let a (_ : ℕ) (c : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) := cutPoint c
  let v (n : ℕ) (_ : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) (_ : PhaseSpace) := b^(Int.negSucc n)
  have pres (n : ℕ) := measurePreserving_phaseLift.comp (stationary_phase_coordinate_uniform b0.ne' μ inv (Int.negSucc n))
  have speed (n : ℕ) c (V : PhaseSpace) : |v n c V| ≤ 1*(b⁻¹)^n := by
    simp only [v, one_mul, zpow_negSucc, ← inv_pow, abs_of_pos (pow_pos (inv_pos.mpr b0) _)]
    exact pow_le_pow_of_le_one (inv_nonneg.mpr b0.le) (inv_lt_one_of_one_lt₀ hb).le (by omega)
  have data := past_affine_cuts_stable (μ : Measure PhaseSpace) u a (fun n _ => (pres n).measurable)
    (fun n _ => (pres n).map_eq.le.trans Measure.restrict_le_self) (inv_nonneg.mpr b0.le)
    (inv_lt_one_of_one_lt₀ hb) zero_lt_one v speed
  filter_upwards [data] with V g
  obtain ⟨d, pos, H⟩ := g
  refine ⟨min d 1, lt_min pos one_pos, fun t ht n => samePiece_of_cuts (phaseLift_spec _).1 ?_
    (fun c => H t (ht.trans_le (min_le_left _ _)) n c)⟩
  rw [add_sub_cancel_left, abs_mul]
  have e : |b^(Int.negSucc n)| ≤ 1 := by
    rw [zpow_negSucc, abs_inv, abs_pow, abs_of_pos b0]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)
  calc |b^(Int.negSucc n)| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right e (abs_nonneg t)
    _ < 1 := by rw [one_mul]; exact ht.trans_le (min_le_right _ _)

/-- A common clearance for a sequence of circle coordinates with uniform
marginals, in the form of piece indices. -/
theorem stationary_scaled_avoids_knots {b q : ℝ} (hb : b ≠ 0) (hq : 0 ≤ q) (h1 : q < 1)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ)
    (index : ℕ → ℤ) (speedAt : ℕ → ℝ) (bound : ∀ n : ℕ, |speedAt n| ≤ q^n) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ d : ℝ, 0<d ∧ ∀ t, |t|<d → ∀ n : ℕ,
      pidx (phaseLift (V (index n))+speedAt n*t) = pidx (phaseLift (V (index n))) := by
  let u (n : ℕ) (_ : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) (V : PhaseSpace) := phaseLift (V (index n))
  let a (_ : ℕ) (c : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) := cutPoint c
  let v (n : ℕ) (_ : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) (_ : PhaseSpace) := speedAt n
  have pres (n : ℕ) := measurePreserving_phaseLift.comp (stationary_phase_coordinate_uniform hb μ inv (index n))
  have speed (n : ℕ) c (V : PhaseSpace) : |v n c V| ≤ 1*q^n := by simpa [v] using bound n
  have data := past_affine_cuts_stable (μ : Measure PhaseSpace) u a (fun n _ => (pres n).measurable)
    (fun n _ => (pres n).map_eq.le.trans Measure.restrict_le_self) hq h1 zero_lt_one v speed
  filter_upwards [data] with V g
  obtain ⟨d, pos, H⟩ := g
  refine ⟨min d 1, lt_min pos one_pos, fun t ht n => ?_⟩
  have sp := samePiece_of_cuts (phaseLift_spec (V (index n))).1 (w := phaseLift (V (index n)) + speedAt n * t) ?_
    (fun c => H t (ht.trans_le (min_le_left _ _)) n c)
  · exact (samePiece_iff_pidx.1 sp).symm
  rw [add_sub_cancel_left, abs_mul]
  calc |speedAt n| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right ((bound n).trans (pow_le_one₀ hq h1.le)) (abs_nonneg t)
    _ < 1 := by rw [one_mul]; exact ht.trans_le (min_le_right _ _)

/-- At almost every phase, all past coordinates stay in their pieces near the origin. -/
theorem stationary_past_avoids_knots {b : ℝ} (hb : 1<b) (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∃ d : ℝ, 0<d ∧ ∀ t, |t|<d → ∀ n : ℕ,
      pidx (phaseLift (V (Int.negSucc n))+b^(Int.negSucc n)*t) = pidx (phaseLift (V (Int.negSucc n))) := by
  filter_upwards [stationary_past_samePiece hb μ inv] with V hV
  obtain ⟨d, dp, H⟩ := hV
  exact ⟨d, dp, fun t ht n => (samePiece_iff_pidx.1 (H t ht n)).symm⟩

/-! ### Level sets of the piece index -/

theorem pidx_bounds {x : ℝ} (h0 : 0 ≤ x) (h2 : x < 2) :
    -(PLProfile.N:ℤ) ≤ pidx x ∧ pidx x ≤ PLProfile.N := by
  have each (i : Fin PLProfile.N) : -1 ≤ ⌊x - PLProfile.knot i⌋ ∧ ⌊x - PLProfile.knot i⌋ ≤ 1 := by
    have k := PLProfile.knot_mem i
    constructor
    · exact Int.le_floor.2 (by push_cast; linarith [k.2])
    · exact Int.floor_le_iff.2 (by push_cast; linarith [k.1])
  constructor
  · have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (each i).1)
    simpa [pidx] using this
  · have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (each i).2)
    simpa [pidx] using this

theorem pidx_tendsto_atTop : Tendsto (fun x : ℝ => (pidx x : ℝ)) atTop atTop := by
  have low (x : ℝ) : (PLProfile.N:ℝ)*(x-2) ≤ pidx x := by
    have each (i : Fin PLProfile.N) : x - 2 ≤ (⌊x - PLProfile.knot i⌋ : ℝ) := by
      have := Int.sub_one_lt_floor (x - PLProfile.knot i); linarith [(PLProfile.knot_mem i).2]
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [pidx]; push_cast; linarith
  rcases Nat.eq_zero_or_pos PLProfile.N with h | h
  · -- no knots: the slope is constant, which is excluded
    exfalso
    obtain ⟨x, y, ne⟩ := PLProfile.slope_ne
    apply ne
    have sp : SamePiece x y := fun i => absurd i.2 (by omega)
    exact (slope_eq_of_samePiece sp).symm
  · have Np : (0:ℝ) < PLProfile.N := by exact_mod_cast h
    have t : Tendsto (fun x : ℝ => (PLProfile.N:ℝ)*(x-2)) atTop atTop := by
      apply Tendsto.const_mul_atTop Np
      exact (tendsto_atTop_add_const_right _ (-2) tendsto_id).congr (fun x => by simp only [id]; ring)
    exact tendsto_atTop_mono low t

/-- The left end of the piece with a given index (or of the first piece beyond it). -/
def pieceStart (p : ℤ) : ℝ := sInf {y : ℝ | p ≤ pidx y}

/-- The piece index is right continuous. -/
theorem pidx_right (x : ℝ) : ∃ ε > 0, ∀ y, x ≤ y → y < x + ε → pidx y = pidx x := by
  obtain ⟨ε, εp, hc⟩ := exists_clear_right x
  exact ⟨ε, εp, fun y h0 h1 => (samePiece_iff_pidx.1 (samePiece_of_clear hc h0 h1.le).1).symm⟩

theorem le_pidx_iff (p : ℤ) (y : ℝ) : p ≤ pidx y ↔ pieceStart p ≤ y := by
  have ne : {y : ℝ | p ≤ pidx y}.Nonempty := by
    obtain ⟨y, hy⟩ := (tendsto_atTop.1 pidx_tendsto_atTop (p:ℝ)).exists
    exact ⟨y, by exact_mod_cast hy⟩
  have N1 : (1:ℝ) ≤ PLProfile.N := by
    rcases Nat.eq_zero_or_pos PLProfile.N with h | h
    · exfalso
      obtain ⟨x, y, ne⟩ := PLProfile.slope_ne
      apply ne
      have sp : SamePiece x y := fun i => absurd i.2 (by omega)
      exact (slope_eq_of_samePiece sp).symm
    · exact_mod_cast h
  have bdd : BddBelow {y : ℝ | p ≤ pidx y} := by
    by_contra nb
    -- then arbitrarily negative points have large index, contradicting monotonicity and periodicity
    rw [not_bddBelow_iff] at nb
    obtain ⟨z, hz, hz'⟩ := nb (-(|(p:ℝ)| + 2) - 2*PLProfile.N - 2)
    have k := pidx_add_int (z - ⌊z⌋) ⌊z⌋
    have fr := pidx_bounds (Int.fract_nonneg z) (by linarith [Int.fract_lt_one z])
    simp only [Int.fract, sub_add_cancel] at k fr
    have fl : (⌊z⌋:ℝ) < -(|(p:ℝ)| + 2) - 2*PLProfile.N - 1 := by linarith [Int.floor_le z]
    have fl' : ⌊z⌋ ≤ -1 := by
      have : (⌊z⌋:ℝ) < -1 := by linarith [abs_nonneg (p:ℝ), (Nat.cast_nonneg PLProfile.N : (0:ℝ) ≤ PLProfile.N)]
      exact_mod_cast this.le
    have hz2 : p ≤ pidx z := hz
    have : (p:ℝ) ≤ pidx z := by exact_mod_cast hz2
    rw [k] at this
    push_cast at this
    have N0 : (0:ℝ) ≤ PLProfile.N := Nat.cast_nonneg _
    have fr2 : ((pidx (z - ⌊z⌋)):ℝ) ≤ PLProfile.N := by exact_mod_cast fr.2
    have hp := neg_abs_le (p:ℝ)
    have fl'' : ((⌊z⌋:ℤ):ℝ) ≤ -1 := by exact_mod_cast fl'
    have prod : (PLProfile.N:ℝ) * ⌊z⌋ ≤ ⌊z⌋ := by nlinarith
    linarith
  constructor
  · intro h; exact csInf_le bdd h
  · intro h
    -- the infimum is attained by right continuity
    by_contra hlt; push_neg at hlt
    obtain ⟨ε, εp, hε⟩ := pidx_right (pieceStart p)
    have : pidx (pieceStart p) < p := lt_of_le_of_lt (pidx_mono h) hlt
    obtain ⟨w, hw, hw'⟩ := exists_lt_of_csInf_lt ne (show sInf {y : ℝ | p ≤ pidx y} < pieceStart p + ε by
      unfold pieceStart; linarith)
    have hw0 : pieceStart p ≤ w := csInf_le bdd hw
    have e := hε w hw0 hw'
    have hw2 : p ≤ pidx w := hw
    rw [e] at hw2
    exact absurd hw2 (not_le.2 this)

theorem pidx_eq_iff (p : ℤ) (y : ℝ) : pidx y = p ↔ y ∈ Ico (pieceStart p) (pieceStart (p+1)) := by
  constructor
  · intro h
    exact ⟨(le_pidx_iff p y).1 h.ge, lt_of_not_le fun h' => by have := (le_pidx_iff (p+1) y).2 h'; omega⟩
  · rintro ⟨h1, h2⟩
    have a := (le_pidx_iff p y).2 h1
    have b : ¬ p+1 ≤ pidx y := fun h => not_le.2 h2 ((le_pidx_iff _ _).1 h)
    omega

/-- The slope on the piece of a given index. -/
def slopeOfPiece (p : ℤ) : ℝ := slope (pieceStart p)

theorem slope_eq_slopeOfPiece (y : ℝ) : slope y = slopeOfPiece (pidx y) := by
  have h := (pidx_eq_iff (pidx y) y).1 rfl
  have a : pidx y ≤ pidx (pieceStart (pidx y)) := (le_pidx_iff _ _).2 le_rfl
  have b : pidx (pieceStart (pidx y)) ≤ pidx y := pidx_mono h.1
  exact slope_eq_of_pidx (le_antisymm a b).symm |>.symm

theorem pieceStart_mono : Monotone pieceStart := by
  intro p p' h
  exact (le_pidx_iff p (pieceStart p')).1 (le_trans h ((le_pidx_iff p' _).2 le_rfl))

/-- If two points of `[0,2)` lie on the same side of every knot cut, they are in one piece. -/
def cutPoint2 : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2 → ℝ
  | .inl i => PLProfile.knot i
  | .inr (.inl i) => PLProfile.knot i + 1
  | .inr (.inr j) => 2 * j.val

theorem pidx_eq_of_cuts2 {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 2)
    (cuts : ∀ c, y < cutPoint2 c ↔ x < cutPoint2 c) : pidx y = pidx x := by
  have y0 : 0 ≤ y := by
    have := cuts (.inr (.inr 0)); simp only [cutPoint2, Fin.val_zero, Nat.cast_zero, mul_zero] at this
    exact le_of_not_lt fun h => (not_lt.2 hx.1) (this.1 h)
  have y2 : y < 2 := by
    have := cuts (.inr (.inr 1)); simp only [cutPoint2, Fin.val_one, Nat.cast_one, mul_one] at this
    exact this.2 hx.2
  apply (samePiece_iff_pidx.1 _).symm
  intro i k hk
  have k0 := PLProfile.knot_mem i
  have lo : 0 < PLProfile.knot i + k := lt_of_le_of_lt (le_min hx.1 y0) hk.1
  have hi : PLProfile.knot i + k < 2 := lt_of_le_of_lt hk.2 (max_lt hx.2 y2)
  have kk : k = 0 ∨ k = 1 := by
    have a : (-1:ℝ) < k := by linarith [k0.2]
    have b' : (k:ℝ) < 2 := by linarith [k0.1]
    have a' : -1 < k := by exact_mod_cast a
    have b'' : k < 2 := by exact_mod_cast b'
    omega
  let c : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2 := if k = 0 then .inl i else .inr (.inl i)
  have ec : cutPoint2 c = PLProfile.knot i + k := by
    rcases kk with rfl | rfl <;> simp [c, cutPoint2]
  have iff := cuts c
  rw [ec] at iff
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy] at hk
    exact (not_lt.2 hk.2) (iff.2 hk.1)
  · rw [min_eq_right hxy, max_eq_left hxy] at hk
    exact (not_lt.2 hk.2) (iff.1 hk.1)

/-! ### Past slopes -/

/-- The slope of the negative-index part of the height. -/
def pastSlope (q : ℝ) (V : ℤ → ℝ) : ℝ := ∑' k : ℕ, q^(k+1) * slope (V (Int.negSucc k))

/-- The past slope at a circle-valued phase. -/
def pastSlopeAt (q : ℝ) (W : PhaseSpace) : ℝ := pastSlope q (fun j => phaseLift (W j))

theorem summable_pastSlope {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (V : ℤ → ℝ) :
    Summable (fun k : ℕ => q^(k+1) * slope (V (Int.negSucc k))) :=
  ((summable_geometric_of_lt_one q0 q1).mul_left q).of_norm_bounded _ fun k => by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg q0 _), pow_succ, Real.norm_eq_abs]
    calc q^k*q*|slope (V (Int.negSucc k))| ≤ q^k*q*1 :=
          mul_le_mul_of_nonneg_left (abs_slope_le _) (by positivity)
      _ = q * q^k := by ring

theorem abs_pastSlope_le {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (V : ℤ → ℝ) :
    |pastSlope q V| ≤ q / (1 - q) := by
  have S := summable_pastSlope q0 q1 V
  have G : Summable (fun k : ℕ => q^(k+1)) := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one q0 q1)
  rw [pastSlope, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm S.norm).trans ((S.norm.tsum_le_tsum (fun k => ?_) G).trans_eq ?_)
  · rw [norm_mul, Real.norm_of_nonneg (pow_nonneg q0 _)]
    exact mul_le_of_le_one_right (pow_nonneg q0 _) (abs_slope_le _)
  · rw [show (fun k : ℕ => q^(k+1)) = fun k => q * q^k by funext k; ring, tsum_mul_left,
      tsum_geometric_of_lt_one q0 q1, div_eq_mul_inv]

theorem measurable_pastSlope {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    Measurable (pastSlope q) := by
  let f (j : ℕ) (U : ℤ → ℝ) := q^(j+1) * slope (U (Int.negSucc j))
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ)) (f := fun J U => ∑ j ∈ J, f j U)
  · intro J; exact Finset.measurable_sum J (fun j _ => measurable_const.mul (measurable_slope.comp (measurable_pi_apply _)))
  · apply tendsto_pi_nhds.2; intro U
    exact (summable_pastSlope q0 q1 U).hasSum

theorem measurable_pastSlopeAt {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) : Measurable (pastSlopeAt q) :=
  (measurable_pastSlope q0 q1).comp
    (measurable_pi_lambda _ fun j => measurePreserving_phaseLift.measurable.comp (measurable_pi_apply j))


end Prof
end Takagi
