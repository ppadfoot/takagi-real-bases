import Takagi.PeriodicCritical
import Takagi.Cover

/-! # Polygonal profiles and the dimension bounds of Theorem B

A polygonal profile is a continuous `1`-periodic function with finitely many
affine pieces per period. It is Lipschitz. For every one-sided phase the
graph of `T_θ(x) = ∑ λⁿ ψ(θₙ + bⁿx)` has Hausdorff dimension between `1`
and `D = 2 + log λ / log b` on every interval with nonempty interior. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- Finitely many affine pieces on one period. -/
def AffineOnPeriod (ψ : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (p : Fin (n+1) → ℝ), StrictMono p ∧ p (Fin.last n) = p 0 + 1 ∧
    ∀ i : Fin n, ∃ s c : ℝ, ∀ z ∈ Icc (p i.castSucc) (p i.succ), ψ z = s*z + c

/-- A continuous `1`-periodic profile with finitely many affine pieces per period. -/
structure Polygonal (ψ : ℝ → ℝ) : Prop where
  periodic : Function.Periodic ψ 1
  cont : Continuous ψ
  pieces : AffineOnPeriod ψ

/-- The one-sided series with prescribed phases. -/
def polySeries (ψ : ℝ → ℝ) (b lam : ℝ) (θ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, lam^n * ψ (θ n + b^n * x)

/-- The graph over a set of inputs, in the complex plane. -/
def polyGraph (ψ : ℝ → ℝ) (b lam : ℝ) (θ : ℕ → ℝ) (J : Set ℝ) : Set ℂ :=
  (fun x : ℝ => (⟨x, polySeries ψ b lam θ x⟩ : ℂ)) '' J

/-- A two-sided phase is cancelling when its two-sided increment vanishes. -/
def Cancelling (ψ : ℝ → ℝ) (b lam : ℝ) (V : ℤ → ℝ) : Prop :=
  ∀ x : ℝ, height ψ b lam V x = 0

theorem polySeries_eq_profileSeries (ψ : ℝ → ℝ) (b lam : ℝ) (θ : ℕ → ℝ) :
    polySeries ψ b lam θ = profileSeries ψ b lam (fun j => θ j.toNat) := by
  funext x; unfold polySeries profileSeries; simp

theorem lipschitzOnWith_Icc_union {f : ℝ → ℝ} {K : ℝ≥0} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : LipschitzOnWith K f (Icc a b)) (h2 : LipschitzOnWith K f (Icc b c)) :
    LipschitzOnWith K f (Icc a c) := by
  have key : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≤ y → dist (f x) (f y) ≤ K * dist x y := by
    intro x hx y hy hxy
    rcases le_total y b with hyb | hyb
    · exact h1.dist_le_mul x ⟨hx.1, hxy.trans hyb⟩ y ⟨hx.1.trans hxy, hyb⟩
    rcases le_total x b with hxb | hxb
    · have e1 := h1.dist_le_mul x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩
      have e2 := h2.dist_le_mul b ⟨le_rfl, hbc⟩ y ⟨hyb, hy.2⟩
      calc dist (f x) (f y) ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
        _ ≤ K * dist x b + K * dist b y := add_le_add e1 e2
        _ = K * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · exact h2.dist_le_mul x ⟨hxb, hx.2⟩ y ⟨hxb.trans hxy, hy.2⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x y with h | h
  · exact key x hx y hy h
  · rw [dist_comm (f x), dist_comm x]; exact key y hy x hx h

/-- **A polygonal profile is Lipschitz.** -/
theorem Polygonal.lipschitz {ψ : ℝ → ℝ} (hψ : Polygonal ψ) : ∃ K : ℝ≥0, LipschitzWith K ψ := by
  obtain ⟨n, p, mono, top, aff⟩ := hψ.pieces
  choose s c hsc using aff
  let K : ℝ≥0 := Finset.univ.sup (fun i : Fin n => ‖s i‖₊)
  have piece (i : Fin n) : LipschitzOnWith K ψ (Icc (p i.castSucc) (p i.succ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [hsc i x hx, hsc i y hy, Real.dist_eq, Real.dist_eq, show s i * x + c i - (s i * y + c i) = s i * (x - y)
      by ring, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have : ‖s i‖₊ ≤ K := Finset.le_sup (f := fun i : Fin n => ‖s i‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  -- one period
  have upto (m : ℕ) (hm : m ≤ n) : LipschitzOnWith K ψ (Icc (p 0) (p ⟨m, by omega⟩)) := by
    induction m with
    | zero =>
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have e : (⟨0, by omega⟩ : Fin (n+1)) = 0 := rfl
      rw [e, Icc_self, mem_singleton_iff] at hx hy
      subst hx; subst hy; simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := piece ⟨m, by omega⟩
      have e1 : (⟨m, by omega⟩ : Fin n).castSucc = (⟨m, by omega⟩ : Fin (n+1)) := rfl
      have e2 : (⟨m, by omega⟩ : Fin n).succ = (⟨m+1, by omega⟩ : Fin (n+1)) := rfl
      rw [e1, e2] at h2
      exact lipschitzOnWith_Icc_union (mono.monotone (Fin.zero_le _))
        (mono.monotone (by simp [Fin.le_def])) h1 h2
  have period : LipschitzOnWith K ψ (Icc (p 0) (p 0 + 1)) := by
    have h := upto n le_rfl
    have e : (⟨n, by omega⟩ : Fin (n+1)) = Fin.last n := rfl
    rwa [e, top] at h
  have shifted (k : ℤ) : LipschitzOnWith K ψ (Icc (p 0 + k) (p 0 + k + 1)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hx' : x - k ∈ Icc (p 0) (p 0 + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y - k ∈ Icc (p 0) (p 0 + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h := period.dist_le_mul _ hx' _ hy'
    have pk (z : ℝ) : ψ (z - k) = ψ z := by simpa using hψ.periodic.sub_int_mul_eq (x := z) k
    rwa [pk, pk, Real.dist_eq (x - k), sub_sub_sub_cancel_right, ← Real.dist_eq] at h
  -- all periods from `p 0 - m` to `p 0 + m`
  have wide (m : ℕ) : LipschitzOnWith K ψ (Icc (p 0 - m) (p 0 + m)) := by
    induction m with
    | zero =>
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      simp only [CharP.cast_eq_zero, sub_zero, add_zero, Icc_self, mem_singleton_iff] at hx hy
      subst hx; subst hy; simp
    | succ m ih =>
      have left := shifted (-(m:ℤ) - 1)
      have right := shifted (m:ℤ)
      have e1 : p 0 + ((-(m:ℤ) - 1 : ℤ) : ℝ) = p 0 - ((m:ℝ)+1) := by push_cast; ring
      have e2 : p 0 - ((m:ℝ)+1) + 1 = p 0 - m := by ring
      rw [e1, e2] at left
      have e3 : p 0 + ((m:ℤ):ℝ) = p 0 + m := by push_cast; ring
      rw [e3] at right
      push_cast
      have A := lipschitzOnWith_Icc_union (by linarith) (by linarith) left ih
      rw [show p 0 + (m:ℝ) + 1 = p 0 + ((m:ℝ) + 1) by ring] at right
      exact lipschitzOnWith_Icc_union (by linarith) (by linarith) A right
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (|x - p 0| + |y - p 0|)
  have hx : x ∈ Icc (p 0 - m) (p 0 + m) := by
    constructor <;> linarith [abs_le.1 (show |x - p 0| ≤ m by linarith [abs_nonneg (y - p 0)])]
  have hy : y ∈ Icc (p 0 - m) (p 0 + m) := by
    constructor <;> linarith [abs_le.1 (show |y - p 0| ≤ m by linarith [abs_nonneg (x - p 0)])]
  exact (wide m).dist_le_mul x hx y hy

theorem Polygonal.bounded {ψ : ℝ → ℝ} (hψ : Polygonal ψ) : ∃ M, ∀ x, ‖ψ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hψ.periodic.isBounded_of_continuous one_ne_zero hψ.cont).exists_norm_le
  exact ⟨M, fun x => hM _ (mem_range_self x)⟩

theorem one_le_polyGraph_dim (ψ : ℝ → ℝ) (b lam : ℝ) (θ : ℕ → ℝ) {J : Set ℝ}
    (hi : (interior J).Nonempty) : 1 ≤ dimH (polyGraph ψ b lam θ J) := by
  have hp : Complex.reCLM '' polyGraph ψ b lam θ J = J := by
    rw [polyGraph, image_image]; exact image_id J
  have h := Complex.reCLM.lipschitz.dimH_image_le (polyGraph ψ b lam θ J)
  rwa [hp, Real.dimH_of_nonempty_interior hi, Module.finrank_self, Nat.cast_one] at h

/-- **Upper bound.** For every periodic Lipschitz profile and every phase the
graph has dimension at most `2 + log λ / log b`. -/
theorem polyGraph_dim_le {ψ : ℝ → ℝ} {K : ℝ≥0} (per : Function.Periodic ψ 1) (lip : LipschitzWith K ψ)
    {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ ≤ lam) (h1 : lam < 1) (θ : ℕ → ℝ) (J : Set ℝ) :
    dimH (polyGraph ψ b lam θ J) ≤ ENNReal.ofReal (2 + Real.log lam / Real.log b) := by
  have hl : 0 < lam := (inv_pos.2 (zero_lt_one.trans hb)).trans_le hs
  have b0 := zero_lt_one.trans hb
  have lb := Real.log_pos hb
  set α := -(Real.log lam / Real.log b)
  have αpos : 0 < α := by
    have : Real.log lam < 0 := Real.log_neg hl h1
    simp only [α]; rw [neg_pos]; exact div_neg_of_neg_of_pos this lb
  have key (a : ℝ) (ha0 : 0 < a) (haα : a < α) (ha1 : a ≤ 1) :
      dimH (polyGraph ψ b lam θ J) ≤ ENNReal.ofReal (2 - a) := by
    have ratio : lam * b^a < 1 := by
      have : Real.log (lam * b^a) < 0 := by
        rw [Real.log_mul hl.ne' (Real.rpow_pos_of_pos b0 a).ne', Real.log_rpow b0]
        have : a * Real.log b < α * Real.log b := mul_lt_mul_of_pos_right haα lb
        have e : α * Real.log b = -Real.log lam := by simp only [α]; field_simp
        linarith
      exact (Real.log_neg_iff (by positivity)).1 this
    obtain ⟨C, cpos, H⟩ := periodic_profile_series_holder per lip b0 hl.le h1 ha0.le ha1 ratio
    have := dimH_holder_graph_le (polySeries ψ b lam θ) cpos.le ha0.le ha1
      (fun x y _ => by rw [polySeries_eq_profileSeries]; exact H _ x y) J
    exact this
  have lim : Tendsto (fun a : ℝ => ENNReal.ofReal (2 - a)) (𝓝[<] (min α 1)) (𝓝 (ENNReal.ofReal (2 - min α 1))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  have bound := ge_of_tendsto lim (by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < min α 1 from lt_min αpos one_pos)] with a ha
    exact key a ha.1 (ha.2.trans_le (min_le_left _ _)) (ha.2.le.trans (min_le_right _ _)))
  refine bound.trans (ENNReal.ofReal_le_ofReal ?_)
  have : 2 + Real.log lam / Real.log b = 2 - α := by simp only [α]; ring
  have α1 : α ≤ 1 := by
    have h := Real.log_le_log (inv_pos.2 b0) hs
    rw [Real.log_inv] at h
    simp only [α]; rw [neg_le, le_div_iff₀ lb]; linarith
  rw [this, min_eq_left α1]

end Takagi
