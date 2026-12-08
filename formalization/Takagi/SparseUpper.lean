import Takagi.Cover

/-! # Sparse lacunary series: basic estimates and the upper bound

For a `1`-periodic Lipschitz profile `q`, a base `b > 1`, an amplitude
`b⁻¹ < λ < 1`, a strictly increasing sequence of exponents `n_k` and phases
`w_k`, consider `Q(x) = ∑ λ^{n_k} q(w_k + b^{n_k} x)`. With `α = -log λ / log b`
and `R_k = n_{k+1}/n_k`, the graph of `Q` has Hausdorff dimension at most
`liminf (1 + (1-α)/(1-α+α R_k))`: cover at mesh `δ_k = λ^{n_{k+1}} (bλ)^{-n_k}`,
splitting `Q` into a Lipschitz head and a small tail. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

/-- The sparse series `∑ λ^{n_k} q(w_k + b^{n_k} x)`. -/
def sparseSeries (q : ℝ → ℝ) (b lam : ℝ) (n : ℕ → ℕ) (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k, lam ^ n k * q (w k + b ^ n k * x)

/-- The first `K` terms. -/
noncomputable def sparseHead (q : ℝ → ℝ) (b lam : ℝ) (n : ℕ → ℕ) (w : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, lam ^ n k * q (w k + b ^ n k * x)

/-- The terms from `K` on. -/
def sparseTail (q : ℝ → ℝ) (b lam : ℝ) (n : ℕ → ℕ) (w : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑' k, lam ^ n (k + K) * q (w (k + K) + b ^ n (k + K) * x)

/-- The sparse dimension `1 + (1-α)/(1-α+αR)`. -/
def sparseDim (α R : ℝ) : ℝ := 1 + (1 - α) / (1 - α + α * R)

theorem strictMono_add_le {n : ℕ → ℕ} (hn : StrictMono n) (k j : ℕ) : n k + j ≤ n (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 : n (k + j) < n (k + j + 1) := hn (Nat.lt_succ_self (k + j))
    rw [show k + (j + 1) = (k + j) + 1 by omega]
    omega

theorem strictMono_le_self {n : ℕ → ℕ} (hn : StrictMono n) (k : ℕ) : k ≤ n k := by
  have := strictMono_add_le hn 0 k; simp at this; omega

section bounds
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {w : ℕ → ℝ}

theorem sparse_term_abs (hM : ∀ t, |q t| ≤ M) (hl : 0 ≤ lam) (k : ℕ) (x : ℝ) :
    |lam ^ n k * q (w k + b ^ n k * x)| ≤ M * lam ^ n k := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hl _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg hl _)

theorem summable_sparse (hM : ∀ t, |q t| ≤ M) (hl : 0 ≤ lam) (h1 : lam < 1) (hn : StrictMono n)
    (x : ℝ) : Summable (fun k => lam ^ n k * q (w k + b ^ n k * x)) := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ((summable_geometric_of_lt_one hl h1).mul_left M).of_norm_bounded _ (fun k => ?_)
  rw [Real.norm_eq_abs]
  refine (sparse_term_abs hM hl k x).trans (mul_le_mul_of_nonneg_left ?_ M0)
  exact pow_le_pow_of_le_one hl h1.le (strictMono_le_self hn k)

theorem sparse_split (hM : ∀ t, |q t| ≤ M) (hl : 0 ≤ lam) (h1 : lam < 1) (hn : StrictMono n)
    (L : ℕ) (x : ℝ) :
    sparseSeries q b lam n w x = sparseHead q b lam n w L x + sparseTail q b lam n w L x :=
  ((summable_sparse hM hl h1 hn x).sum_add_tsum_nat_add L).symm

theorem sparse_tail_abs (hM : ∀ t, |q t| ≤ M) (hl : 0 ≤ lam) (h1 : lam < 1) (hn : StrictMono n)
    (L : ℕ) (x : ℝ) : |sparseTail q b lam n w L x| ≤ M * lam ^ n L / (1 - lam) := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have g : Summable (fun k : ℕ => M * lam ^ n L * lam ^ k) :=
    (summable_geometric_of_lt_one hl h1).mul_left _
  have bd : ∀ k : ℕ, ‖lam ^ n (k + L) * q (w (k + L) + b ^ n (k + L) * x)‖ ≤ M * lam ^ n L * lam ^ k := by
    intro k
    rw [Real.norm_eq_abs]
    refine (sparse_term_abs hM hl _ x).trans ?_
    rw [mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl h1.le ?_) M0
    have := strictMono_add_le hn L k; rw [add_comm L k] at this; omega
  unfold sparseTail
  refine (norm_tsum_le_tsum_norm (g.of_nonneg_of_le (fun _ => norm_nonneg _) bd)).trans ?_
  refine (Summable.tsum_le_tsum bd (g.of_nonneg_of_le (fun _ => norm_nonneg _) bd) g).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hl h1, div_eq_mul_inv]

theorem geom_sum_strictMono_le {ρ : ℝ} (hρ : 1 < ρ) (hn : StrictMono n) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ρ ^ n i ≤ ρ ^ (n k + 1) / (ρ - 1) := by
  have sub : (Finset.range (k + 1)).image n ⊆ Finset.range (n k + 1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (hn.monotone (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
  calc ∑ i ∈ Finset.range (k + 1), ρ ^ n i = ∑ j ∈ (Finset.range (k + 1)).image n, ρ ^ j :=
        (Finset.sum_image (fun i _ j _ h => hn.injective h)).symm
    _ ≤ ∑ j ∈ Finset.range (n k + 1), ρ ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pow_nonneg (by linarith) _)
    _ = (ρ ^ (n k + 1) - 1) / (ρ - 1) := geom_sum_eq hρ.ne' _
    _ ≤ ρ ^ (n k + 1) / (ρ - 1) := by
        apply div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem sparse_head_lip (lip : LipschitzWith K q) (hb : 0 < b) (hl : 0 < lam) (hρ : 1 < b * lam)
    (hn : StrictMono n) (k : ℕ) (x y : ℝ) :
    |sparseHead q b lam n w (k + 1) x - sparseHead q b lam n w (k + 1) y| ≤
      K * (b * lam) ^ (n k + 1) / (b * lam - 1) * |x - y| := by
  unfold sparseHead
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ i, |lam ^ n i * q (w i + b ^ n i * x) - lam ^ n i * q (w i + b ^ n i * y)| ≤
      K * |x - y| * (b * lam) ^ n i := by
    intro i
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hl _)]
    have := lip.dist_le_mul (w i + b ^ n i * x) (w i + b ^ n i * y)
    rw [Real.dist_eq, Real.dist_eq, show w i + b ^ n i * x - (w i + b ^ n i * y) = b ^ n i * (x - y) by ring,
      abs_mul, abs_of_pos (pow_pos hb _)] at this
    calc lam ^ n i * |q (w i + b ^ n i * x) - q (w i + b ^ n i * y)| ≤ lam ^ n i * (K * (b ^ n i * |x - y|)) :=
          mul_le_mul_of_nonneg_left this (pow_pos hl _).le
      _ = K * |x - y| * (b * lam) ^ n i := by rw [mul_pow]; ring
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  rw [← Finset.mul_sum]
  calc K * |x - y| * ∑ i ∈ Finset.range (k + 1), (b * lam) ^ n i ≤ K * |x - y| * ((b * lam) ^ (n k + 1) / (b * lam - 1)) :=
        mul_le_mul_of_nonneg_left (geom_sum_strictMono_le hρ hn k) (by positivity)
    _ = _ := by ring

end bounds

/-! ### Covering a split graph -/

private def sq (u v r : ℝ) : Set ℂ := {z | z.re ∈ Icc u (u+r) ∧ z.im ∈ Icc v (v+r)}

private theorem sq_ediam (u v r : ℝ) : EMetric.diam (sq u v r) ≤ ENNReal.ofReal (2*r) := by
  apply EMetric.diam_le
  intro x hx y hy
  rcases hx with ⟨⟨h₁,h₂⟩, ⟨h₃,h₄⟩⟩
  rcases hy with ⟨⟨h₅,h₆⟩, ⟨h₇,h₈⟩⟩
  rw [edist_dist, dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.sub_im]
  have H : |x.re-y.re| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
  have V : |x.im-y.im| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem gridCell' {x a w r : ℝ} (hr : 0 < r) (hx : x ∈ Icc a (a+w)) :
    ∃ i : Fin (⌊w/r⌋₊ + 1), x ∈ Icc (a + (i:ℕ)*r) (a + (i:ℕ)*r + r) := by
  have hdiff : 0 ≤ (x-a)/r := div_nonneg (sub_nonneg.mpr hx.1) hr.le
  have hle : (x-a)/r ≤ w/r := by gcongr; linarith [hx.2]
  let i : Fin (⌊w/r⌋₊ + 1) := ⟨⌊(x-a)/r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hle)⟩
  have hbot := (le_div_iff₀ hr).mp (Nat.floor_le hdiff)
  have htop := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((x-a)/r))
  refine ⟨i, ?_, ?_⟩ <;> dsimp [i] <;> linarith

/-- A graph which is Lipschitz up to a bounded error is covered by few squares. -/
theorem split_square_cover (f g h : ℝ → ℝ) (hfgh : ∀ x, f x = g x + h x) {G E r : ℝ} (hG : 0 ≤ G)
    (hE : 0 ≤ E) (hr : 0 < r) (hr1 : r ≤ 1) (u : ℝ) (lipg : ∀ x y, |g x - g y| ≤ G * |x - y|)
    (bdh : ∀ x, |h x| ≤ E) :
    ∃ P Q : ℕ, ∃ cover : Fin P × Fin Q → Set ℂ,
      (∀ i, EMetric.diam (cover i) ≤ ENNReal.ofReal (2*r)) ∧
      ((fun x : ℝ => (⟨x,f x⟩ : ℂ)) '' Icc u (u+1) ⊆ ⋃ i, cover i) ∧
      (P:ℝ)*Q ≤ (2/r) * (2*G + 4*E/r + 1) := by
  let H := G*r + 2*E
  have hH : 0 ≤ H := by positivity
  let P := ⌊1/r⌋₊+1
  let Q := ⌊(2*H)/r⌋₊+1
  let left (i : Fin P) : ℝ := u + (i:ℕ)*r
  let bottom (i : Fin P) (j : Fin Q) : ℝ := f (left i) - H + (j:ℕ)*r
  let cover (ij : Fin P × Fin Q) := sq (left ij.1) (bottom ij.1 ij.2) r
  refine ⟨P, Q, cover, fun ij => sq_ediam _ _ _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hix⟩ := gridCell' hr hx
    change x ∈ Icc (left i) (left i+r) at hix
    have habs : |x-left i| ≤ r := abs_le.mpr ⟨by linarith [hix.1], by linarith [hix.2]⟩
    have height : |f x-f (left i)| ≤ H := by
      rw [hfgh, hfgh]
      have h1 := lipg x (left i)
      have h2 := bdh x
      have h3 := bdh (left i)
      have : |g x + h x - (g (left i) + h (left i))| ≤ |g x - g (left i)| + |h x| + |h (left i)| := by
        calc _ = |(g x - g (left i)) + h x - h (left i)| := by ring_nf
          _ ≤ |(g x - g (left i)) + h x| + |h (left i)| := abs_sub _ _
          _ ≤ _ := by linarith [abs_add (g x - g (left i)) (h x)]
      have : G * |x - left i| ≤ G * r := mul_le_mul_of_nonneg_left habs hG
      dsimp [H]; linarith
    obtain ⟨hlo,hhi⟩ := abs_le.mp height
    have hy : f x ∈ Icc (f (left i)-H) ((f (left i)-H)+2*H) := ⟨by linarith, by linarith⟩
    obtain ⟨j, hj⟩ := gridCell' hr hy
    exact mem_iUnion.mpr ⟨(i,j), hix, hj⟩
  · have horizontal : (P:ℝ) ≤ 2/r := by
      dsimp [P]; push_cast
      have floorle := Nat.floor_le (by positivity : 0 ≤ 1/r)
      have h : 1 ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith)
      calc
        _ ≤ 1/r + 1/r := add_le_add floorle h
        _ = 2/r := by ring
    have vertical : (Q:ℝ) ≤ 2*G + 4*E/r + 1 := by
      dsimp [Q]; push_cast
      have floorle := Nat.floor_le (by positivity : 0 ≤ 2*H/r)
      have : 2*H/r = 2*G + 4*E/r := by dsimp [H]; field_simp; ring
      linarith
    exact mul_le_mul horizontal vertical (Nat.cast_nonneg _) (by positivity)

/-! ### The upper bound -/

section upper
variable {q : ℝ → ℝ} {K : ℝ≥0} {M b lam : ℝ} {n : ℕ → ℕ} {w : ℕ → ℝ}

theorem lam_eq_rpow (hb : 1 < b) (hl : 0 < lam) :
    lam = b ^ (-(-(Real.log lam / Real.log b))) := by
  have lb : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [neg_neg, Real.rpow_def_of_pos (zero_lt_one.trans hb),
    show Real.log b * (Real.log lam / Real.log b) = Real.log lam by field_simp, Real.exp_log hl]

theorem sparseDim_ge_one {α R : ℝ} (hα : α < 1) (hα0 : 0 ≤ α) (hR : 0 ≤ R) : 1 ≤ sparseDim α R := by
  unfold sparseDim
  have : 0 ≤ (1 - α) / (1 - α + α * R) := div_nonneg (by linarith) (by nlinarith)
  linarith

theorem alpha_mem (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    0 < -(Real.log lam / Real.log b) ∧ -(Real.log lam / Real.log b) < 1 := by
  have b0 : 0 < b := zero_lt_one.trans hb
  have hl : 0 < lam := (inv_pos.2 b0).trans hs
  have lb : 0 < Real.log b := Real.log_pos hb
  have llam : Real.log lam < 0 := Real.log_neg hl h1
  constructor
  · rw [neg_pos]; exact div_neg_of_neg_of_pos llam lb
  · have : -Real.log lam < Real.log b := by
      have := Real.log_lt_log (inv_pos.2 b0) hs; rw [Real.log_inv] at this; linarith
    rw [← neg_div, div_lt_one lb]; exact this

/-- The exponent comparison behind the upper bound. -/
theorem sparse_exponent {α s η : ℝ} (α0 : 0 < α) (α1 : α < 1) (hη : 0 ≤ η) {m m' : ℝ} (hm : 0 < m) (hmm : m < m')
    (gap : sparseDim α (m' / m) + η ≤ s) :
    (1 - α) * m + (s - 1) * (-α * m' - (1 - α) * m) ≤ -(η * m) := by
  set R := m' / m
  have hR : m' = R * m := by simp only [R]; field_simp
  have R1 : 1 ≤ R := by rw [le_div_iff₀ hm]; linarith
  have D0 : 1 ≤ 1 - α + α * R := by nlinarith
  have key : (1 - α + α * R) + (1 - α) + η * (1 - α + α * R) ≤ s * (1 - α + α * R) := by
    have := mul_le_mul_of_nonneg_right gap (by linarith : (0:ℝ) ≤ 1 - α + α * R)
    unfold sparseDim at this
    rw [add_mul, add_mul, div_mul_cancel₀ _ (by linarith : (0:ℝ) < 1 - α + α * R).ne'] at this
    linarith
  have hk' : (1 - α) * (2 - s) - α * (s - 1) * R ≤ -η := by
    have e : (1 - α) * (2 - s) - α * (s - 1) * R = (1 - α) + (1 - α + α*R) - s * (1 - α + α*R) := by ring
    rw [e]; nlinarith [mul_nonneg hη (sub_nonneg.2 D0)]
  rw [hR]
  nlinarith [mul_le_mul_of_nonneg_right hk' hm.le]

theorem tendsto_rpow_neg_nat {b η : ℝ} (hb : 1 < b) (hη : 0 < η) {n : ℕ → ℕ} (hn : StrictMono n) :
    Tendsto (fun k => b ^ (-(η * n k))) atTop (𝓝 0) := by
  have tn : Tendsto (fun k => η * (n k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop).const_mul_atTop hη
  have e : (fun k => b ^ (-(η * n k))) = (fun t => b ^ (-t)) ∘ (fun k => η * (n k : ℝ)) := rfl
  rw [e]
  refine Tendsto.comp ?_ tn
  have : (fun t : ℝ => b ^ (-t)) = fun t => (b⁻¹) ^ t := by
    funext t; rw [Real.rpow_neg (zero_lt_one.trans hb).le, Real.inv_rpow (zero_lt_one.trans hb).le]
  rw [this]
  exact tendsto_rpow_atTop_of_base_lt_one _ (by have := inv_pos.2 (zero_lt_one.trans hb); linarith)
    (inv_lt_one_of_one_lt₀ hb)

/-- **Vanishing Hausdorff measure above the sparse dimension.** -/
theorem sparse_unit_null (lip : LipschitzWith K q) (hM : ∀ t, |q t| ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (hn : StrictMono n) (w : ℕ → ℝ)
    {s η : ℝ} (hη : 0 < η)
    (gap : ∀ᶠ k in atTop, sparseDim (-(Real.log lam / Real.log b)) ((n (k+1) : ℝ) / n k) + η ≤ s)
    (u : ℝ) :
    μH[s] ((fun x : ℝ => (⟨x, sparseSeries q b lam n w x⟩ : ℂ)) '' Icc u (u+1)) = 0 := by
  have b0 : 0 < b := zero_lt_one.trans hb
  have hl : 0 < lam := (inv_pos.2 b0).trans hs
  have hρ : 1 < b * lam := by
    have := mul_lt_mul_of_pos_left hs b0; rwa [mul_inv_cancel₀ b0.ne'] at this
  set ρ := b * lam with hρdef
  have ρ0 : 0 < ρ := by linarith
  obtain ⟨α0, α1⟩ := alpha_mem hb hs h1
  set α := -(Real.log lam / Real.log b) with hαdef
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hlam : ∀ m : ℕ, lam ^ m = b ^ (-α * m) := by
    intro m
    rw [Real.rpow_mul b0.le, ← lam_eq_rpow hb hl, Real.rpow_natCast]
  have hρpow : ∀ m : ℕ, ρ ^ m = b ^ ((1 - α) * m) := by
    intro m
    rw [hρdef, mul_pow, hlam, ← Real.rpow_natCast b m, ← Real.rpow_add b0]; ring_nf
  have s1 : ∀ᶠ k in atTop, 1 < s := gap.mono fun k hk => by
    have := sparseDim_ge_one α1 α0.le (div_nonneg (Nat.cast_nonneg (n (k+1))) (Nat.cast_nonneg (n k)))
    linarith
  obtain ⟨k1, hk1⟩ := s1.exists
  have spos : 0 ≤ s := by linarith
  let δ : ℕ → ℝ := fun k => lam ^ n (k+1) / ρ ^ n k
  have δpos : ∀ k, 0 < δ k := fun k => div_pos (pow_pos hl _) (pow_pos ρ0 _)
  have δle : ∀ k, δ k ≤ 1 := fun k => by
    rw [div_le_one (pow_pos ρ0 _)]
    exact (pow_le_one₀ hl.le h1.le).trans (one_le_pow₀ hρ.le)
  let G : ℕ → ℝ := fun k => K * ρ ^ (n k + 1) / (ρ - 1)
  let E : ℕ → ℝ := fun k => M * lam ^ n (k+1) / (1 - lam)
  have G0 : ∀ k, 0 ≤ G k := fun k => div_nonneg (mul_nonneg K.2 (pow_pos ρ0 _).le) (by linarith)
  have E0 : ∀ k, 0 ≤ E k := fun k => div_nonneg (mul_nonneg M0 (pow_pos hl _).le) (by linarith)
  have cov := fun k => split_square_cover (sparseSeries q b lam n w) (sparseHead q b lam n w (k+1))
    (sparseTail q b lam n w (k+1)) (sparse_split hM hl.le h1 hn (k+1)) (G0 k) (E0 k) (δpos k) (δle k) u
    (fun x y => sparse_head_lip lip b0 hl hρ hn k x y) (fun x => sparse_tail_abs hM hl.le h1 hn (k+1) x)
  choose P Q cover hdiam hcov hcard using cov
  have zero : Tendsto (fun k => ENNReal.ofReal (2 * δ k)) atTop (𝓝 0) := by
    have T : Tendsto δ atTop (𝓝 0) := by
      have : ∀ k, δ k ≤ lam ^ k := fun k => by
        refine (div_le_self (pow_pos hl _).le (one_le_pow₀ hρ.le)).trans ?_
        exact pow_le_pow_of_le_one hl.le h1.le ((strictMono_le_self hn (k+1)).trans' (Nat.le_succ k))
      exact squeeze_zero (fun k => (δpos k).le) this (tendsto_pow_atTop_nhds_zero_of_lt_one hl.le h1)
    simpa using ENNReal.tendsto_ofReal (T.const_mul 2)
  apply le_antisymm _ (zero_le _)
  refine (Measure.hausdorffMeasure_le_liminf_sum _ _ _ zero cover (.of_forall hdiam) (.of_forall hcov)).trans ?_
  set C := 2 * K * ρ / (ρ - 1) + 4 * M / (1 - lam) + 1 with hC
  have Ca : 0 ≤ 2 * K * ρ / (ρ - 1) := div_nonneg (by positivity) (by linarith)
  have Cb : 0 ≤ 4 * M / (1 - lam) := div_nonneg (mul_nonneg (by norm_num) M0) (by linarith)
  have C0 : 0 ≤ C := by rw [hC]; linarith
  have sumle : ∀ k, ∑ i, EMetric.diam (cover k i) ^ s ≤
      ENNReal.ofReal (2 * C * 2 ^ s * (ρ ^ n k * δ k ^ (s - 1))) := by
    intro k
    have dp := δpos k
    have step1 : ∑ i, EMetric.diam (cover k i) ^ s ≤
        ∑ _i : Fin (P k) × Fin (Q k), (ENNReal.ofReal (2 * δ k)) ^ s :=
      Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hdiam k i) spos
    have step2 : ∑ _i : Fin (P k) × Fin (Q k), (ENNReal.ofReal (2 * δ k)) ^ s =
        ENNReal.ofReal (((P k : ℝ) * Q k) * (2 * δ k) ^ s) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (by linarith) spos,
        ENNReal.ofReal_mul (by positivity)]
      push_cast
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    refine step1.trans (step2.le.trans (ENNReal.ofReal_le_ofReal ?_))
    have key : 2 * G k + 4 * E k / δ k + 1 ≤ C * ρ ^ n k := by
      have e1 : 4 * E k / δ k = 4 * (M / (1 - lam) * ρ ^ n k) := by
        simp only [E, δ]
        have : lam ^ n (k+1) ≠ 0 := (pow_pos hl _).ne'
        have : 1 - lam ≠ 0 := by linarith
        field_simp
        ring
      have e2 : G k = K * ρ / (ρ - 1) * ρ ^ n k := by
        simp only [G]; rw [pow_succ]; ring
      have one : (1:ℝ) ≤ ρ ^ n k := one_le_pow₀ hρ.le
      rw [e1, e2, hC]
      have : 2 * (K * ρ / (ρ - 1) * ρ ^ n k) + 4 * (M / (1 - lam) * ρ ^ n k) =
          (2 * K * ρ / (ρ - 1) + 4 * M / (1 - lam)) * ρ ^ n k := by ring
      nlinarith
    calc (P k : ℝ) * Q k * (2 * δ k) ^ s ≤ (2 / δ k) * (2 * G k + 4 * E k / δ k + 1) * (2 * δ k) ^ s :=
          mul_le_mul_of_nonneg_right (hcard k) (by positivity)
      _ ≤ (2 / δ k) * (C * ρ ^ n k) * (2 * δ k) ^ s := by gcongr
      _ = 2 * C * 2 ^ s * (ρ ^ n k * δ k ^ (s - 1)) := by
          rw [Real.mul_rpow (by norm_num) dp.le, Real.rpow_sub dp, Real.rpow_one]
          field_simp
          ring
  have T : Tendsto (fun k => ρ ^ n k * δ k ^ (s - 1)) atTop (𝓝 0) := by
    have bnd : ∀ᶠ k in atTop, ρ ^ n k * δ k ^ (s - 1) ≤ b ^ (-(η * n k)) := by
      filter_upwards [gap, eventually_gt_atTop 0] with k hk kpos
      have nk : 0 < n k := lt_of_le_of_lt (Nat.zero_le _) (hn kpos)
      have nk' : (0:ℝ) < n k := by exact_mod_cast nk
      have nkk : (n k : ℝ) < n (k+1) := by exact_mod_cast hn (Nat.lt_succ_self k)
      have hδ : δ k = b ^ (-α * n (k+1) - (1 - α) * n k) := by
        simp only [δ]; rw [hlam, hρpow, ← Real.rpow_sub b0]
      rw [hρpow, hδ, ← Real.rpow_mul b0.le, ← Real.rpow_add b0]
      exact Real.rpow_le_rpow_of_exponent_le hb.le (by have h := sparse_exponent α0 α1 hη.le nk' nkk hk; linarith)
    exact squeeze_zero' (.of_forall fun k => by positivity) bnd (tendsto_rpow_neg_nat hb hη hn)
  have lim0 : Tendsto (fun k => ENNReal.ofReal (2 * C * 2 ^ s * (ρ ^ n k * δ k ^ (s - 1)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (T.const_mul (2 * C * 2 ^ s))
  calc liminf (fun k => ∑ i, EMetric.diam (cover k i) ^ s) atTop
      ≤ liminf (fun k => ENNReal.ofReal (2 * C * 2 ^ s * (ρ ^ n k * δ k ^ (s - 1)))) atTop :=
        liminf_le_liminf (.of_forall sumle)
    _ = 0 := lim0.liminf_eq

/-- **Upper bound for the sparse graph.** -/
theorem sparse_dimH_le (lip : LipschitzWith K q) (hM : ∀ t, |q t| ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (hn : StrictMono n) (w : ℕ → ℝ) {d : ℝ} (hd1 : 0 ≤ d)
    (hd : ∀ s, d < s → ∃ η > 0,
      ∀ᶠ k in atTop, sparseDim (-(Real.log lam / Real.log b)) ((n (k+1) : ℝ) / n k) + η ≤ s)
    (I : Set ℝ) :
    dimH ((fun x : ℝ => (⟨x, sparseSeries q b lam n w x⟩ : ℂ)) '' I) ≤ ENNReal.ofReal d := by
  let f := fun x : ℝ => (⟨x, sparseSeries q b lam n w x⟩ : ℂ)
  have cover : f '' I ⊆ ⋃ k : ℤ, f '' Icc (k:ℝ) (k+1) := by
    rintro _ ⟨x, _, rfl⟩
    exact mem_iUnion.mpr ⟨⌊x⌋, x, ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩, rfl⟩
  apply (dimH_mono cover).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro k
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hs' : d < d + ε := by have : (0:ℝ) < ε := hε; linarith
  obtain ⟨η, hη, gap⟩ := hd (d + ε) hs'
  have null := sparse_unit_null lip hM hb hs h1 hn w hη gap k
  have nn : 0 ≤ d + ε := by positivity
  have ne : μH[((⟨d + ε, nn⟩ : ℝ≥0) : ℝ)] (f '' Icc (k:ℝ) (k+1)) ≠ ⊤ := by
    have e : ((⟨d + ε, nn⟩ : ℝ≥0) : ℝ) = d + ε := rfl
    rw [e]; exact null ▸ ENNReal.zero_ne_top
  have := dimH_le_of_hausdorffMeasure_ne_top ne
  refine this.trans_eq ?_
  rw [← ENNReal.ofReal_eq_coe_nnreal nn, ENNReal.ofReal_add hd1 (NNReal.coe_nonneg ε),
    ENNReal.ofReal_coe_nnreal]

theorem sparseDim_continuous {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousAt (sparseDim α) R := by
  unfold sparseDim
  apply ContinuousAt.add continuousAt_const
  apply ContinuousAt.div continuousAt_const (by fun_prop)
  nlinarith

/-- Upper bound when `n_{k+1}/n_k → R`. -/
theorem sparse_dimH_le_of_ratio (lip : LipschitzWith K q) (hM : ∀ t, |q t| ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (hn : StrictMono n) (w : ℕ → ℝ) {R : ℝ} (hR : 1 ≤ R)
    (ratio : Tendsto (fun k => (n (k+1) : ℝ) / n k) atTop (𝓝 R)) (I : Set ℝ) :
    dimH ((fun x : ℝ => (⟨x, sparseSeries q b lam n w x⟩ : ℂ)) '' I) ≤
      ENNReal.ofReal (sparseDim (-(Real.log lam / Real.log b)) R) := by
  obtain ⟨α0, α1⟩ := alpha_mem hb hs h1
  have d1 := sparseDim_ge_one α1 α0.le (by linarith : (0:ℝ) ≤ R)
  apply sparse_dimH_le lip hM hb hs h1 hn w (by linarith)
  intro s hsd
  set D := sparseDim (-(Real.log lam / Real.log b)) R
  refine ⟨(s - D) / 2, div_pos (by linarith) two_pos, ?_⟩
  have T := (sparseDim_continuous α0.le α1 (by linarith : (0:ℝ) ≤ R)).tendsto.comp ratio
  have ev := T.eventually (gt_mem_nhds (show D < D + (s - D) / 2 by linarith))
  filter_upwards [ev] with k hk
  simp only [Function.comp] at hk
  linarith

/-- Upper bound `1` when `n_{k+1}/n_k → ∞`. -/
theorem sparse_dimH_le_one (lip : LipschitzWith K q) (hM : ∀ t, |q t| ≤ M)
    (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) (hn : StrictMono n) (w : ℕ → ℝ)
    (ratio : Tendsto (fun k => (n (k+1) : ℝ) / n k) atTop atTop) (I : Set ℝ) :
    dimH ((fun x : ℝ => (⟨x, sparseSeries q b lam n w x⟩ : ℂ)) '' I) ≤ 1 := by
  obtain ⟨α0, α1⟩ := alpha_mem hb hs h1
  have := sparse_dimH_le lip hM hb hs h1 hn w (d := 1) zero_le_one ?_ I
  · simpa using this
  intro s hsd
  refine ⟨(s - 1) / 2, div_pos (by linarith) two_pos, ?_⟩
  set α := -(Real.log lam / Real.log b)
  have den : Tendsto (fun k => 1 - α + α * ((n (k+1) : ℝ) / n k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (ratio.const_mul_atTop α0)
  have T : Tendsto (fun k => (1 - α) / (1 - α + α * ((n (k+1) : ℝ) / n k))) atTop (𝓝 0) :=
    den.const_div_atTop _
  have ev := T.eventually (gt_mem_nhds (show (0:ℝ) < (s - 1) / 2 by linarith))
  filter_upwards [ev] with k hk
  unfold sparseDim
  linarith

end upper

end Takagi
