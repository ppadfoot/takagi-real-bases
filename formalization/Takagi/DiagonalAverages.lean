import Takagi.ErgodicAverages
import Mathlib.Analysis.SpecificLimits.Basic

/-! A triangular array of information observations samples progressively
coarser radii along the orbit. A fixed finite suffix is negligible in L¹
ergodic averages even when individual terms are unbounded. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

def diagonalMean (T : X → X) (F : ℕ → X → ℝ) (n : ℕ) (x : X) :=
  (∑ j ∈ Finset.range n, F (n-j) (T^[j] x)) / n

private theorem early_mass_limit {g : X → ℝ} {a : ℝ} {x : X}
    (h : Tendsto (fun n => timeMean T g n x) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n : ℕ => birkhoffSum T g n x / (n+k:ℕ)) atTop (𝓝 a) := by
  have H := h.mul (tendsto_natCast_div_add_atTop (k:ℝ))
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nz : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold timeMean
  push_cast; field_simp

/-- Maker's diagonal ergodic estimate in the zero-limit case. -/
theorem ergodic_diagonal_zero (erg : Ergodic T μ) (F : ℕ → X → ℝ) (D : X → ℝ)
    (mF : ∀ n, Measurable (F n)) (mD : Measurable D) (iD : Integrable D μ)
    (bounded : ∀ᵐ x ∂μ, ∀ n, 0≤F n x ∧ F n x≤D x)
    (decay : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => diagonalMean T F n x) atTop (𝓝 0) := by
  let G (k : ℕ) (x : X) := ⨆ j : ℕ, max 0 (min |D x| (F (k+j) x))
  have cap (k : ℕ) (x : X) : BddAbove (range (fun j : ℕ => max 0 (min |D x| (F (k+j) x)))) :=
    ⟨|D x|,by rintro _ ⟨j,rfl⟩; exact max_le (abs_nonneg _) (min_le_left _ _)⟩
  have g0 (k : ℕ) (x : X) : 0≤G k x := (le_max_left 0 _).trans (le_ciSup (cap k x) 0)
  have gD (k : ℕ) (x : X) : G k x ≤ |D x| := ciSup_le (fun _ => max_le (abs_nonneg _) (min_le_left _ _))
  have mg (k : ℕ) : Measurable (G k) := Measurable.iSup (fun j : ℕ => measurable_const.max ((continuous_abs.measurable.comp mD).min (mF (k+j))))
  have boundG (k : ℕ) (x : X) : ‖G k x‖≤‖D x‖ := by simpa [Real.norm_eq_abs,abs_of_nonneg (g0 k x)] using gD k x
  have intG (k : ℕ) : Integrable (G k) μ := iD.mono (mg k).aestronglyMeasurable (Eventually.of_forall (boundG k))
  have limG : ∀ᵐ x ∂μ, Tendsto (fun k => G k x) atTop (𝓝 0) := by
    filter_upwards [decay] with x lim
    apply tendsto_order.2
    constructor
    · exact fun a ha => Eventually.of_forall (fun k => ha.trans_le (g0 k x))
    · intro a ha
      obtain ⟨k,hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (half_pos ha)))
      refine eventually_atTop.2 ⟨k,fun n hn => ?_⟩
      exact lt_of_le_of_lt (ciSup_le fun j : ℕ => max_le (half_pos ha).le
        ((min_le_right _ _).trans ((hk (n+j) (by omega)).le))) (half_lt_self ha)
  have intlim : Tendsto (fun k => ∫ x, G k x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x => ‖D x‖)
      (fun k => (mg k).aestronglyMeasurable) iD.norm (fun k => Eventually.of_forall (boundG k)) limG
  have allorbit : ∀ᵐ x ∂μ, ∀ j n : ℕ, 0≤F n (T^[j] x) ∧ F n (T^[j] x)≤D (T^[j] x) :=
    ae_all_iff.2 (fun j => (erg.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae bounded)
  filter_upwards [allorbit,ae_all_iff.2 (fun k => ergodic_timeMean erg (mg k) (intG k)),ergodic_timeMean erg mD iD]
    with x xbound meanG meanD
  apply tendsto_order.2
  constructor
  · intro l hl
    exact Eventually.of_forall (fun n => hl.trans_le (div_nonneg (Finset.sum_nonneg (fun j _ => (xbound j _).1)) (Nat.cast_nonneg n)))
  · intro u hu
    obtain ⟨k,hk⟩ := (intlim.eventually (gt_mem_nhds hu)).exists
    let B (n : ℕ) := (birkhoffSum T (G k) n x + (birkhoffSum T D (n+k) x-birkhoffSum T D n x)) / (n+k:ℕ)
    have limB : Tendsto B atTop (𝓝 (∫ z, G k z ∂μ)) := by
      have l1 := early_mass_limit (meanG k) k
      have l2 := meanD.comp (tendsto_add_atTop_nat k)
      have l3 := early_mass_limit meanD k
      simpa only [B,add_div,sub_div,Function.comp_def,timeMean,sub_self,add_zero] using l1.add (l2.sub l3)
    have bound (n : ℕ) : diagonalMean T F (n+k) x ≤ B n := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [Finset.sum_range_add,birkhoffSum_add]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro j hj
        have i : j<n := Finset.mem_range.mp hj
        have inc := le_ciSup (cap k (T^[j] x)) (n-j)
        have eq : k+(n-j)=n+k-j := by omega
        have z := xbound j (n+k-j)
        simpa [eq,min_eq_right (z.2.trans (le_abs_self _)),max_eq_right z.1] using inc
      · rw [add_sub_cancel_left]
        apply Finset.sum_le_sum
        intro j _
        change F (n+k-(n+j)) (T^[n+j] x) ≤ D (T^[j] (T^[n] x))
        rw [←Function.iterate_add_apply, Nat.add_comm j n]
        exact (xbound (n+j) _).2
    obtain ⟨N,hN⟩ := eventually_atTop.1 (limB.eventually (gt_mem_nhds hk))
    refine eventually_atTop.2 ⟨N+k,fun n hn => ?_⟩
    simpa [Nat.sub_add_cancel (show k≤n by omega)] using (bound (n-k)).trans_lt (hN (n-k) (by omega))

/-- The diagonal average converges to the mean of the limiting observation.
The same integrable envelope works on a single full-measure set for all radii. -/
theorem ergodic_diagonal_mean (erg : Ergodic T μ) (F : ℕ → X → ℝ) (g D : X → ℝ)
    (mF : ∀ n, Measurable (F n)) (mg : Measurable g) (mD : Measurable D) (iD : Integrable D μ)
    (bounded : ∀ᵐ x ∂μ, ∀ n, |F n x|≤D x)
    (conv : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => diagonalMean T F n x) atTop (𝓝 (∫ x, g x ∂μ)) := by
  let e (n : ℕ) (x : X) := |F n x-g x|
  have gb : ∀ᵐ x ∂μ, |g x|≤D x := by
    filter_upwards [bounded,conv] with x H lim
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp lim) (Eventually.of_forall H)
  have ig := iD.mono mg.aestronglyMeasurable (gb.mono fun x h => h.trans (le_abs_self _))
  have eb : ∀ᵐ x ∂μ, ∀ n, 0≤e n x ∧ e n x≤D x+D x := by
    filter_upwards [bounded,gb] with x H HG
    exact fun n => ⟨abs_nonneg _,(abs_sub _ _).trans (add_le_add (H n) HG)⟩
  have ez := ergodic_diagonal_zero erg e (fun x => D x+D x)
    (fun n => continuous_abs.measurable.comp ((mF n).sub mg)) (mD.add mD) (iD.add iD) eb
    (conv.mono (fun x lim => by simpa [e] using (continuous_abs.continuousAt.tendsto.comp (lim.sub_const (g x)))))
  filter_upwards [ez,ergodic_timeMean erg mg ig] with x he hg
  have cmp (n : ℕ) : |diagonalMean T F n x-timeMean T g n x|≤diagonalMean T e n x := by
    unfold diagonalMean timeMean birkhoffSum
    rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),←Finset.sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.abs_sum_le_sum_abs _ _
  have z : Tendsto (fun n => diagonalMean T F n x-timeMean T g n x) atTop (𝓝 0) :=
    squeeze_zero_norm (by simpa only [Real.norm_eq_abs] using cmp) he
  simpa using z.add hg

end Takagi
