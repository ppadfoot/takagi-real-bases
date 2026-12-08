import Takagi.Prof.PLBasic
import Takagi.Oscillation
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Cancellation

/-! Local oscillation of the original one-sided tent series. Compactness makes
the choice of an observing window uniform over the entire phase space. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter Metric
open scoped Topology

private abbrev PhaseCube := ℤ → Icc (0:ℝ) 1

private theorem frac_height (b lam : ℝ) (V : ℤ → ℝ) (t : ℝ) :
    height tent b lam (fun j => Int.fract (V j)) t = height tent b lam V t := by
  apply tsum_congr; intro j
  have h (x z : ℝ) : tent (Int.fract x + z) = tent (x+z) := by
    conv_rhs => rw [← Int.fract_add_floor x,add_right_comm,tent_add_int]
  simp only [incrementTerm,h,show ∀ x : ℝ, tent (Int.fract x) = tent x from
    fun x => by simpa only [add_zero] using h x 0]

/-- Every phase has a detectable height within the same bounded real window,
when no phase cancels. -/
theorem tent_uniform_height_witness {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    [NoCancel b lam] :
    ∃ d R : ℝ, 0 < d ∧ 1 ≤ R ∧ ∀ V : ℤ → ℝ, ∃ t : ℝ, |t| ≤ R ∧
      d < |height tent b lam V t| := by
  classical
  let U (p : ℝ × ℕ) := {w : PhaseCube | ((p.2:ℝ)+1)⁻¹ < |height tent b lam (fun j => (w j:ℝ)) p.1|}
  have hU (p : ℝ × ℕ) : IsOpen (U p) :=
    isOpen_lt continuous_const (((continuous_tent_height_phase hb hs h1 p.1).comp
      (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))).abs)
  have covers : (univ : Set PhaseCube) ⊆ ⋃ p, U p := by
    intro w _
    obtain ⟨t,ht⟩ := NoCancel.out (b := b) (lam := lam) (fun j => (w j:ℝ))
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr ht)
    exact mem_iUnion.mpr ⟨(t,n),by simpa [U,one_div] using hn⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U hU covers
  let N := ∑ p ∈ T, p.2
  refine ⟨((N:ℝ)+1)⁻¹, 1 + ∑ p ∈ T, |p.1|, by positivity,
    by linarith [Finset.sum_nonneg (s:=T) (fun p _ => abs_nonneg p.1)], ?_⟩
  intro V
  let w : PhaseCube := fun j => ⟨Int.fract (V j),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hT (mem_univ w))
  obtain ⟨hm,hgt⟩ := mem_iUnion.mp hp
  have hle := Finset.single_le_sum (f:=fun p : ℝ × ℕ => |p.1|) (fun p _ => abs_nonneg p.1) hm
  have hN : (p.2:ℝ) ≤ N := by exact_mod_cast Finset.single_le_sum (f:=fun p : ℝ × ℕ => p.2) (fun p _ => Nat.zero_le _) hm
  refine ⟨p.1,by linarith,?_⟩
  change ((p.2:ℝ)+1)⁻¹ < |height tent b lam (fun j => Int.fract (V j)) p.1| at hgt
  rw [frac_height] at hgt
  exact lt_of_le_of_lt (inv_anti₀ (by positivity) (by linarith)) hgt

private theorem scaled_increment {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (V : ℤ → ℝ) (x u : ℝ) (n : ℕ) :
    height tent b lam V (x+u) - height tent b lam V x =
      lam^n * height tent b lam (shift (physical V b x) n) (b^n*u) := by
  rw [← height_translate tent_lipschitz tent_norm_le hb hs h1]
  exact height_scale (zero_lt_one.trans hb).ne' ((inv_pos.mpr (zero_lt_one.trans hb)).trans hs).ne' _ _ _

private theorem phase_height_lower {b lam a : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) [NoCancel b lam]
    (ha : 0 < a) (hla : (b⁻¹)^a = lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : ℤ → ℝ) (x r : ℝ), 0 < r → r ≤ 1 →
      ∃ u : ℝ, |u| ≤ r ∧ c*r^a < |height tent b lam V (x+u) - height tent b lam V x| := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  obtain ⟨d,R,hd,hR,hw⟩ := tent_uniform_height_witness hb hs h1
  have hR0 := zero_lt_one.trans_le hR
  have hRa := Real.rpow_pos_of_pos hR0 a
  refine ⟨d*lam/R^a,div_pos (mul_pos hd hl) hRa,?_⟩
  intro V x r hr hr1
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR0)
    ((div_le_one hR0).mpr (hr1.trans hR)) (inv_pos.mpr hb0) ((inv_lt_one₀ hb0).mpr hb)
  obtain ⟨v,hv,hamp⟩ := hw (shift (physical V b x) (n+1))
  let u := v / b^(n+1)
  have hu : b^(n+1)*u = v := by dsimp [u]; field_simp
  have hwidth : |u| ≤ r := by
    rw [show u = v*(b⁻¹)^(n+1) by simp [u,div_eq_mul_inv,inv_pow],abs_mul,
      abs_of_pos (pow_pos (inv_pos.mpr hb0) _)]
    calc
      _ ≤ R*(b⁻¹)^(n+1) := by gcongr
      _ ≤ r := by linarith [(lt_div_iff₀ hR0).mp hlo]
  have hpow : r^a ≤ R^a*lam^n := by
    have hh : r ≤ R*(b⁻¹)^n := by linarith [(div_le_iff₀ hR0).mp hhi]
    simpa only [Real.mul_rpow hR0.le (pow_nonneg (inv_nonneg.mpr hb0.le) n),
      ← Real.rpow_pow_comm (inv_nonneg.mpr hb0.le), hla] using Real.rpow_le_rpow hr.le hh ha.le
  refine ⟨u,hwidth,?_⟩
  rw [scaled_increment hb hs h1 V x u (n+1),hu,abs_mul,abs_of_pos (pow_pos hl _)]
  calc
    _ ≤ (d*lam/R^a)*(R^a*lam^n) := by gcongr
    _ = lam^(n+1)*d := by rw [pow_succ]; field_simp; ring
    _ < _ := mul_lt_mul_of_pos_left hamp (pow_pos hl _)

private theorem phase_height_upper {b lam a : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    (ha : 0 < a) (hla : (b⁻¹)^a = lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : ℤ → ℝ) (x r u : ℝ), 0 < r → r ≤ 1 → |u| ≤ r →
      |height tent b lam V (x+u) - height tent b lam V x| ≤ C*r^a := by
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  obtain ⟨B,hB,hw⟩ := tent_height_unit_bound hb hs h1
  refine ⟨B/lam, div_pos hB hl,?_⟩
  intro V x r u hr hr1 hu
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hr hr1 (inv_pos.mpr hb0) ((inv_lt_one₀ hb0).mpr hb)
  have hunit : |b^n*u| ≤ 1 := by
    rw [abs_mul,abs_of_pos (pow_pos hb0 n)]
    rw [inv_pow] at hhi
    simpa only [mul_inv_cancel₀ (pow_pos hb0 n).ne'] using
      mul_le_mul_of_nonneg_left (hu.trans hhi) (pow_nonneg hb0.le n)
  have hpow : lam^(n+1) ≤ r^a := by
    simpa only [← Real.rpow_pow_comm (inv_nonneg.mpr hb0.le), hla] using
      Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr hb0.le) _) hlo.le ha.le
  rw [scaled_increment hb hs h1 V x u n,abs_mul,abs_of_pos (pow_pos hl _)]
  calc
    _ ≤ lam^n*B := by gcongr; exact hw _ _ hunit
    _ = (B/lam)*lam^(n+1) := by rw [pow_succ]; field_simp; ring
    _ ≤ _ := by gcongr

/-- The two-sided stationary height oscillates by order r^α at every point
of every phase. This statement directly applies to the circle-valued phases. -/
theorem torusHeight_oscillation {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam] :
    let a := -Real.log lam/Real.log b
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (V : PhaseSpace) (x r : ℝ), 0<r → r≤1 →
      (∃ u : ℝ, |u|≤r ∧ c*r^a≤|torusHeight b lam V (x+u)-torusHeight b lam V x|) ∧
      (∀ u : ℝ, |u|≤r → |torusHeight b lam V (x+u)-torusHeight b lam V x|≤C*r^a) := by
  intro a
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have ha := div_pos (neg_pos.mpr (Real.log_neg hl h1)) (Real.log_pos hb)
  have he : (b⁻¹)^a=lam := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hb0),Real.log_inv]
    have eq : -Real.log b*a=Real.log lam := by dsimp [a]; field_simp [(Real.log_pos hb).ne']
    rw [eq,Real.exp_log hl]
  obtain ⟨c,hc,lo⟩ := phase_height_lower hb hs h1 ha he
  obtain ⟨C,hC,up⟩ := phase_height_upper hb hs h1 ha he
  refine ⟨c,C,hc,hC,?_⟩
  intro V x r hr hr1
  have lifts (j : ℤ) : ∃ t : ℝ, (t:PhaseCircle)=V j := QuotientAddGroup.mk_surjective _
  choose W hW using lifts
  have eq : (fun j => (W j : PhaseCircle))=V := funext hW
  rw [←eq]; simp only [torusHeight_of_real]
  obtain ⟨u,hu,inc⟩ := lo W x r hr hr1
  exact ⟨⟨u,hu,inc.le⟩,fun u hu => up W x r u hr hr1 hu⟩

/-- The matching oscillation bounds for the original one-sided series at its
endpoint exponent. Both constants and the cutoff work for every phase and
center. The lower bound supplies a real displacement at each requested radius. -/
theorem tent_series_oscillation {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) [NoCancel b lam] :
    let a := -Real.log lam / Real.log b
    ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧ ∀ (θ : ℕ → ℝ) (x r : ℝ), 0 < r → r ≤ r₀ →
      (∃ u : ℝ, |u| ≤ r ∧ c*r^a ≤ |series b lam θ (x+u) - series b lam θ x|) ∧
      (∀ u : ℝ, |u| ≤ r → |series b lam θ (x+u) - series b lam θ x| ≤ C*r^a) := by
  let a := -Real.log lam / Real.log b
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.mpr hb0).trans hs
  have ha : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hl h1)) (Real.log_pos hb)
  have ha1 : a < 1 := by
    apply (div_lt_one (Real.log_pos hb)).mpr
    have hh := Real.log_lt_log (inv_pos.mpr hb0) hs
    rw [Real.log_inv] at hh
    linarith
  have hla : (b⁻¹)^a = lam := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hb0),Real.log_inv]
    have he : -Real.log b * a = Real.log lam := by
      dsimp [a]; field_simp [(Real.log_pos hb).ne']
    rw [he, Real.exp_log hl]
  obtain ⟨c,hc,lo⟩ := phase_height_lower hb hs h1 ha hla
  obtain ⟨C,hC,up⟩ := phase_height_upper hb hs h1 ha hla
  obtain ⟨L,hL⟩ := uniform_profile_minus_height_lipschitz tent_lipschitz tent_norm_le hb hs h1
  have hgap := sub_pos.mpr ha1
  have cont : Continuous (fun r : ℝ => (L:ℝ)*r^(1-a)) :=
    continuous_const.mul (Real.continuous_rpow_const hgap.le)
  have small : {r : ℝ | (L:ℝ)*r^(1-a) < c/2} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt cont continuous_const).mem_nhds (by simpa [Real.zero_rpow hgap.ne'] using half_pos hc)
  obtain ⟨δ,hδ,small'⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨c/2,C+L,min 1 (δ/2),half_pos hc,by positivity,lt_min zero_lt_one (half_pos hδ),?_⟩
  intro θ x r hr hr0
  have hr1 := hr0.trans (min_le_left _ _)
  let V (j : ℤ) := θ j.toNat
  have eq (z : ℝ) : profileSeries tent b lam V z = series b lam θ z := by
    apply tsum_congr; intro n
    simp only [V,term,Int.toNat_natCast,add_comm]
  have err (u : ℝ) (hu : |u| ≤ r) :
      |(series b lam θ (x+u) - series b lam θ x) -
       (height tent b lam V (x+u) - height tent b lam V x)| ≤ L*r := by
    have hh := (hL V).dist_le_mul (x+u) x
    simp only [Real.dist_eq,eq,add_sub_cancel_left] at hh
    rw [show (series b lam θ (x+u) - series b lam θ x) -
        (height tent b lam V (x+u) - height tent b lam V x) =
       (series b lam θ (x+u) - height tent b lam V (x+u)) -
       (series b lam θ x - height tent b lam V x) by ring]
    exact hh.trans (mul_le_mul_of_nonneg_left hu L.2)
  have hsmall : (L:ℝ)*r^(1-a) < c/2 := by
    apply small'
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]
    linarith [hr0.trans (min_le_right 1 (δ/2))]
  have herr : (L:ℝ)*r ≤ c/2*r^a := by
    have he : r^(1-a)*r^a = r := by rw [← Real.rpow_add hr,sub_add_cancel,Real.rpow_one]
    calc
      _ = ((L:ℝ)*r^(1-a))*r^a := by rw [mul_assoc,he]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_nonneg hr.le _)
  constructor
  · obtain ⟨u,hu,hw⟩ := lo V x r hr hr1
    refine ⟨u,hu,?_⟩
    have he := (abs_abs_sub_abs_le (series b lam θ (x+u) - series b lam θ x)
      (height tent b lam V (x+u) - height tent b lam V x)).trans (err u hu)
    linarith [(abs_le.mp he).1]
  · intro u hu
    have he := (abs_abs_sub_abs_le (series b lam θ (x+u) - series b lam θ x)
      (height tent b lam V (x+u) - height tent b lam V x)).trans (err u hu)
    have hrr := Real.self_le_rpow_of_le_one hr.le hr1 ha1.le
    change _ ≤ (C+L)*r^a
    rw [add_mul]
    have hsum := sub_le_iff_le_add.mp (abs_le.mp he).2
    apply hsum.trans
    rw [add_comm]
    exact add_le_add (up V x r u hr hr1 hu) (mul_le_mul_of_nonneg_left hrr L.2)

end Takagi.Prof