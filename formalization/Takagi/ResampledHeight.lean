import Takagi.ExponentialDirections
import Takagi.PhaseMarginals

/-! The direction laws from negative-coordinate flips are the slopes of
actual external Takagi heights on a single common neighbourhood. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped ENNReal Topology

private theorem tent_increment_on_piece (x y : ℝ) (same : ⌊2*y⌋=⌊2*x⌋) :
    tent y-tent x=tentSlope x*(y-x) := by
  obtain ⟨m,hm | hm⟩ := Int.even_or_odd' ⌊2*x⌋
  all_goals
    have X := Int.floor_eq_iff.1 hm
    have Y := Int.floor_eq_iff.1 (same.trans hm)
    push_cast at X Y
    have rec (z : ℝ) : tent z=tent (z-(m:ℝ)) := by simpa only [sub_add_cancel] using tent_add_int (z-m) m
    rw [rec y,rec x]
  · rw [tent_left (by constructor <;> linarith [Y.1,Y.2]),tent_left (by constructor <;> linarith [X.1,X.2])]
    norm_num [tentSlope,hm,zpow_mul]
  · rw [tent_right (by constructor <;> linarith [Y.1,Y.2]),tent_right (by constructor <;> linarith [X.1,X.2])]
    rw [tentSlope,hm,zpow_add₀ (by norm_num : (-1:ℝ)≠0),zpow_mul]
    norm_num

private theorem floor_half_shift {x y w : ℝ} (same : ⌊2*y⌋=⌊2*x⌋) (hw : w=0 ∨ w=1/2) :
    ⌊2*(y+w)⌋=⌊2*(x+w)⌋ := by
  rcases hw with rfl | rfl
  · simpa using same
  · simp only [show ∀ z : ℝ, 2*(z+1/2)=2*z+(1:ℤ) by intro z; push_cast; ring,Int.floor_add_intCast,same]

theorem pastFlip_height_on_piece {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (V : ℤ → ℝ) (L : ℕ) (v : FlipAddress) (t : ℝ)
    (clear : ∀ n : ℕ, ⌊2*(V (Int.negSucc n)+b^(Int.negSucc n)*t)⌋=⌊2*V (Int.negSucc n)⌋) :
    let W := fun j => V j+pastFlip L v j
    height tent b lam W t-height tent b lam V t =
      (pastSlopeValue (b*lam)⁻¹ W-pastSlopeValue (b*lam)⁻¹ V)*t := by
  intro W
  let d (j : ℤ) := incrementTerm tent b lam W j t-incrementTerm tent b lam V j t
  have sm (U : ℤ → ℝ) := summable_increment tent_lipschitz tent_norm_le hb hs h1 U t
  have sD : Summable d := (sm W).sub (sm V)
  have Dnat : Summable (fun n : ℕ => d (n:ℤ)) := sD.comp_injective Nat.cast_injective
  have Dneg : Summable (fun n : ℕ => d (-(n+1:ℤ))) :=
    sD.comp_injective (i := fun n : ℕ => -((n:ℤ)+1)) (by intro i j h; dsimp at h; omega)
  let q := (b*lam)⁻¹
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  have q0 : 0<q := inv_pos.mpr (mul_pos b0 l0)
  have hq : q<1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  let f (U : ℤ → ℝ) (n : ℕ) := q^(n+1)*tentSlope (U (Int.negSucc n))
  have summ (U : ℤ → ℝ) : Summable (f U) := ((summable_geometric_of_lt_one q0.le hq).mul_right q).of_norm_bounded _
    (fun n => by simp [f,tentSlope,norm_mul,norm_zpow,pow_succ,Real.norm_of_nonneg (pow_nonneg q0.le _),Real.norm_of_nonneg q0.le])
  have negterm (n : ℕ) : d (Int.negSucc n) = (f W n-f V n)*t := by
    let j := Int.negSucc n
    have hw : pastFlip L v j=0 ∨ pastFlip L v j=1/2 := by dsimp [j,pastFlip]; split <;> simp
    have same := floor_half_shift (clear n) hw
    have same' : ⌊2*(W j+b^j*t)⌋=⌊2*W j⌋ := by
      convert same using 2 <;> dsimp only [W,j] <;> ring
    have coeff : lam^j*b^j=q^(n+1) := by simp [j,zpow_negSucc,q,mul_pow,inv_pow,mul_comm]
    change lam^j*(tent (W j+b^j*t)-tent (W j))-lam^j*(tent (V j+b^j*t)-tent (V j))=_
    rw [tent_increment_on_piece _ _ same',tent_increment_on_piece _ _ (clear n)]
    simp only [add_sub_cancel_left,f,←coeff]
    change _ = (lam^j*b^j*tentSlope (W j)-lam^j*b^j*tentSlope (V j))*t
    ring
  change (∑' j, incrementTerm tent b lam W j t)-(∑' j, incrementTerm tent b lam V j t)=_
  rw [←(sm W).tsum_sub (sm V)]
  change (∑' j, d j)=_
  rw [tsum_of_nat_of_neg_add_one Dnat Dneg]
  have zero (n : ℕ) : d (n:ℤ)=0 := by simp [d,incrementTerm,W,pastFlip]
  simp_rw [zero]; rw [tsum_zero,zero_add]
  change (∑' n : ℕ, d (Int.negSucc n))=_
  simp_rw [negterm]
  rw [tsum_mul_right,(summ W).tsum_sub (summ V)]; rfl

/-- At the exponential test parameters, for Haar-almost every phase a
single neighbourhood works simultaneously for the whole family of
flips. On this neighbourhood the differences of the actual two-sided
heights are exactly linear, with an atomless law of slopes. -/
theorem exp_four_height_directions :
    let b := Real.exp 4
    let lam := Real.exp (-2)
    let q := (b*lam)⁻¹
    ∀ᵐ V ∂(physicalHaar b : Measure PhaseSpace), ∃ d : ℝ, 0<d ∧
      let U := fun j => phaseLift (V j)
      let W := fun (v : FlipAddress) j => U j+pastFlip 1 v j
      let slope := fun v => pastSlopeValue q (W v)-pastSlopeValue q U
      NoAtoms (flipLaw.map slope) ∧ ∀ v t, |t|<d →
        height tent b lam (W v) t-height tent b lam U t=slope v*t := by
  intro b lam q
  have hb : 1<b := Real.one_lt_exp_iff.2 (by norm_num)
  have hs : b⁻¹<lam := by dsimp [b,lam]; rw [← Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hl : lam<1 := Real.exp_lt_one_iff.2 (by norm_num)
  filter_upwards [stationary_past_avoids_knots hb (physicalHaar b) (physicalHaar_stationary hb).2] with V H
  obtain ⟨d,pos,clear⟩ := H
  refine ⟨d,pos,(exp_four_atomless_directions.2.2 (fun j => phaseLift (V j))).2.2,?_⟩
  intro v t ht
  exact pastFlip_height_on_piece hb hs hl _ _ _ _ (clear t ht)

/-- The flips used in the slope law preserve every full Haar event, jointly
in the independent perturbation and the original phase. -/
theorem exp_four_resampling_preserves_full_sets {A : Set PhaseSpace} (mA : MeasurableSet A)
    (full : ∀ᵐ V ∂(physicalHaar (Real.exp 4) : Measure PhaseSpace), V ∈ A) :
    ∀ᵐ V ∂(physicalHaar (Real.exp 4) : Measure PhaseSpace), ∀ᵐ v ∂flipLaw,
      V+(fun j => (pastFlip 1 v j : PhaseCircle)) ∈ A := by
  let w (v : FlipAddress) (j : ℤ) : PhaseCircle := pastFlip 1 v j
  have mw : Measurable w := (continuous_pastFlip 1).measurable
  have ms : MeasurableSet {z : FlipAddress × PhaseSpace | z.2+w z.1 ∈ A} :=
    (measurable_snd.add (mw.comp measurable_fst)) mA
  apply (Measure.ae_ae_comm ms).1
  apply Eventually.of_forall
  intro v
  have hb : 1<Real.exp 4 := Real.one_lt_exp_iff.2 (by norm_num)
  exact ((physicalHaar_stationary hb).2 ⟨w v,exp_four_atomless_directions.1 v⟩).quasiMeasurePreserving.ae full

end Takagi
