import Takagi.ComplexSlope
import Takagi.Prof.ComplexKinks
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Regularity and essential jumps of the slope series of a piecewise affine
profile in the complex contracting plane. All almost-everywhere claims use
planar volume. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory
open scoped Topology

def complexSlopeSeries (c : ℂ) (q : ℝ) (U : ℕ → ℝ) (w : ℂ) : ℝ :=
  ∑' i : ℕ, q^i*tentSlope (U i+(w/c^i).re)

/-- Avoiding every level gives continuity even if the phase and the point
both vary. -/
theorem complexSlopeSeries_continuousAt_family {X : Type*} [TopologicalSpace X]
    (c : ℂ) {q : ℝ} (hq : 0 ≤ q) (h1 : q<1) (U : X → ℕ → ℝ)
    (w : X → ℂ) (x : X) (hU : ∀ i, ContinuousAt (fun z => U z i) x) (hw : ContinuousAt w x)
    (regular : ∀ i, w x ∉ complexKinkLevel c (U x i) i) :
    ContinuousAt (fun z => complexSlopeSeries c q (U z) (w z)) x := by
  let V (z : X) (i : ℕ) := U z i+(w z/c^i).re
  have H := realSlopeSeries_continuousAt_family (c := 1) one_ne_zero hq h1 V (fun _ => 0) x
    (fun i => (hU i).add (Complex.continuous_re.continuousAt.comp (hw.div_const _)))
    continuousAt_const (fun i hi => regular i (by
      obtain ⟨m,k,hk⟩ := hi
      exact ⟨m,k,by simpa [V] using hk⟩))
  simpa only [realSlopeSeries,complexSlopeSeries,zero_div,add_zero,V] using H

private lemma complex_level_null {d : ℂ} (hd : d ≠ 0) (t : ℝ) :
    volume {w : ℂ | (w/d).re=t} = 0 := by
  let A : AffineSubspace ℝ ℂ := {
    carrier := {w : ℂ | (w/d).re=t}
    smul_vsub_vadd_mem := by
      intro a x y z hx hy hz
      change ((a • (x-y)+z)/d).re=t
      change (x/d).re=t at hx
      change (y/d).re=t at hy
      change (z/d).re=t at hz
      rw [add_div,Complex.real_smul, mul_div_assoc,sub_div,Complex.add_re,Complex.re_ofReal_mul,
        Complex.sub_re,hx,hy,hz]; ring }
  apply Measure.addHaar_affineSubspace volume A
  intro eq
  have mem : (t+1:ℝ)*d ∈ A := eq ▸ AffineSubspace.mem_top ..
  change ((((t+1:ℝ):ℂ)*d)/d).re=t at mem
  rw [mul_div_cancel_right₀ _ hd,Complex.ofReal_re] at mem
  linarith

/-- Almost every parameter avoids all knot lines simultaneously. -/
theorem complexKinkLevel_ae_avoid {c : ℂ} (nz : c≠0) (U : ℕ → ℝ) :
    ∀ᵐ w : ℂ ∂volume, ∀ i, w ∉ complexKinkLevel c (U i) i := by
  have avoid (i : ℕ) (m : Fin PLProfile.N) (k : ℤ) : ∀ᵐ w : ℂ ∂volume, (w/c^i).re ≠ PLProfile.knot m + k - U i := by
    rw [ae_iff]; simpa using complex_level_null (pow_ne_zero i nz) (PLProfile.knot m + k - U i)
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (fun m => ae_all_iff.2 (avoid i m)))] with w hw
  rintro i ⟨m,k,hk⟩
  exact hw i m k (by linarith)

theorem complexSlopeSeries_ae_continuousAt {c : ℂ} (nz : c≠0) {q : ℝ}
    (hq : 0≤q) (h1 : q<1) (U : ℕ → ℝ) :
    ∀ᵐ w : ℂ ∂volume, ContinuousAt (complexSlopeSeries c q U) w := by
  filter_upwards [complexKinkLevel_ae_avoid nz U] with w hw
  exact complexSlopeSeries_continuousAt_family c hq h1 (fun _ => U) id w
    (fun _ => continuousAt_const) continuousAt_id hw

private lemma sample_complex_sides {y d : ℂ} (hd : d ≠ 0) {u : ℝ} {k : ℤ}
    (hit : u+(y/d).re = jumpPt + k) {R : ℝ} (hR : 0<R)
    {P : ℂ → Prop} (hp : ∀ᵐ w : ℂ ∂volume, P w) :
    ∃ a ∈ Metric.ball y R, ∃ b ∈ Metric.ball y R, P a ∧ P b ∧
      u+(a/d).re ∈ Ioo (jumpPt + k) (jumpPt + k + jumpGap) ∧
      u+(b/d).re ∈ Ioo (jumpPt + k - jumpGap) (jumpPt + k) := by
  let f (z : ℂ) := u+(z/d).re
  have cf : Continuous f := by fun_prop
  have g0 := jumpGap_pos
  let t := min (jumpGap/2) (R/(2*(‖d‖+1)))
  have ht : 0<t := lt_min (by linarith) (by positivity)
  have small : ‖d‖*t < R := by
    have H := (le_div_iff₀ (show 0<2*(‖d‖+1) by positivity)).1 (min_le_right (jumpGap/2) (R/(2*(‖d‖+1))))
    change t*(2*(‖d‖+1)) ≤ R at H
    nlinarith [mul_nonneg (norm_nonneg d) ht.le]
  have qt : t ≤ jumpGap/2 := min_le_left ..
  have probe (s : ℝ) (hs : |s|=t) :
      y+d*(s:ℂ) ∈ Metric.ball y R ∧ f (y+d*(s:ℂ))=jumpPt+k+s := by
    constructor
    · simpa [Metric.mem_ball,dist_eq_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,hs] using small
    · dsimp [f]; rw [add_div,mul_div_cancel_left₀ _ hd,Complex.add_re,Complex.ofReal_re]; linarith
  have pick (lo hi : ℝ) (w : ℂ) (hw : w ∈ Metric.ball y R) (hlo : lo<f w) (hhi : f w<hi) :
      ∃ z ∈ Metric.ball y R, P z ∧ f z ∈ Ioo lo hi := by
    let V := Metric.ball y R ∩ f ⁻¹' Ioo lo hi
    have op : IsOpen V := Metric.isOpen_ball.inter (isOpen_Ioo.preimage cf)
    obtain ⟨z,hz,hP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (op.measure_pos volume ⟨w,hw,hlo,hhi⟩).ne' (ae_restrict_of_ae hp)
    exact ⟨z,hz.1,hP,hz.2⟩
  obtain ⟨p,hp'⟩ := probe t (abs_of_pos ht)
  obtain ⟨m,hm'⟩ := probe (-t) (by simp [abs_of_pos ht])
  obtain ⟨a,ha,pa,fa⟩ := pick (jumpPt+k) (jumpPt+k+jumpGap) _ p (by rw [hp']; linarith) (by rw [hp']; linarith)
  obtain ⟨b,hb,pb,fb⟩ := pick (jumpPt+k-jumpGap) (jumpPt+k) _ m (by rw [hm']; linarith) (by rw [hm']; linarith)
  exact ⟨a,ha,b,hb,pa,pb,fa,fb⟩

/-- On every disc the slope differs from each continuous function on a set
of positive planar measure. In particular a jump on a transverse line
cannot be discarded as a planar null set. -/
theorem complexSlopeSeries_no_continuous_representative {c : ℂ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) {q : ℝ} (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (x : ℂ) {r : ℝ} (hr : 0<r) (g : ℂ → ℝ) (hg : ContinuousOn g (Metric.ball x r)) :
    ¬ complexSlopeSeries c q U =ᵐ[volume.restrict (Metric.ball x r)] g := by
  classical
  intro agree
  have ae := (ae_restrict_iff' measurableSet_ball).1 agree
  have J0 := jumpSize_pos
  obtain ⟨h,hh⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).eventually
    (gt_mem_nhds (show (0:ℝ)<(1-q)*jumpSize/4 by have := sub_pos.2 h1; positivity))).exists
  change q^h < (1-q)*jumpSize/4 at hh
  obtain ⟨j,hj⟩ := (unmatched_complex_kink nz hc irr h x r hr).exists
  obtain ⟨y,hy,⟨k,hit⟩,others⟩ := hj U
  let n := j+h+1
  let V (z : ℂ) (i : ℕ) := U i+(z/c^i).re
  let partialSlope (z : ℂ) := ∑ i ∈ Finset.range n, q^i*tentSlope (V z i)
  have powpos := pow_pos hq j
  have tail (z : ℂ) : |complexSlopeSeries c q U z-partialSlope z| ≤ q^j*jumpSize/4 := by
    have H := realSlopeSeries_prefix_error hq.le h1 1 (V z) n 0
    apply (show |complexSlopeSeries c q U z-partialSlope z| ≤ q^n/(1-q) by
      simpa only [complexSlopeSeries,realSlopeSeries,partialSlope,zero_div,add_zero,V] using H).trans
    apply (div_le_iff₀ (by linarith)).2
    have H' := mul_le_mul_of_nonneg_left hh.le powpos.le
    dsimp [n]; rw [pow_succ,pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h1.le (mul_nonneg powpos.le (pow_nonneg hq.le h))]
  have stable : ∀ᶠ z in 𝓝 y, ∀ i ∈ (Finset.range n).erase j,
      tentSlope (V z i)=tentSlope (V y i) := by
    apply (eventually_all_finset _).2
    intro i hi
    have cf : Continuous (fun w : ℂ => V w i) := by fun_prop (disch := assumption)
    have reg : ∀ (m : Fin PLProfile.N) (k : ℤ), V y i ≠ PLProfile.knot m + k := fun m k e =>
      others i (by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; dsimp [n] at this; omega)
        (Finset.mem_erase.mp hi).1 ⟨m,k,e⟩
    exact cf.continuousAt.eventually (tentSlope_eventually_eq reg)
  have cg := (hg y hy).continuousAt (Metric.isOpen_ball.mem_nhds hy)
  have ng := cg (Metric.ball_mem_nhds (g y) (show 0<q^j*jumpSize/8 by positivity))
  obtain ⟨R,hR,region⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (Metric.isOpen_ball.mem_nhds hy) ng) stable)
  obtain ⟨a,ha,b,hb,pa,pb,fa,fb⟩ := sample_complex_sides (pow_ne_zero j nz) hit hR ae
  obtain ⟨⟨ax,ag⟩,ast⟩ := region ha
  obtain ⟨⟨bx,bg⟩,bst⟩ := region hb
  have jump : |partialSlope a-partialSlope b|=q^j*jumpSize := by
    dsimp only [partialSlope]
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j,←mul_sub,abs_mul,abs_of_pos powpos]
    · congr 1
      have e1 : V a j = jumpPt + k + (V a j - (jumpPt + k)) := by ring
      have e2 : V b j = jumpPt + k - ((jumpPt + k) - V b j) := by ring
      change |tentSlope (V a j) - tentSlope (V b j)| = _
      rw [e1, e2]
      exact slope_jump_at (by simp only [V] at fa ⊢; linarith [fa.1]) (by simp only [V] at fa ⊢; linarith [fa.2])
        (by simp only [V] at fb ⊢; linarith [fb.2]) (by simp only [V] at fb ⊢; linarith [fb.1])
    · intro i hi diff; rw [ast i (Finset.mem_erase.mpr ⟨diff,hi⟩),bst i (Finset.mem_erase.mpr ⟨diff,hi⟩),sub_self]
    · intro miss; exact (miss (Finset.mem_range.mpr (by dsimp [n]; omega))).elim
  have ta := tail a
  have tb := tail b
  rw [pa ax] at ta
  rw [pb bx] at tb
  change dist (g a) (g y) < _ at ag
  change dist (g b) (g y) < _ at bg
  rw [Real.dist_eq] at ag bg
  have Jq : 0 < q^j*jumpSize := by positivity
  linarith [abs_sub_le (partialSlope a) (g a) (partialSlope b),abs_sub_le (g a) (g b) (partialSlope b),
    abs_sub_le (g a) (g y) (g b),abs_sub_comm (partialSlope a) (g a),abs_sub_comm (g y) (g b)]

end Takagi.Prof
