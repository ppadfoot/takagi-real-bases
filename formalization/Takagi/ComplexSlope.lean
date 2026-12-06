import Takagi.ComplexKinks
import Takagi.RealSimplex
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Regularity and essential jumps of the genuine slope series in the
complex contracting plane. All almost-everywhere claims use planar volume. -/
noncomputable section
namespace Takagi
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
      obtain ⟨k,hk⟩ := (mem_kinkLattice_iff one_ne_zero i).1 hi
      exact ⟨k,by simpa [V] using hk⟩))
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

/-- Almost every parameter avoids all kink lines simultaneously. -/
theorem complexKinkLevel_ae_avoid {c : ℂ} (nz : c≠0) (U : ℕ → ℝ) :
    ∀ᵐ w : ℂ ∂volume, ∀ i, w ∉ complexKinkLevel c (U i) i := by
  have avoid (i : ℕ) (k : ℤ) : ∀ᵐ w : ℂ ∂volume, (w/c^i).re ≠ (k:ℝ)/2-U i := by
    rw [ae_iff]; simpa using complex_level_null (pow_ne_zero i nz) ((k:ℝ)/2-U i)
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (avoid i))] with w hw
  rintro i ⟨k,hk⟩
  exact hw i k (by linarith)

theorem complexSlopeSeries_ae_continuousAt {c : ℂ} (nz : c≠0) {q : ℝ}
    (hq : 0≤q) (h1 : q<1) (U : ℕ → ℝ) :
    ∀ᵐ w : ℂ ∂volume, ContinuousAt (complexSlopeSeries c q U) w := by
  filter_upwards [complexKinkLevel_ae_avoid nz U] with w hw
  exact complexSlopeSeries_continuousAt_family c hq h1 (fun _ => U) id w
    (fun _ => continuousAt_const) continuousAt_id hw

private lemma sample_complex_sides {y d : ℂ} (hd : d ≠ 0) {u : ℝ} {k : ℤ}
    (hit : 2*(u+(y/d).re)=k) {R : ℝ} (hR : 0<R)
    {P : ℂ → Prop} (hp : ∀ᵐ w : ℂ ∂volume, P w) :
    ∃ a ∈ Metric.ball y R, ∃ b ∈ Metric.ball y R, P a ∧ P b ∧
      ⌊2*(u+(a/d).re)⌋=k ∧ ⌊2*(u+(b/d).re)⌋=k-1 := by
  let f (z : ℂ) := 2*(u+(z/d).re)
  have cf : Continuous f := by fun_prop
  let t := min (1/4:ℝ) (R/(2*(‖d‖+1)))
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have small : ‖d‖*t < R := by
    have H := (le_div_iff₀ (show 0<2*(‖d‖+1) by positivity)).1 (min_le_right (1/4:ℝ) (R/(2*(‖d‖+1))))
    change t*(2*(‖d‖+1)) ≤ R at H
    nlinarith [mul_nonneg (norm_nonneg d) ht.le]
  have qt : t ≤ 1/4 := min_le_left ..
  have probe (s : ℝ) (hs : |s|=t) :
      y+d*(s:ℂ) ∈ Metric.ball y R ∧ f (y+d*(s:ℂ))=(k:ℝ)+2*s := by
    constructor
    · simpa [Metric.mem_ball,dist_eq_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,hs] using small
    · dsimp [f]; rw [add_div,mul_div_cancel_left₀ _ hd,Complex.add_re,Complex.ofReal_re]; linarith
  have pick (l : ℤ) (w : ℂ) (hw : w ∈ Metric.ball y R) (lo : (l:ℝ)<f w) (hi : f w<(l:ℝ)+1) :
      ∃ z ∈ Metric.ball y R, P z ∧ ⌊f z⌋=l := by
    let V := Metric.ball y R ∩ f ⁻¹' Ioo (l:ℝ) (l+1)
    have op : IsOpen V := Metric.isOpen_ball.inter (isOpen_Ioo.preimage cf)
    obtain ⟨z,hz,hP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (op.measure_pos volume ⟨w,hw,lo,hi⟩).ne' (ae_restrict_of_ae hp)
    exact ⟨z,hz.1,hP,Int.floor_eq_iff.mpr ⟨hz.2.1.le,hz.2.2⟩⟩
  obtain ⟨p,hp'⟩ := probe t (abs_of_pos ht)
  obtain ⟨m,hm'⟩ := probe (-t) (by simp [abs_of_pos ht])
  obtain ⟨a,ha,pa,fa⟩ := pick k _ p (by rw [hp']; linarith) (by rw [hp']; linarith)
  obtain ⟨b,hb,pb,fb⟩ := pick (k-1) _ m (by rw [hm']; push_cast; linarith) (by rw [hm']; push_cast; linarith)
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
  obtain ⟨h,hh⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).eventually
    (gt_mem_nhds (show (0:ℝ)<(1-q)/4 by linarith))).exists
  change q^h < (1-q)/4 at hh
  obtain ⟨j,hj⟩ := (unmatched_complex_kink nz hc irr h x r hr).exists
  obtain ⟨y,hy,⟨k,hit⟩,others⟩ := hj U
  let n := j+h+1
  let V (z : ℂ) (i : ℕ) := U i+(z/c^i).re
  let partialSlope (z : ℂ) := ∑ i ∈ Finset.range n, q^i*tentSlope (V z i)
  have powpos := pow_pos hq j
  have tail (z : ℂ) : |complexSlopeSeries c q U z-partialSlope z| ≤ q^j/2 := by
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
    let f (w : ℂ) := 2*V w i
    have cf : Continuous f := by fun_prop (disch := assumption)
    have hlo := Int.floor_le (f y)
    have hhi := Int.lt_floor_add_one (f y)
    have lt := lt_of_le_of_ne hlo (fun e => others i (by
      have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; dsimp [n] at this; omega)
      (Finset.mem_erase.mp hi).1 ⟨_,e.symm⟩)
    filter_upwards [cf.continuousAt (isOpen_Ioo.mem_nhds ⟨lt,hhi⟩)] with z hz
    exact congrArg (fun a : ℤ => (-1:ℝ)^a) (Int.floor_eq_iff.mpr ⟨hz.1.le,hz.2⟩)
  have cg := (hg y hy).continuousAt (Metric.isOpen_ball.mem_nhds hy)
  have ng := cg (Metric.ball_mem_nhds (g y) (show 0<q^j/4 by positivity))
  obtain ⟨R,hR,region⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (Metric.isOpen_ball.mem_nhds hy) ng) stable)
  obtain ⟨a,ha,b,hb,pa,pb,fa,fb⟩ := sample_complex_sides (pow_ne_zero j nz) hit hR ae
  obtain ⟨⟨ax,ag⟩,ast⟩ := region ha
  obtain ⟨⟨bx,bg⟩,bst⟩ := region hb
  have flip := zpow_add_one₀ (by norm_num : (-1:ℝ) ≠ 0) (k-1)
  simp only [sub_add_cancel,mul_neg_one] at flip
  have jump : |partialSlope a-partialSlope b|=2*q^j := by
    dsimp only [partialSlope]
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j,←mul_sub,abs_mul,abs_of_pos powpos]
    · change q^j*|(-1:ℝ)^⌊2*(U j+(a/c^j).re)⌋-(-1:ℝ)^⌊2*(U j+(b/c^j).re)⌋|=_
      rw [fa,fb,flip,show -(-1:ℝ)^(k-1)-(-1:ℝ)^(k-1)=(-2)*(-1:ℝ)^(k-1) by ring,abs_mul]
      have norm : |(-1:ℝ)^(k-1)|=1 := by
        rw [← Real.norm_eq_abs,norm_zpow]; simp
      rw [norm]; norm_num; ring
    · intro i hi diff; rw [ast i (Finset.mem_erase.mpr ⟨diff,hi⟩),bst i (Finset.mem_erase.mpr ⟨diff,hi⟩),sub_self]
    · intro miss; exact (miss (Finset.mem_range.mpr (by dsimp [n]; omega))).elim
  have ta := tail a
  have tb := tail b
  rw [pa ax] at ta
  rw [pb bx] at tb
  change dist (g a) (g y) < _ at ag
  change dist (g b) (g y) < _ at bg
  rw [Real.dist_eq] at ag bg
  linarith [abs_sub_le (partialSlope a) (g a) (partialSlope b),abs_sub_le (g a) (g b) (partialSlope b),
    abs_sub_le (g a) (g y) (g b),abs_sub_comm (partialSlope a) (g a),abs_sub_comm (g y) (g b)]

end Takagi
