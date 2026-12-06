import Takagi.RealKinks
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The normalized slope series on a real contracting line. An unmatched kink
of the finite prefix gives a jump that dominates the full geometric tail. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology

/-- The right-hand slope of the unit-period tent, alternating at half-integers. -/
def tentSlope (x : ℝ) : ℝ := (-1 : ℝ) ^ ⌊2*x⌋

private lemma abs_sign (k : ℤ) : |(-1 : ℝ)^k| = 1 := by
  simpa only [Real.norm_eq_abs] using (show ‖(-1 : ℝ)^k‖ = 1 by simp [norm_zpow])

/-- The normalized direction function on the real contracting line. -/
def realSlopeSeries (c q : ℝ) (U : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, q^i * tentSlope (U i + x/c^i)

private def slopePrefix (c q : ℝ) (U : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, q^i * tentSlope (U i + x/c^i)

private lemma tail_bound {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (c : ℝ) (U : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    |realSlopeSeries c q U x - slopePrefix c q U n x| ≤ q^n/(1-q) := by
  let f (i : ℕ) := q^i * tentSlope (U i + x/c^i)
  have size (i : ℕ) : ‖f i‖ = q^i := by
    simp [f,tentSlope,Real.norm_eq_abs,abs_mul,abs_sign,abs_of_nonneg hq]
  have geo := summable_geometric_of_lt_one hq h1
  have sm : Summable f := geo.of_norm_bounded _ (fun i => (size i).le)
  have shift : Summable (fun i : ℕ => ‖f (i+n)‖) := by
    simp_rw [size,pow_add]; exact geo.mul_right _
  have split := sm.sum_add_tsum_nat_add n
  change |(∑' i, f i) - ∑ i ∈ Finset.range n, f i| ≤ _
  rw [← split,add_sub_cancel_left]
  calc
    _ ≤ ∑' i : ℕ, ‖f (i+n)‖ := norm_tsum_le_tsum_norm shift
    _ = _ := by simp_rw [size,pow_add]; rw [tsum_mul_right,tsum_geometric_of_lt_one hq h1]; ring

/-- Uniform error after a finite slope prefix, including arbitrary phases. -/
theorem realSlopeSeries_prefix_error {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (c : ℝ) (U : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    |realSlopeSeries c q U x - ∑ i ∈ Finset.range n, q^i*tentSlope (U i+x/c^i)| ≤
      q^n/(1-q) := tail_bound hq h1 c U n x

theorem realSlopeSeries_abs_le {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (c : ℝ) (U : ℕ → ℝ) (x : ℝ) : |realSlopeSeries c q U x| ≤ 1/(1-q) := by
  simpa [slopePrefix] using tail_bound hq h1 c U 0 x

private lemma slopes_away {c y d : ℝ} (hc : c ≠ 0) (U : ℕ → ℝ) (i : ℕ)
    (hy : y ∉ kinkLattice c (U i) i) :
    ∀ᶠ t : ℝ in 𝓝 0,
      tentSlope (U i + (y+d*t)/c^i) = tentSlope (U i + (y-d*t)/c^i) := by
  let z := 2*(U i+y/c^i)
  let k := ⌊z⌋
  have lo : (k : ℝ) < z := (Int.floor_le z).lt_of_ne (by
    intro e; exact hy ((mem_kinkLattice_iff hc i).2 ⟨k,e.symm⟩))
  have hi := Int.lt_floor_add_one z
  have stay (a : ℝ) : ∀ᶠ t : ℝ in 𝓝 0, 2*(U i+(y+a*t)/c^i) ∈ Ioo (k:ℝ) (k+1) := by
    have H : ContinuousAt (fun t : ℝ => 2*(U i+(y+a*t)/c^i)) 0 := by fun_prop
    apply H (isOpen_Ioo.mem_nhds _)
    simpa [z] using (show z ∈ Ioo (k:ℝ) (k+1) from ⟨lo,hi⟩)
  filter_upwards [stay d,stay (-d)] with t hp hm
  rw [show y-d*t = y+(-d)*t by ring]
  simp only [tentSlope,Int.floor_eq_iff.mpr ⟨hp.1.le,hp.2⟩,Int.floor_eq_iff.mpr ⟨hm.1.le,hm.2⟩]

private lemma slope_at_kink {c y : ℝ} (hc : c ≠ 0) (U : ℕ → ℝ) (j : ℕ)
    (hy : y ∈ kinkLattice c (U j) j) {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    |tentSlope (U j+(y+(c^j/2)*t)/c^j)-tentSlope (U j+(y-(c^j/2)*t)/c^j)| = 2 := by
  obtain ⟨k,hk⟩ := (mem_kinkLattice_iff hc j).1 hy
  have eq (s : ℝ) : 2*(U j + (y+(c^j/2)*s)/c^j) = (k:ℝ)+s := by
    rw [←hk]; field_simp [pow_ne_zero j hc]; ring
  have hp : ⌊(k:ℝ)+t⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have hm : ⌊(k:ℝ)+ -t⌋ = k-1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have flip := zpow_add_one₀ (by norm_num : (-1:ℝ) ≠ 0) (k-1)
  simp only [sub_add_cancel,mul_neg_one] at flip
  rw [tentSlope,tentSlope,show y-(c^j/2)*t = y+(c^j/2)*(-t) by ring,eq,eq,hp,hm,flip]
  rw [show -(-1:ℝ)^(k-1)-(-1:ℝ)^(k-1) = (-2)*(-1:ℝ)^(k-1) by ring, abs_mul,abs_sign]
  norm_num

/-- Every interval contains a point with a positive two-sided gap in the
full series. Both the depth and the witness are chosen for the given phase. -/
theorem realSlopeSeries_jump {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0 < n → Irrational (c^n)) (hq : 0 < q) (h1 : q < 1)
    (U : ℕ → ℝ) (x r : ℝ) (hr : 0 < r) :
    ∃ y d ε : ℝ, |y-x| < r ∧ d ≠ 0 ∧ 0 < ε ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        ε ≤ |realSlopeSeries c q U (y+d*t)-realSlopeSeries c q U (y-d*t)| := by
  classical
  have nz : c ≠ 0 := by intro e; simpa [e] using irr 1 (by decide)
  have cut := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).eventually
    (gt_mem_nhds (show (0:ℝ) < (1-q)/4 by linarith))
  obtain ⟨h,hh⟩ := cut.exists
  change q^h < (1-q)/4 at hh
  obtain ⟨j,hj⟩ := (unmatched_real_kink hc irr h x r hr).exists
  obtain ⟨y,hy,hit,others⟩ := hj U
  let n := j+h+1
  let d := c^j/2
  have hd : d ≠ 0 := div_ne_zero (pow_ne_zero _ nz) (by norm_num)
  have small : q^n/(1-q) ≤ q^j/2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    have H := mul_le_mul_of_nonneg_left (le_of_lt hh) (pow_nonneg hq.le j)
    dsimp [n]; rw [pow_succ,pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h1.le (mul_nonneg (pow_nonneg hq.le j) (pow_nonneg hq.le h))]
  have stable : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ (Finset.range n).erase j,
      tentSlope (U i+(y+d*t)/c^i) = tentSlope (U i+(y-d*t)/c^i) := by
    apply (eventually_all_finset _).2
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    have hil := Finset.mem_range.mp hi'.2
    exact slopes_away nz U i (others i (by dsimp [n] at hil; omega) hi'.1)
  refine ⟨y,d,q^j,hy,hd,pow_pos hq j,?_⟩
  filter_upwards [stable.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin, (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with t stable pos ltone
  have jump : |slopePrefix c q U n (y+d*t) - slopePrefix c q U n (y-d*t)| = 2*q^j := by
    unfold slopePrefix
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j,←mul_sub,abs_mul,
      abs_of_nonneg (pow_nonneg hq.le j), slope_at_kink nz U j hit pos ltone,mul_comm]
    · intro i hi hij; rw [stable i (Finset.mem_erase.mpr ⟨hij,hi⟩),sub_self]
    · intro e; exfalso; exact e (Finset.mem_range.mpr (by dsimp [n]; omega))
  let p := slopePrefix c q U n (y+d*t)
  let m := slopePrefix c q U n (y-d*t)
  let a := realSlopeSeries c q U (y+d*t)
  let b := realSlopeSeries c q U (y-d*t)
  have plus : |a-p| ≤ q^j/2 := (tail_bound hq.le h1 ..).trans small
  have minus : |b-m| ≤ q^j/2 := (tail_bound hq.le h1 ..).trans small
  have triangle : |p-m| ≤ |a-p| + |a-b| + |b-m| := by
    calc
      _ ≤ |p-b| + |b-m| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [abs_sub_le p a b, abs_sub_comm p a]
  change |p-m| = _ at jump
  change _ ≤ |a-b|
  linarith

private lemma ae_affine {P : ℝ → Prop} (hp : ∀ᵐ x ∂volume, P x)
    (y d : ℝ) (hd : d ≠ 0) : ∀ᵐ t : ℝ ∂volume, P (y+d*t) := by
  rw [ae_iff] at hp ⊢
  change volume ((d * ·) ⁻¹' ((y + ·) ⁻¹' {x | ¬ P x})) = 0
  rw [Real.volume_preimage_mul_left hd,measure_preimage_add, hp,mul_zero]

/-- On every open interval the normalized slope series differs from each
continuous function on a set of positive Lebesgue measure. -/
theorem realSlopeSeries_no_continuous_representative {c q : ℝ}
    (hc : |c| < 1) (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) {a b : ℝ} (hab : a<b) (g : ℝ → ℝ) (hg : ContinuousOn g (Ioo a b)) :
    ¬ realSlopeSeries c q U =ᵐ[volume.restrict (Ioo a b)] g := by
  intro agree
  have ae : ∀ᵐ z : ℝ ∂volume, z ∈ Ioo a b → realSlopeSeries c q U z = g z :=
    (ae_restrict_iff' measurableSet_Ioo).1 agree
  obtain ⟨y,d,ε,hy,hd,hε,gap⟩ := realSlopeSeries_jump hc irr hq h1 U
    ((a+b)/2) ((b-a)/2) (by linarith)
  have hyI : y ∈ Ioo a b := by have H := abs_lt.mp hy; constructor <;> linarith
  have G := (hg y hyI).continuousAt (isOpen_Ioo.mem_nhds hyI)
  have along (e : ℝ) : Tendsto (fun t : ℝ => y+e*t) (𝓝 0) (𝓝 y) := by
    simpa using (continuousAt_const.add (continuousAt_const.mul continuousAt_id) :
      ContinuousAt (fun t : ℝ => y+e*t) 0).tendsto
  have diff := ((G.tendsto.comp (along d)).sub (G.tendsto.comp (along (-d)))).abs
  have near : ∀ᶠ t : ℝ in 𝓝 0, |g (y+d*t)-g (y+(-d)*t)| < ε := by
    simpa [Function.comp_def] using diff.eventually (gt_mem_nhds (show |g y-g y| < ε by simpa using hε))
  have inI (e : ℝ) := (along e).eventually (isOpen_Ioo.mem_nhds hyI)
  have imposs : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ¬ ((y+d*t ∈ Ioo a b → realSlopeSeries c q U (y+d*t) = g (y+d*t)) ∧
         (y+(-d)*t ∈ Ioo a b → realSlopeSeries c q U (y+(-d)*t) = g (y+(-d)*t))) := by
    filter_upwards [gap, near.filter_mono nhdsWithin_le_nhds,
      (inI d).filter_mono nhdsWithin_le_nhds,(inI (-d)).filter_mono nhdsWithin_le_nhds]
      with t hj ht hp hm
    rintro ⟨e,f⟩
    rw [show y-d*t = y+(-d)*t by ring,e hp,f hm] at hj
    linarith
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhdsWithin_iff.mp imposs
  have good := (ae_affine ae y d hd).and (ae_affine ae y (-d) (neg_ne_zero.mpr hd))
  obtain ⟨t,ht,ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (0:ℝ) δ) ≠ 0 by simp [Real.volume_Ioo,hδ]) (ae_restrict_of_ae good)
  exact ball ⟨by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2,ht.1⟩ ht'

end Takagi
