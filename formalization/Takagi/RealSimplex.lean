import Takagi.KinkJump
import Mathlib.Analysis.Normed.Group.Tannery

/-! Continuity points of the real slope series supply an affine simplex with
distinct heights in every interval. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology

/-- The slope series depends continuously on both phase and position at a
parameter for which the horizontal coordinate avoids all kink levels. -/
theorem realSlopeSeries_continuousAt_family {X : Type*} [TopologicalSpace X]
    {c q : ℝ} (hc : c ≠ 0) (hq : 0 ≤ q) (h1 : q < 1)
    (U : X → ℕ → ℝ) (v : X → ℝ) (x : X)
    (hU : ∀ i, ContinuousAt (fun z => U z i) x) (hv : ContinuousAt v x)
    (regular : ∀ i, v x ∉ kinkLattice c (U x i) i) :
    ContinuousAt (fun z => realSlopeSeries c q (U z) (v z)) x := by
  let f (z : X) (i : ℕ) := q^i * tentSlope (U z i+v z/c^i)
  change Tendsto (fun z => ∑' i, f z i) (𝓝 x) (𝓝 (∑' i, f x i))
  apply tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hq h1)
  · intro i
    let s (z : X) := 2*(U z i+v z/c^i)
    let k := ⌊s x⌋
    have low : (k : ℝ) < s x := (Int.floor_le _).lt_of_ne (by
      intro e; exact regular i ((mem_kinkLattice_iff hc i).2 ⟨k,e.symm⟩))
    have top := Int.lt_floor_add_one (s x)
    have H : ContinuousAt s x := continuousAt_const.mul ((hU i).add (hv.div_const _))
    have nearby := H (isOpen_Ioo.mem_nhds (show s x ∈ Ioo (k:ℝ) (k+1) from ⟨low,top⟩))
    apply tendsto_const_nhds.congr'
    filter_upwards [nearby] with w hw
    change q^i*(-1:ℝ)^k = q^i*(-1:ℝ)^⌊s w⌋
    rw [Int.floor_eq_iff.mpr ⟨hw.1.le,hw.2⟩]
  · exact Eventually.of_forall (fun z i => by simp [f,tentSlope,norm_mul,norm_zpow,abs_of_nonneg hq,Real.norm_of_nonneg])

theorem realSlopeSeries_ae_continuousAt {c q : ℝ} (hc : c ≠ 0) (hq : 0 ≤ q)
    (h1 : q < 1) (U : ℕ → ℝ) : ∀ᵐ x : ℝ ∂volume, ContinuousAt (realSlopeSeries c q U) x := by
  have avoid (i : ℕ) : ∀ᵐ x : ℝ ∂volume, x ∉ kinkLattice c (U i) i :=
    (Set.countable_range _).ae_not_mem _
  filter_upwards [ae_all_iff.2 avoid] with x hx
  exact realSlopeSeries_continuousAt_family hc hq h1 (fun _ => U) id x
    (fun _ => continuousAt_const) continuousAt_id hx

private lemma open_interval_at {s : Set ℝ} (hs : IsOpen s) {x : ℝ} (hx : x ∈ s) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ Ioo a b ⊆ s := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hs x hx
  exact ⟨x-r,x+r,by linarith,by linarith,by simpa [Real.ball_eq_Ioo] using hball⟩

private lemma interval_within {s : Set ℝ} {x : ℝ} (hs : s ∈ 𝓝 x) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ Ioo a b ⊆ s := by
  obtain ⟨V,hV,hopen,hx⟩ := mem_nhds_iff.mp hs
  obtain ⟨a,b,ha,hb,h⟩ := open_interval_at hopen hx
  exact ⟨a,b,ha,hb,h.trans hV⟩

/-- A continuity point can be chosen off any given continuous graph while
its height also avoids an arbitrary finite list. -/
theorem realSlopeSeries_avoid_graph {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) {a b : ℝ} (hab : a<b) (g : ℝ → ℝ) (hg : Continuous g) (F : Finset ℝ) :
    ∃ x ∈ Ioo a b, ContinuousAt (realSlopeSeries c q U) x ∧
      realSlopeSeries c q U x ≠ g x ∧ realSlopeSeries c q U x ∉ F := by
  classical
  let B := realSlopeSeries c q U
  have nz : c ≠ 0 := by intro e; simpa [e] using irr 1 (by decide)
  have cont : ∀ᵐ z ∂volume, ContinuousAt B z := realSlopeSeries_ae_continuousAt nz hq.le h1 U
  obtain ⟨x,hx,cx,ne⟩ : ∃ x ∈ Ioo a b, ContinuousAt B x ∧ B x ≠ g x := by
    by_contra! h
    apply realSlopeSeries_no_continuous_representative hc irr hq h1 U hab g hg.continuousOn
    filter_upwards [ae_restrict_of_ae cont,ae_restrict_mem measurableSet_Ioo] with z cz hz
    exact h z hz cz
  by_contra! bad
  let removed : Set ℝ := ↑(F.erase (B x))
  have miss : removedᶜ ∈ 𝓝 (B x) :=
    (F.erase (B x)).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [removed])
  have off : ∀ᶠ z in 𝓝 x, B z ≠ g z := (cx.ne_iff_eventually_ne hg.continuousAt).mp ne
  have good := inter_mem (inter_mem (isOpen_Ioo.mem_nhds hx) (cx miss)) off
  obtain ⟨l,r,hl,hr,V⟩ := interval_within good
  apply realSlopeSeries_no_continuous_representative hc irr hq h1 U (hl.trans hr)
    (fun _ => B x) continuousOn_const
  filter_upwards [ae_restrict_of_ae cont,ae_restrict_mem measurableSet_Ioo] with z cz hz
  obtain ⟨⟨iz,mz⟩,dz⟩ := V hz
  have mem := bad z iz cz dz
  by_contra different
  exact mz (Finset.mem_erase.mpr ⟨different,mem⟩)

/-- The three vertices lie on the true direction graph at continuity points,
have distinct heights, and have a nonzero affine determinant. -/
theorem realSlopeSeries_triangle {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) {a b : ℝ} (hab : a<b) :
    let B := realSlopeSeries c q U
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, ∃ z ∈ Ioo a b,
      ContinuousAt B x ∧ ContinuousAt B y ∧ ContinuousAt B z ∧
      B x ≠ B y ∧ B x ≠ B z ∧ B y ≠ B z ∧
      (y-x)*(B z-B x) ≠ (z-x)*(B y-B x) := by
  classical
  let B := realSlopeSeries c q U
  obtain ⟨x,hx,cx,_,_⟩ := realSlopeSeries_avoid_graph hc irr hq h1 U hab
    (fun _ => 0) continuous_const ∅
  obtain ⟨y,hy,cy,dy,_⟩ := realSlopeSeries_avoid_graph hc irr hq h1 U hab
    (fun _ => B x) continuous_const ∅
  change B y ≠ B x at dy
  have yx : y-x ≠ 0 := sub_ne_zero.mpr (fun e => dy (congrArg B e))
  let line (t : ℝ) := B x + (t-x)*(B y-B x)/(y-x)
  obtain ⟨z,hz,cz,dz,avoid⟩ := realSlopeSeries_avoid_graph hc irr hq h1 U hab
    line (by dsimp [line]; fun_prop) {B x,B y}
  change B z ∉ ({B x,B y}:Finset ℝ) at avoid
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at avoid
  refine ⟨x,hx,y,hy,z,hz,cx,cy,cz,dy.symm,Ne.symm avoid.1,Ne.symm avoid.2,?_⟩
  intro eq
  apply dz
  change B z = B x+(z-x)*(B y-B x)/(y-x)
  field_simp [yx]
  change (y-x)*(B z-B x) = (z-x)*(B y-B x) at eq
  linarith

/-- The triangle on the physical contracting direction for the golden ratio,
including when q equals the modulus of its conjugate. -/
theorem golden_slope_triangle {q : ℝ} (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) {a b : ℝ} (hab : a<b) :
    let B := realSlopeSeries goldenConj q U
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, ∃ z ∈ Ioo a b,
      ContinuousAt B x ∧ ContinuousAt B y ∧ ContinuousAt B z ∧
      B x ≠ B y ∧ B x ≠ B z ∧ B y ≠ B z ∧
      (y-x)*(B z-B x) ≠ (z-x)*(B y-B x) :=
  realSlopeSeries_triangle (abs_lt.mpr ⟨neg_one_lt_goldConj,goldConj_neg.trans zero_lt_one⟩)
    goldenConj_powers_irrational hq h1 U hab

end Takagi
