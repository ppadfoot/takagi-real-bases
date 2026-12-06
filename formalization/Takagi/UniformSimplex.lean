import Takagi.RealSimplex

/-! Uniformity of the real direction simplex. The phase parameter ranges over a
compact product of intervals. At points away from kinks, the slope series is
jointly continuous in that parameter and in the horizontal coordinate. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology

abbrev SlopeTriple := ℝ × ℝ × ℝ
private abbrev SlopePhaseCube := ℕ → Icc (0:ℝ) 1

/-- The minimum of the three vertical separations and the absolute determinant.
A positive lower bound controls all four quantities for the same vertices. -/
def slopeTriangleMargin (p v : SlopeTriple) : ℝ :=
  min |v.1-v.2.1| (min |v.1-v.2.2| (min |v.2.1-v.2.2|
    |(p.2.1-p.1)*(v.2.2-v.1)-(p.2.2-p.1)*(v.2.1-v.1)|))

private lemma margin_cont : Continuous (fun t : SlopeTriple × SlopeTriple =>
    slopeTriangleMargin t.1 t.2) := by unfold slopeTriangleMargin; fun_prop

def tripleHeights (f : ℝ → ℝ) (p : SlopeTriple) : SlopeTriple := (f p.1,f p.2.1,f p.2.2)

private def inWindow (a b : ℝ) : Set SlopeTriple := Ioo a b ×ˢ (Ioo a b ×ˢ Ioo a b)

private lemma inWindow_open (a b : ℝ) : IsOpen (inWindow a b) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

private lemma cube_joint {c q : ℝ} (hc : c ≠ 0) (hq : 0 ≤ q) (h1 : q < 1)
    (u : SlopePhaseCube) (x : ℝ) (regular : ∀ i, x ∉ kinkLattice c (u i) i) :
    ContinuousAt (fun t : SlopePhaseCube × ℝ =>
      realSlopeSeries c q (fun i => (t.1 i : ℝ)) t.2) (u,x) := by
  exact realSlopeSeries_continuousAt_family (X := SlopePhaseCube × ℝ) hc hq h1 (fun t i => (t.1 i:ℝ)) Prod.snd
    (u,x) (fun i => (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).continuousAt)
    continuous_snd.continuousAt regular

private lemma regular_near (c : ℝ) (U : ℕ → ℝ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Metric.ball x r, ∀ i, z ∉ kinkLattice c (U i) i := by
  have ae : ∀ᵐ z : ℝ ∂volume, ∀ i, z ∉ kinkLattice c (U i) i :=
    ae_all_iff.2 (fun i => (Set.countable_range _).ae_not_mem _)
  exact Measure.exists_mem_of_measure_ne_zero_of_ae (Metric.measure_ball_pos volume x hr).ne'
    (ae_restrict_of_ae ae)

private lemma regular_triple {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) {a b : ℝ} (hab : a<b) :
    ∃ p ∈ inWindow a b,
      (∀ i, p.1 ∉ kinkLattice c (U i) i) ∧ (∀ i, p.2.1 ∉ kinkLattice c (U i) i) ∧
      (∀ i, p.2.2 ∉ kinkLattice c (U i) i) ∧
      0 < slopeTriangleMargin p (tripleHeights (realSlopeSeries c q U) p) := by
  let B := realSlopeSeries c q U
  obtain ⟨x,hx,y,hy,z,hz,cx,cy,cz,nxy,nxz,nyz,det⟩ := realSlopeSeries_triangle hc irr hq h1 U hab
  let p : SlopeTriple := (x,y,z)
  have V : ContinuousAt (tripleHeights B) p := by
    exact (cx.comp (f := fun z : SlopeTriple => z.1) (x := p) (by fun_prop)).prodMk
      ((cy.comp (f := fun z : SlopeTriple => z.2.1) (x := p) (by fun_prop)).prodMk
       (cz.comp (f := fun z : SlopeTriple => z.2.2) (x := p) (by fun_prop)))
  have C : ContinuousAt (fun p' => slopeTriangleMargin p' (tripleHeights B p')) p :=
    margin_cont.continuousAt.comp (continuousAt_id.prodMk V)
  have pos : 0 < slopeTriangleMargin p (tripleHeights B p) := by
    simpa [p,B,tripleHeights,slopeTriangleMargin,lt_min_iff,abs_pos,sub_ne_zero] using
      And.intro nxy (And.intro nxz (And.intro nyz det))
  have N := inter_mem ((inWindow_open a b).mem_nhds (show p ∈ _ from ⟨hx,hy,hz⟩))
    (C (lt_mem_nhds pos))
  obtain ⟨r,hr,W⟩ := Metric.mem_nhds_iff.mp N
  obtain ⟨x',hx',rx⟩ := regular_near c U x hr
  obtain ⟨y',hy',ry⟩ := regular_near c U y hr
  obtain ⟨z',hz',rz⟩ := regular_near c U z hr
  obtain ⟨win,test⟩ := W (show (x',y',z') ∈ Metric.ball p r by
    simpa [p,Metric.mem_ball,Prod.dist_eq,max_lt_iff] using And.intro hx' (And.intro hy' hz'))
  exact ⟨_,win,rx,ry,rz,test⟩

private lemma uniform_near_phase {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    {a b : ℝ} (hab : a<b) (u : SlopePhaseCube) :
    ∃ V ∈ 𝓝 u, ∃ p : SlopeTriple, ∃ e > 0, ∀ u' ∈ V, ∀ z ∈ Metric.ball p e,
      z ∈ inWindow a b ∧ e < slopeTriangleMargin z
        (tripleHeights (realSlopeSeries c q (fun i => (u' i:ℝ))) z) := by
  let B (v : SlopePhaseCube) := realSlopeSeries c q (fun i => (v i:ℝ))
  have nz : c ≠ 0 := by intro e; simpa [e] using irr 1 (by decide)
  obtain ⟨p,hp,rx,ry,rz,pos⟩ := regular_triple hc irr hq h1 (fun i => (u i:ℝ)) hab
  let m := slopeTriangleMargin p (tripleHeights (B u) p)
  have X := cube_joint nz hq.le h1 u p.1 rx
  have Y := cube_joint nz hq.le h1 u p.2.1 ry
  have Z := cube_joint nz hq.le h1 u p.2.2 rz
  have A : ContinuousAt (fun t : SlopePhaseCube × SlopeTriple => tripleHeights (B t.1) t.2) (u,p) := by
    exact (X.comp (f := fun w : SlopePhaseCube × SlopeTriple => (w.1,w.2.1)) (x := (u,p)) (by fun_prop)).prodMk
      ((Y.comp (f := fun w : SlopePhaseCube × SlopeTriple => (w.1,w.2.2.1)) (x := (u,p)) (by fun_prop)).prodMk
       (Z.comp (f := fun w : SlopePhaseCube × SlopeTriple => (w.1,w.2.2.2)) (x := (u,p)) (by fun_prop)))
  have C : ContinuousAt (fun t : SlopePhaseCube × SlopeTriple =>
      slopeTriangleMargin t.2 (tripleHeights (B t.1) t.2)) (u,p) :=
    margin_cont.continuousAt.comp (continuous_snd.continuousAt.prodMk A)
  change 0 < m at pos
  have Cwin : ContinuousAt (fun t : SlopePhaseCube × SlopeTriple => t.2) (u,p) := continuous_snd.continuousAt
  have N : {t : SlopePhaseCube × SlopeTriple | t.2 ∈ inWindow a b ∧
      m/2 < slopeTriangleMargin t.2 (tripleHeights (B t.1) t.2)} ∈ 𝓝 (u,p) :=
    inter_mem (Cwin ((inWindow_open a b).mem_nhds hp)) (C (lt_mem_nhds (show m/2 < m by linarith)))
  obtain ⟨V,hV,D,hD,rect⟩ := mem_nhds_prod_iff.1 N
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.1 hD
  refine ⟨V,hV,p,min r (m/2),lt_min hr (by linarith),?_⟩
  intro u' hu' z hz
  obtain ⟨win,gap⟩ := rect (show (u',z) ∈ V ×ˢ D from
    ⟨hu',ball (Metric.ball_subset_ball (min_le_left ..) hz)⟩)
  exact ⟨win,(min_le_right ..).trans_lt gap⟩

private lemma tentSlope_add_int (x : ℝ) (k : ℤ) : tentSlope (x+k) = tentSlope x := by
  have eq : 2*(x+(k:ℝ)) = 2*x + ((2*k:ℤ):ℝ) := by push_cast; ring
  simp only [tentSlope,eq,Int.floor_add_intCast,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
  rw [zpow_mul]
  norm_num

private lemma slopeSeries_fract (c q : ℝ) (U : ℕ → ℝ) :
    realSlopeSeries c q (fun i => Int.fract (U i)) = realSlopeSeries c q U := by
  funext x
  apply tsum_congr; intro i
  have H := tentSlope_add_int (Int.fract (U i)+x/c^i) ⌊U i⌋
  have eq : Int.fract (U i)+x/c^i+⌊U i⌋ = U i + x/c^i := by linarith [Int.fract_add_floor (U i)]
  rw [eq] at H
  simp [H]

/-- On every fixed open interval there is a positive common horizontal radius
and separation margin for all phase sequences. Every triple of points in the
three selected intervals simultaneously has separated heights and determinant
bounded away from zero. The choice of centers may depend on the phases. -/
theorem realSlopeSeries_uniform_triangle {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    {a b : ℝ} (hab : a<b) :
    ∃ e > 0, ∀ U : ℕ → ℝ, ∃ p : SlopeTriple, ∀ z ∈ Metric.ball p e,
      z ∈ Ioo a b ×ˢ (Ioo a b ×ˢ Ioo a b) ∧
        e < slopeTriangleMargin z (tripleHeights (realSlopeSeries c q U) z) := by
  classical
  choose V hV p e he rect using uniform_near_phase hc irr hq h1 hab
  obtain ⟨S,cover⟩ := finite_cover_nhds hV
  have contains (v : SlopePhaseCube) : ∃ w ∈ S, v ∈ V w := by
    obtain ⟨w,hw,hv⟩ := mem_iUnion₂.mp (cover.symm ▸ (mem_univ v))
    exact ⟨w,hw,hv⟩
  let v0 : SlopePhaseCube := fun _ => ⟨0,by norm_num⟩
  obtain ⟨w,hw,_⟩ := contains v0
  have nonempty : S.Nonempty := ⟨w,hw⟩
  let δ := S.inf' nonempty e
  have pos : 0 < δ := (Finset.lt_inf'_iff _).2 (fun v _ => he v)
  refine ⟨δ,pos,?_⟩
  intro U
  let v : SlopePhaseCube := fun i => ⟨Int.fract (U i), (Int.fract_nonneg _), (Int.fract_lt_one _).le⟩
  obtain ⟨t,ht,htv⟩ := contains v
  have small : δ ≤ e t := Finset.inf'_le _ ht
  refine ⟨p t,?_⟩
  intro z hz
  obtain ⟨win,test⟩ := rect t v htv z (Metric.ball_subset_ball small hz)
  change e t < slopeTriangleMargin z (tripleHeights (realSlopeSeries c q (fun i => Int.fract (U i))) z) at test
  rw [slopeSeries_fract] at test
  exact ⟨win,small.trans_lt test⟩

end Takagi
