import Takagi.CantorEscape
import Mathlib.MeasureTheory.Function.Floor

/-! Transporting relative mass escape from ternary addresses to the physical
slope measure. The scalar and planar estimates use the same probability. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- Slope in the past directions, with the series starting at depth one. -/
def realPastSlope (c q : ℝ) (U : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, q^(i+1)*tentSlope (U (i+1)+x/c^(i+1))

theorem realPastSlope_shift (c : ℝ) (q : ℝ) (U : ℕ → ℝ) (x : ℝ) :
    realPastSlope c q U x = q*realSlopeSeries c q (fun i => U (i+1)) (x/c) := by
  unfold realPastSlope realSlopeSeries; rw [←tsum_mul_left]
  apply tsum_congr; intro i
  rw [pow_succ,pow_succ,div_div]; ring_nf

theorem realPastSlope_measurable (c : ℝ) {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (U : ℕ → ℝ) : Measurable (realPastSlope c q U) := by
  let f (i : ℕ) (x : ℝ) := q^(i+1)*tentSlope (U (i+1)+x/c^(i+1))
  have each (i : ℕ) : Measurable (f i) := by
    have H : Measurable (fun x : ℝ => ⌊2*(U (i+1)+x/c^(i+1))⌋) :=
      Int.measurable_floor.comp (by fun_prop)
    exact measurable_const.mul ((measurable_of_countable (f := fun k : ℤ => (-1:ℝ)^k)).comp H)
  apply measurable_of_tendsto_metrizable (f := fun n x => ∑ i ∈ Finset.range n, f i x)
    (fun n => Finset.measurable_sum _ fun i _ => each i)
  apply tendsto_pi_nhds.mpr; intro x
  have sm : Summable (fun i => f i x) := ((summable_geometric_of_lt_one hq h1).mul_right q).of_norm_bounded _
    (fun i => by simp [f,tentSlope,norm_mul,norm_zpow,pow_succ,Real.norm_eq_abs,abs_of_nonneg hq])
  exact sm.hasSum.tendsto_sum_nat

/-- A fixed fraction of mass in each small ball lies outside every interval
of radius ε times the ball radius. -/
def ScalarMassEscape (ν : Measure ℝ) (S : Set ℝ) : Prop :=
  ∃ ε > 0, ∃ r₀ > 0, ∀ z ∈ S, ∀ r > 0, r ≤ r₀ → ∀ t : ℝ,
    ENNReal.ofReal ε * ν (Metric.ball z r) ≤ ν (Metric.ball z r ∩ {y | ε*r < |y-t|})

/-- The same relative estimate in Euclidean discs, for all normalized affine
lines. L1-normalized normals give strip widths comparable to Euclidean ones. -/
def PlanarMassEscape (ν : Measure (ℝ × ℝ)) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ ε > 0, ∃ r₀ > 0, ∀ z ∈ S, ∀ r > 0, r ≤ r₀ → ∀ A B C : ℝ, |A|+|B|=1 →
    ENNReal.ofReal ε * ν (openDisc z r) ≤ ν (openDisc z r ∩ outsideLine A B C (ε*r))

private def codedEscape (f : TernaryAddress → ℝ × ℝ) (plane : Prop) : Prop :=
  ∃ ε > 0, ∃ r₀ > 0, ∀ v r, 0<r → r ≤ r₀ → ∀ A B C : ℝ, |A|+|B|=1 → (A=0 ∨ plane) →
    let S := f ⁻¹' openDisc (f v) r
    ENNReal.ofReal ε * ternaryLaw S ≤ ternaryLaw (S ∩ f ⁻¹' outsideLine A B C (ε*r))

private def similarityCode (f : TernaryAddress → ℝ × ℝ) (a b H : ℝ) (v : TernaryAddress) :
    ℝ × ℝ := (a+H*(f v).1,b+H*(f v).2)

private lemma transportEscape {f : TernaryAddress → ℝ × ℝ} {plane} (h : codedEscape f plane)
    (a b H : ℝ) (hH : 0 < H) : codedEscape (similarityCode f a b H) plane := by
  obtain ⟨ε,hε,R,hR,escape⟩ := h
  refine ⟨ε,hε,H*R,mul_pos hH hR,?_⟩
  intro v r hr small A B C unit test
  obtain ⟨s,rfl⟩ : ∃ s, r = H*s := ⟨r/H, by field_simp⟩
  have hs : 0 < s := pos_of_mul_pos_right hr hH.le
  let c' := (A*a+B*b+C)/H
  have cc : c'*H = A*a+B*b+C := div_mul_cancel₀ _ hH.ne'
  have compare := escape v s hs ((mul_le_mul_left hH).mp small) A B c' unit test
  have disc : (similarityCode f a b H) ⁻¹' openDisc (similarityCode f a b H v) (H*s)
      = f ⁻¹' openDisc (f v) s := by
    ext w
    change ((a+H*_)-(a+H*_))^2+((b+H*_)-(b+H*_))^2 < (H*s)^2 ↔ _
    simp only [add_sub_add_left_eq_sub,←mul_sub,mul_pow,←mul_add]
    exact mul_lt_mul_left (sq_pos_of_pos hH)
  have line : (similarityCode f a b H) ⁻¹' outsideLine A B C (ε*(H*s)) =
      f ⁻¹' outsideLine A B c' (ε*s) := by
    ext w
    have eq : A*(a+H*(f w).1)+B*(b+H*(f w).2)+C =
        (A*(f w).1+B*(f w).2+c')*H := by linear_combination -cc
    change ε*(H*s) < |A*(a+H*(f w).1)+B*(b+H*(f w).2)+C| ↔ _
    rw [eq,abs_mul,abs_of_pos hH,show ε*(H*s)=(ε*s)*H by ring]
    exact mul_lt_mul_right hH
  dsimp only; rw [disc,line]; exact compare

private lemma scalarOfCode {g : TernaryAddress → ℝ} (hg : Measurable g)
    (h : codedEscape (fun w => (0,g w)) False) : ScalarMassEscape (ternaryLaw.map g) (range g) := by
  obtain ⟨ε,hε,R,hR,escape⟩ := h
  refine ⟨ε,hε,R,hR,?_⟩
  rintro _ ⟨v,rfl⟩ r hr small t
  have H := escape v r hr small 0 1 (-t) (by norm_num) (Or.inl rfl)
  let f (w : TernaryAddress) : ℝ × ℝ := (0,g w)
  have ball : f ⁻¹' openDisc (f v) r = g ⁻¹' Metric.ball (g v) r := by
    ext w
    change ((0:ℝ)-0)^2+(g w-g v)^2 < r^2 ↔ dist (g w) (g v) < r
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,Real.dist_eq]
    rw [←sq_abs (g w-g v)]
    constructor
    · intro h; by_contra! e; nlinarith [mul_self_le_mul_self hr.le e]
    · intro h; nlinarith [mul_self_lt_mul_self (abs_nonneg _) h]
  have line : f ⁻¹' outsideLine 0 1 (-t) (ε*r) = g ⁻¹' {y | ε*r < |y-t|} := by
    ext w; simp [f,outsideLine,sub_eq_add_neg]
  change ENNReal.ofReal ε * ternaryLaw (f ⁻¹' _) ≤ ternaryLaw ((f ⁻¹' _) ∩ f ⁻¹' _) at H
  rw [ball,line] at H
  rw [Measure.map_apply hg measurableSet_ball,Measure.map_apply hg (measurableSet_ball.inter
    (measurableSet_lt measurable_const (by fun_prop)))]
  exact H

private lemma planarOfCode {f : TernaryAddress → ℝ × ℝ} (hf : Measurable f)
    (h : codedEscape f True) : PlanarMassEscape (ternaryLaw.map f) (range f) := by
  obtain ⟨ε,hε,R,hR,escape⟩ := h
  refine ⟨ε,hε,R,hR,?_⟩
  rintro _ ⟨v,rfl⟩ r hr small A B C unit
  have ball : MeasurableSet (openDisc (f v) r) := measurableSet_lt (by fun_prop) measurable_const
  have line : MeasurableSet (outsideLine A B C (ε*r)) := measurableSet_lt measurable_const (by fun_prop)
  rw [Measure.map_apply hf ball,Measure.map_apply hf (ball.inter line)]
  exact escape v r hr small A B C unit (Or.inr trivial)

/-- Real-conjugate case of the paper's directions-from-kinks lemma. Each open
interval contains a compact copy of the ternary Cantor space at continuity
points of the actual past-slope function. The same probability gives scalar
escape for all q and Euclidean joint escape when q equals |c|. -/
theorem real_past_direction_measure {c q : ℝ} (hc : |c| < 1)
    (irr : ∀ n : ℕ, 0<n → Irrational (c^n)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (x₀ r : ℝ) (hr : 0<r) :
    ∃ (x : TernaryAddress → ℝ) (ω : Measure ℝ),
      Topology.IsClosedEmbedding x ∧ range x ⊆ Metric.ball x₀ r ∧
      (∀ z ∈ range x, ContinuousAt (realPastSlope c q U) z) ∧
      ω = ternaryLaw.map x ∧ IsProbabilityMeasure ω ∧ ω (range x) = 1 ∧
      ScalarMassEscape (ω.map (realPastSlope c q U)) ((realPastSlope c q U) '' range x) ∧
      (|c|=q → PlanarMassEscape (ω.map (fun z => (z,realPastSlope c q U z)))
        ((fun z => (z,realPastSlope c q U z)) '' range x)) := by
  classical
  have nz : c ≠ 0 := by intro e; simpa [e] using irr 1 (by decide)
  obtain ⟨D⟩ := exists_realSlopeBlocks hc irr hq h1
  let V (i : ℕ) := U (i+1)
  obtain ⟨l,ok⟩ := (D.place (r/|c|) (div_pos hr (abs_pos.mpr nz))).exists
  obtain ⟨a,inside,clear⟩ := ok V (x₀/c)
  let W := slopeTailPhase c V l a
  let t (v : TernaryAddress) := D.tailPoint W v 0
  let p (v : TernaryAddress) := a+c^l*t v
  let x (v : TernaryAddress) := c*p v
  let P := realPastSlope c q U
  let C := q*slopePrefixValue c q V l a
  let H := q*q^l
  have hH : 0 < H := mul_pos hq (pow_pos hq _)
  let J := Metric.closedBall a (D.κ*|c|^l)
  have ain : a ∈ J := Metric.mem_closedBall_self (mul_nonneg D.radius_pos.le (pow_nonneg (abs_nonneg c) _))
  have pin (v) : p v ∈ J := by
    change |(a+c^l*t v)-a| ≤ D.κ*|c|^l
    rw [add_sub_cancel_left,abs_mul,abs_pow,mul_comm D.κ]
    exact mul_le_mul_of_nonneg_left (D.tailPoint_bound hc W v 0) (by positivity)
  have coord (v) : P (x v) = C+H*D.tailHeight W v 0 := by
    change realPastSlope c q U (c*p v) = _
    rw [realPastSlope_shift c, mul_div_cancel_left₀ _ nz]
    have rec := realSlopeSeries_rescale nz hq.le h1 V l (convex_closedBall a _).isPreconnected clear ain (pin v)
    change realSlopeSeries c q V (p v) = _ at rec
    change q*realSlopeSeries c q V (p v) = C+H*D.tailHeight W v 0
    rw [rec]; change q*(_+q^l*realSlopeSeries c q W (t v)) = q*_+(q*q^l)*realSlopeSeries c q W (t v); ring
  have cx : Continuous x := by
    exact continuous_const.mul (continuous_const.add
      (continuous_const.mul (D.tailPoint_continuous nz hc hq.le h1 W)))
  have emb := cx.isClosedEmbedding (show Function.Injective x by
    intro v w eq
    have H' := congrArg P eq
    rw [coord,coord] at H'
    exact D.tailHeight_injective nz hc hq h1 W (mul_left_cancel₀ hH.ne' (add_left_cancel H')))
  let ω := ternaryLaw.map x
  have mP : Measurable P := realPastSlope_measurable c hq.le h1 U
  have yC : Continuous (P ∘ x) := by
    simp only [Function.comp_def,coord]; exact continuous_const.add
      (continuous_const.mul (D.tailHeight_continuous nz hc hq.le h1 W))
  refine ⟨x,ω,emb,?_,?_,rfl,isProbabilityMeasure_map cx.measurable.aemeasurable,?_,?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    have h := inside (pin v)
    change |p v-x₀/c| < r/|c| at h
    change |c*p v-x₀| < r
    rw [show c*p v-x₀=c*(p v-x₀/c) by field_simp; ring,abs_mul,mul_comm]
    exact (lt_div_iff₀ (abs_pos.mpr nz)).mp h
  · rintro _ ⟨v,rfl⟩
    have regular (i : ℕ) : p v ∉ kinkLattice c (V i) i := by
      by_cases small : i < l
      · exact Set.disjoint_left.mp (clear i small) (pin v)
      · let j := i-l
        have idx : j+l=i := Nat.sub_add_cancel (by omega)
        intro hit
        obtain ⟨m,hm⟩ := (mem_kinkLattice_iff nz i).1 hit
        apply D.tailPoint_regular nz hc W v j 0
        apply (mem_kinkLattice_iff nz j).2
        refine ⟨m,?_⟩
        change 2*(slopeTailPhase c V l a j+t v/c^j) = m
        rw [←hm,←idx]; dsimp [p,slopeTailPhase]; rw [pow_add]
        field_simp [pow_ne_zero _ nz]; ring
    have cont : ContinuousAt (realSlopeSeries c q V) (p v) :=
      realSlopeSeries_continuousAt_family nz hq.le h1 (fun _ => V) id (p v)
        (fun _ => continuousAt_const) continuousAt_id regular
    have eq : x v / c = p v := mul_div_cancel_left₀ _ nz
    rw [←eq] at cont
    change ContinuousAt (realPastSlope c q U) (x v)
    simp_rw [show realPastSlope c q U = (fun z => q*realSlopeSeries c q V (z/c)) from
      funext (realPastSlope_shift c q U)]
    exact continuousAt_const.mul (cont.comp (f := fun z : ℝ => z/c) (by fun_prop))
  · rw [show ω = ternaryLaw.map x from rfl,Measure.map_apply cx.measurable emb.isClosed_range.measurableSet]
    simp
  · have raw : codedEscape (D.directionCode W 0) False := by
      obtain ⟨ε,hε,raw⟩ := D.directionCode_escape nz hc hq h1 W 0 (Or.inl rfl)
      exact ⟨ε,hε,D.gap,D.gap_pos,fun v r hr small A B C norm mode =>
        raw v r hr small A B C norm (fun _ => mode.resolve_right id)⟩
    have lifted := transportEscape raw 0 C H hH
    have eq : similarityCode (D.directionCode W 0) 0 C H = fun v => (0,P (x v)) := by
      funext v; simp [similarityCode,RealSlopeBlocks.directionCode,coord]
    rw [eq] at lifted
    rw [show ω = ternaryLaw.map x from rfl,Measure.map_map mP cx.measurable,←Set.range_comp]
    exact scalarOfCode yC.measurable lifted
  · intro equal
    let m := (c*c^l)/H
    have hm : |m|=1 := by
      simp only [m,abs_div,abs_mul,abs_pow,equal,abs_of_pos hH]; exact div_self hH.ne'
    have raw : codedEscape (D.directionCode W m) True := by
      obtain ⟨ε,hε,raw⟩ := D.directionCode_escape nz hc hq h1 W m (Or.inr ⟨hm,equal⟩)
      exact ⟨ε,hε,D.gap,D.gap_pos,fun v r hr small A B C norm _ =>
        raw v r hr small A B C norm (fun z => by simp [z] at hm)⟩
    have lifted := transportEscape raw (c*a) C H hH
    have eq : similarityCode (D.directionCode W m) (c*a) C H = fun v => (x v,P (x v)) := by
      funext v; apply Prod.ext
      · dsimp [similarityCode,RealSlopeBlocks.directionCode,x,p,t,m]; field_simp; ring
      · exact (coord v).symm
    rw [eq] at lifted
    have meas : Measurable (fun z : ℝ => (z,realPastSlope c q U z)) := measurable_id.prodMk mP
    rw [show ω = ternaryLaw.map x from rfl,Measure.map_map meas cx.measurable,←Set.range_comp]
    exact planarOfCode (cx.measurable.prodMk yC.measurable) lifted

end Takagi
