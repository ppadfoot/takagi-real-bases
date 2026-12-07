import Takagi.ComplexCantorEscape
import Takagi.DirectionDecay

/-! The direction measure for complex conjugates. A single physical parameter
provides both coefficients in the equal-scale joint projection. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Filter
open scoped ENNReal Topology

def complexPastSlope (c : ℂ) (q : ℝ) (U : ℕ → ℝ) (x : ℂ) : ℝ :=
  ∑' i : ℕ, q^(i+1)*tentSlope (U (i+1)+(x/c^(i+1)).re)

theorem complexPastSlope_shift (c : ℂ) (q : ℝ) (U : ℕ → ℝ) (x : ℂ) :
    complexPastSlope c q U x=q*complexSlopeSeries c q (fun i => U (i+1)) (x/c) := by
  unfold complexPastSlope complexSlopeSeries
  rw [←tsum_mul_left]; apply tsum_congr; intro i
  rw [pow_succ,pow_succ,div_div,mul_comm c]; ring

theorem complexPastSlope_measurable (c : ℂ) {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (U : ℕ → ℝ) : Measurable (complexPastSlope c q U) := by
  let f (i : ℕ) (x : ℂ) := q^(i+1)*tentSlope (U (i+1)+(x/c^(i+1)).re)
  have each (i : ℕ) : Measurable (f i) := by
    have H : Measurable (fun x : ℂ => ⌊2*(U (i+1)+(x/c^(i+1)).re)⌋) :=
      Int.measurable_floor.comp (by fun_prop)
    exact measurable_const.mul ((measurable_of_countable (f := fun k : ℤ => (-1:ℝ)^k)).comp H)
  apply measurable_of_tendsto_metrizable (f := fun n x => ∑ i ∈ Finset.range n, f i x)
    (fun n => Finset.measurable_sum _ fun i _ => each i)
  apply tendsto_pi_nhds.mpr; intro x
  have sm : Summable (fun i => f i x) := ((summable_geometric_of_lt_one hq h1).mul_right q).of_norm_bounded _
    (fun i => by simp [f,tentSlope,norm_mul,norm_zpow,pow_succ,Real.norm_eq_abs,abs_of_nonneg hq])
  exact sm.hasSum.tendsto_sum_nat

/-- Relative escape from every affine plane with Euclidean unit normal. -/
def SpatialMassEscape (ν : Measure (ℂ × ℝ)) (S : Set (ℂ × ℝ)) : Prop :=
  ∃ ε>0, ∃ r₀>0, ∀ z ∈ S, ∀ r>0, r ≤ r₀ → ∀ A : ℂ, ∀ B C : ℝ, ‖A‖^2+B^2=1 →
    ENNReal.ofReal ε * ν (jointBall z r) ≤ ν (jointBall z r ∩ outsidePlane A B C (ε*r))

theorem SpatialMassEscape.strip_decay {μ : Measure (ℂ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℂ × ℝ)} (h : SpatialMassEscape μ K) :
    ∃ ε>0, ∃ r₀>0, ∀ z ∈ K, ∀ r>0, r ≤ r₀ → ∀ A : ℂ, ∀ B C : ℝ, ‖A‖^2+B^2=1 →
    μ.real (jointBall z r ∩ {p | |(A*p.1).re+B*p.2+C|<ε*r}) ≤ (1-ε)*μ.real (jointBall z r) := by
  obtain ⟨ε,ep,R,rp,esc⟩ := h
  refine ⟨ε,ep,R,rp,?_⟩
  intro z hz r hr small A B C unit
  apply strip_complement_bound μ ep.le (measurableSet_lt (by fun_prop) measurable_const)
    (show MeasurableSet (outsidePlane A B C (ε*r)) from measurableSet_lt measurable_const (by fun_prop))
    _ (esc z hz r hr small A B C unit)
  exact disjoint_left.2 (fun p (near : |(A*p.1).re+B*p.2+C|<ε*r) (far : ε*r < |(A*p.1).re+B*p.2+C|) => lt_asymm near far)

/-- The directions-from-kinks lemma for complex conjugates. Both laws are
images of one probability on a compact set of continuity points. -/
theorem complex_past_direction_measure {c : ℂ} {q : ℝ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (x₀ : ℂ) (r : ℝ) (hr : 0<r) :
    ∃ (x : FourAddress → ℂ) (ω : Measure ℂ),
      Topology.IsClosedEmbedding x ∧ range x ⊆ Metric.ball x₀ r ∧
      (∀ z ∈ range x, ContinuousAt (complexPastSlope c q U) z) ∧
      ω = fourLaw.map x ∧ IsProbabilityMeasure ω ∧ ω (range x) = 1 ∧
      ScalarMassEscape (ω.map (complexPastSlope c q U)) ((complexPastSlope c q U) '' range x) ∧
      (‖c‖=q → SpatialMassEscape (ω.map (fun z => (z,complexPastSlope c q U z)))
        ((fun z => (z,complexPastSlope c q U z)) '' range x)) := by
  classical
  obtain ⟨D⟩ := exists_complexSlopeBlocks nz hc irr hq h1
  let V (i : ℕ) := U (i+1)
  obtain ⟨l,ok⟩ := (D.place (r/‖c‖) (div_pos hr (norm_pos_iff.mpr nz))).exists
  obtain ⟨a,inside,clear⟩ := ok V (x₀/c)
  let W := complexTailPhase c V l a
  let t (v : FourAddress) := D.tailPoint W v 0
  let p (v : FourAddress) := a+c^l*t v
  let x (v : FourAddress) := c*p v
  let P := complexPastSlope c q U
  let C := q*complexSlopePrefix c q V l a
  let H := q*q^l
  have hH : 0 < H := mul_pos hq (pow_pos hq _)
  let J := Metric.closedBall a (D.κ*‖c‖^l)
  have ain : a ∈ J := Metric.mem_closedBall_self (mul_nonneg D.radius_pos.le (pow_nonneg (norm_nonneg c) _))
  have pin (v) : p v ∈ J := by
    change ‖(a+c^l*t v)-a‖ ≤ D.κ*‖c‖^l
    rw [add_sub_cancel_left,norm_mul,norm_pow,mul_comm D.κ]
    exact mul_le_mul_of_nonneg_left (D.tailPoint_bound hc W v 0) (by positivity)
  have coord (v) : P (x v) = C+H*D.tailHeight W v 0 := by
    change complexPastSlope c q U (c*p v) = _
    rw [complexPastSlope_shift c, mul_div_cancel_left₀ _ nz]
    have rec := complexSlopeSeries_rescale nz hq.le h1 V l (convex_closedBall a _).isPreconnected clear ain (pin v)
    change complexSlopeSeries c q V (p v) = _ at rec
    change q*complexSlopeSeries c q V (p v) = C+H*D.tailHeight W v 0
    rw [rec]; change q*(_+q^l*complexSlopeSeries c q W (t v)) = q*_+(q*q^l)*complexSlopeSeries c q W (t v); ring
  have cx : Continuous x := by
    exact continuous_const.mul (continuous_const.add
      (continuous_const.mul (D.tailPoint_continuous nz hc hq.le h1 W)))
  have emb := cx.isClosedEmbedding (show Function.Injective x by
    intro v w eq
    have H' := congrArg P eq
    rw [coord,coord] at H'
    exact D.tailHeight_injective nz hc hq h1 W (mul_left_cancel₀ hH.ne' (add_left_cancel H')))
  let ω := fourLaw.map x
  have mP : Measurable P := complexPastSlope_measurable c hq.le h1 U
  have yC : Continuous (P ∘ x) := by
    simp only [Function.comp_def,coord]; exact continuous_const.add
      (continuous_const.mul (D.tailHeight_continuous nz hc hq.le h1 W))
  refine ⟨x,ω,emb,?_,?_,rfl,isProbabilityMeasure_map cx.measurable.aemeasurable,?_,?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    have h := inside (pin v)
    change ‖p v-x₀/c‖ < r/‖c‖ at h
    change ‖c*p v-x₀‖ < r
    rw [show c*p v-x₀=c*(p v-x₀/c) by field_simp; ring,norm_mul,mul_comm]
    exact (lt_div_iff₀ (norm_pos_iff.mpr nz)).mp h
  · rintro _ ⟨v,rfl⟩
    have regular (i : ℕ) : p v ∉ complexKinkLevel c (V i) i := by
      by_cases small : i < l
      · exact Set.disjoint_left.mp (clear i small) (pin v)
      · let j := i-l
        have idx : j+l=i := Nat.sub_add_cancel (by omega)
        intro hit
        obtain ⟨m,hm⟩ := hit
        apply D.tailPoint_regular nz hc W v j 0
        refine ⟨m,?_⟩
        change 2*(complexTailPhase c V l a j+(t v/c^j).re) = m
        have rec : p v/c^i=a/c^i+t v/c^j := by
          dsimp [p]; rw [←idx,pow_add]; field_simp [nz]; ring
        rw [←hm,rec,Complex.add_re]; simp only [complexTailPhase,idx]; ring
    have cont : ContinuousAt (complexSlopeSeries c q V) (p v) :=
      complexSlopeSeries_continuousAt_family c hq.le h1 (fun _ => V) id (p v)
        (fun _ => continuousAt_const) continuousAt_id regular
    have eq : x v / c = p v := mul_div_cancel_left₀ _ nz
    rw [←eq] at cont
    change ContinuousAt (complexPastSlope c q U) (x v)
    simp_rw [show complexPastSlope c q U = (fun z => q*complexSlopeSeries c q V (z/c)) from
      funext (complexPastSlope_shift c q U)]
    exact continuousAt_const.mul (cont.comp (f := fun z : ℂ => z/c) (by fun_prop))
  · rw [show ω = fourLaw.map x from rfl,Measure.map_apply cx.measurable emb.isClosed_range.measurableSet]
    simp
  · obtain ⟨ε,ep,est⟩ := D.jointCode_escape nz hc hq h1 W 0 0 C H hH (Or.inl rfl)
    rw [show ω = fourLaw.map x from rfl,Measure.map_map mP cx.measurable,←Set.range_comp]
    refine ⟨ε,ep,H*D.δ,mul_pos hH D.width_pos,?_⟩
    rintro _ ⟨v,rfl⟩ r hr small u
    let g := P ∘ x
    have ball : (D.jointCode W 0 0 C H) ⁻¹' jointBall (D.jointCode W 0 0 C H v) r =
        g ⁻¹' Metric.ball (g v) r := by
      ext w
      simp only [jointBall,ComplexSlopeBlocks.jointCode,zero_mul,add_zero,sub_self,norm_zero,zero_pow (by decide : 2≠0),
        zero_add,mem_preimage,mem_setOf_eq,Metric.mem_ball,Real.dist_eq,g,Function.comp_apply,coord]
      rw [←sq_abs]
      exact sq_lt_sq₀ (abs_nonneg _) hr.le
    have out : (D.jointCode W 0 0 C H) ⁻¹' outsidePlane 0 1 (-u) (ε*r) =
        g ⁻¹' {y | ε*r < |y-u|} := by
      ext w; simp [ComplexSlopeBlocks.jointCode,outsidePlane,g,coord,sub_eq_add_neg]
    have bound := est v r hr small 0 1 (-u) (by norm_num) (fun _ => rfl)
    change _ ≤ fourLaw (_ ∩ _) at bound
    rw [ball,out] at bound
    have ms : MeasurableSet {y : ℝ | ε*r < |y-u|} := measurableSet_lt measurable_const (by fun_prop)
    rw [Measure.map_apply yC.measurable measurableSet_ball,
      Measure.map_apply yC.measurable (measurableSet_ball.inter ms)]
    exact bound
  · intro equal
    let m := c*c^l
    have hm : ‖m‖=H := by simp [m,H,norm_mul,norm_pow,equal]
    obtain ⟨ε,ep,est⟩ := D.jointCode_escape nz hc hq h1 W (c*a) m C H hH (Or.inr ⟨hm,equal⟩)
    let g (v : FourAddress) := (x v,P (x v))
    have mg : Measurable g := cx.measurable.prodMk yC.measurable
    have eq : D.jointCode W (c*a) m C H=g := by
      funext v
      exact Prod.ext (by dsimp [ComplexSlopeBlocks.jointCode,g,x,p,t,m]; ring) (coord v).symm
    rw [eq] at est
    have meas : Measurable (fun z : ℂ => (z,complexPastSlope c q U z)) := measurable_id.prodMk mP
    rw [show ω = fourLaw.map x from rfl,Measure.map_map meas cx.measurable,←range_comp]
    refine ⟨ε,ep,H*D.δ,mul_pos hH D.width_pos,?_⟩
    rintro _ ⟨v,rfl⟩ r hr small A B E unit
    have ball : MeasurableSet (jointBall (g v) r) := measurableSet_lt (by fun_prop) measurable_const
    have plane : MeasurableSet (outsidePlane A B E (ε*r)) := measurableSet_lt measurable_const (by fun_prop)
    have nonzero : m≠0 := by intro e; rw [e,norm_zero] at hm; linarith
    change ENNReal.ofReal ε * (fourLaw.map g) (jointBall (g v) r) ≤ (fourLaw.map g) (jointBall (g v) r ∩ outsidePlane A B E (ε*r))
    rw [Measure.map_apply mg ball,Measure.map_apply mg (ball.inter plane)]
    exact est v r hr small A B E unit (fun z => (nonzero z).elim)

end Takagi
