import Takagi.PairedHeights

/-! Explicit lower bounds without an external projection theorem. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- At every full-torus base the stationary height has dimension at least
1/(1+α), where α is the Hölder exponent. -/
theorem full_torus_height_dimension_lower {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (top : orbitGroup b=⊤) :
    let α := -Real.log lam/Real.log b
    ∃ t : ℝ, 1/(1+α)≤t ∧ t≤1 ∧ HeightLowerForLaw b lam (physicalHaar b) t ∧
      ∀ᵐ V ∂(physicalHaar b : Measure PhaseSpace), ∀ᵐ y ∂unitHeightKernel hb hs h1 V,
        Tendsto (fun r : ℝ => Real.log (unitHeightKernel hb hs h1 V (ball y r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t) := by
  intro α
  obtain ⟨t,tp,t1,law,exactH⟩ := physicalHaar_exact_height hb hs h1
  have two := full_torus_two_height_bound hb hs h1 top tp.le law exactH
  have hl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  have ap : 0<α := div_pos (neg_pos.mpr (Real.log_neg hl h1)) (Real.log_pos hb)
  have he : Real.log lam/Real.log b= -α := by simp [α,neg_div]
  rw [he] at two
  exact ⟨t,(div_le_iff₀ (by linarith : 0<1+α)).2 (by nlinarith only [two]),t1,law,exactH⟩

/-- Every prescribed phase at a transcendental base has graph dimension
at least 2/(1+α) on every interval with nonempty interior. -/
theorem transcendental_graph_dimension_lower {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (ht : Transcendental ℤ b) (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    let α := -Real.log lam/Real.log b
    ENNReal.ofReal (2/(1+α)) ≤ dimH (graph b lam p I) := by
  intro α
  have hb0 := zero_lt_one.trans hb
  have hl := (inv_pos.2 hb0).trans hs
  have top := transcendental_orbitGroup_eq_top hb0.ne' ht
  obtain ⟨t,th,_,law,_⟩ := full_torus_height_dimension_lower hb hs h1 top
  have ap : 0<α := div_pos (neg_pos.mpr (Real.log_neg hl h1)) (Real.log_pos hb)
  have a1 : α<1 := by
    apply (div_lt_one (Real.log_pos hb)).2
    have H := Real.log_lt_log (inv_pos.2 hb0) hs
    rw [Real.log_inv] at H
    linarith
  have dp : 0<1+α := by linarith
  have te : 1/(1+α)≤t := th
  have geom : 2/(1+α)≤1+(1+Real.log lam/Real.log b)*t := by
    rw [show Real.log lam/Real.log b= -α by simp [α,neg_div]]
    calc
      2/(1+α)=1+(1+-α)*(1/(1+α)) := by field_simp [dp.ne']; ring
      _≤_ := by gcongr; linarith
  obtain ⟨x,hx⟩ := hi
  obtain ⟨u,v,_,hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  let J := Icc u v
  have hj : (interior J).Nonempty := ⟨x,mem_interior_iff_mem_nhds.mpr hn⟩
  have bd := isBounded_Icc u v
  letI := graphMeasure_probability (b := b) hl.le h1 p hj bd
  have hm := (graphMeasure_self (b := b) hl.le h1 p hj bd).trans_ne one_ne_zero
  have loc := full_torus_lower_local hb hs h1 top ((one_div_pos.2 dp).le.trans te) law p hj bd
  apply le_trans _ (dimH_mono (image_mono hsub) : dimH (graph b lam p J)≤dimH (graph b lam p I))
  apply le_dimH_of_lower_ball_law (μ := graphMeasure b lam p J) _ hm
  intro s _ hs'
  exact loc.mono (fun z hz => upper_mass_of_lower_local _ z hz (hs'.trans_le geom))

/-- The exponential test has an unconditional numerical interval [4/3,3/2]
for every sequence of phases, including identically zero. -/
theorem exp_four_graph_dimension_bounds (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    ENNReal.ofReal (4/3) ≤ dimH (graph (Real.exp 4) (Real.exp (-2)) p I) ∧
      dimH (graph (Real.exp 4) (Real.exp (-2)) p I) ≤ ENNReal.ofReal (3/2) := by
  have hb : 1<Real.exp 4 := Real.one_lt_exp_iff.2 (by norm_num)
  have hs : (Real.exp 4)⁻¹<Real.exp (-2) := by rw [←Real.exp_neg]; exact Real.exp_lt_exp.2 (by norm_num)
  have h1 : Real.exp (-2)<1 := Real.exp_lt_one_iff.2 (by norm_num)
  constructor
  · convert transcendental_graph_dimension_lower hb hs h1 (exp_nat_transcendental (d := 4) (by decide)) p hi using 1
    norm_num [Real.log_exp]
  · convert graph_dim_supercritical_upper hb hs h1 p I using 1
    norm_num [Real.log_exp]

end Takagi
