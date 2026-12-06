import Takagi.HorizontalGridEntropy
import Takagi.JointGridEntropy

/-! The finite-window planar entropies for the Takagi terminal graph.
Entropy is in nats. The horizontal cell at the coarse endpoint costs
uniformly bounded entropy for every translated grid. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- Mean joint entropy under the conditional terminal graph law. -/
def terminalGraphGridEntropy (b lam : ℝ) (μ : ProbabilityMeasure PhaseSpace) (N : ℕ)
    (a c : IntervalSource → ℝ) (r h : ℝ) : ℝ :=
  ∫ z, let s := parentObservation b N z
       graphGridEntropy (parentKernel s) (torusHeight b lam s.1.1) (a z) (c z) r h
    ∂intervalSourceLaw (μ : Measure PhaseSpace)

set_option maxHeartbeats 1200000 in
/-- Uniform cost of retaining the horizontal address. Neither a lower
bound on the terminal interval length nor regularity of its height
distribution is required. -/
theorem terminal_graph_entropy_bounds {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) {a c : IntervalSource → ℝ} (ma : Measurable a)
    (mc : Measurable c) {r h : ℝ} (hr : 0<r) (hh : 0<h) (hsmall : h≤1) :
    let G := terminalGraphGridEntropy b lam μ N a c r h
    let V := terminalHeightGridEntropy hb hs h1 μ N c h
    (0≤G-V ∧ G-V≤r⁻¹+2) ∧
    (∫ z, scalarGridEntropy (parentKernel (parentObservation b N z)) (a z) r
      ∂intervalSourceLaw (μ : Measure PhaseSpace)) ≤ G := by
  intro G V
  let s := parentObservation b (N : ℤ)
  have ms : Measurable s := measurable_parentObservation b N
  let P := intervalSourceLaw (μ : Measure PhaseSpace)
  let κ := parentHeightKernel hb hs h1
  let F (z : IntervalSource) := torusHeight b lam (s z).1.1
  let joint z := graphGridEntropy (parentKernel (s z)) (F z) (a z) (c z) r h
  let vertical z := scalarGridEntropy (κ (s z)) (c z) h
  have mv : Measurable vertical := measurable_scalarGridEntropy (κ.comap s ms) mc _
  have mg : Measurable joint := by
    let label (p : IntervalSource × ℝ) := (scalarGridIndex (a p.1) r p.2,scalarGridIndex (c p.1) h (F p.1 p.2))
    have mF : Measurable (fun p : IntervalSource × ℝ => F p.1 p.2) :=
      measurable_height_state (fun z => (s z).1.1) ms.fst.fst hb hs h1
    have ml : Measurable label :=
      (Int.measurable_floor.comp ((measurable_snd.sub (ma.comp measurable_fst)).div_const r)).prodMk
      (Int.measurable_floor.comp ((mF.sub (mc.comp measurable_fst)).div_const h))
    have M := measurable_observationEntropy (parentKernel.comap s ms) (f := label) ml
    simpa only [Kernel.comap_apply, joint, graphGridEntropy, label] using M
  obtain ⟨R,Rp,H⟩ := torus_unit_bound hb hs h1
  have bounded z : ∀ᵐ x ∂parentKernel (s z), F z x∈Icc (-R) R :=
    (parent_input_unit _).mono fun x hx => abs_le.1 (H _ x hx)
  have gap z : 0≤joint z-vertical z ∧ joint z-vertical z≤r⁻¹+2 :=
    graph_grid_entropy_cost _ (measurable_fixed_height hb hs h1 _) (parent_input_unit _) (bounded z) _ _ hr hh
  have cap z : 0≤vertical z ∧ vertical z≤ -Real.log h + (2*R+5) := by
    have supp : ∀ᵐ y ∂κ (s z), y∈Icc (-R) R :=
      (ae_map_iff (measurable_fixed_height hb hs h1 _).aemeasurable measurableSet_Icc).2 (bounded z)
    exact scalarGridEntropy_bounds (κ (s z)) Rp.le supp (c z) hh hsmall
  have iv : Integrable vertical P := (integrable_const (-Real.log h+(2*R+5))).mono' mv.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg (cap z).1] using (cap z).2)
  have idiff : Integrable (joint-vertical) P := (integrable_const (r⁻¹+2)).mono' (mg.sub mv).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg (gap z).1] using (gap z).2)
  have ij : Integrable joint P := by simpa using idiff.add iv
  constructor
  · change 0 ≤ (∫ z, joint z ∂P) - (∫ z, vertical z ∂P) ∧ (∫ z, joint z ∂P) - (∫ z, vertical z ∂P) ≤ r⁻¹+2
    rw [←integral_sub ij iv]
    refine ⟨integral_nonneg (fun z => (gap z).1),?_⟩
    simpa using integral_mono idiff (integrable_const (r⁻¹+2)) (fun z => (gap z).2)
  · let input (z : IntervalSource) := scalarGridEntropy (parentKernel (s z)) (a z) r
    have low z : input z ≤ joint z := (graph_grid_entropy_bounds _ (measurable_fixed_height hb hs h1 _)
      (parent_input_unit _) (bounded z) _ _ hr hh).2
    have nn z : 0 ≤ input z := integral_nonneg fun x => neg_nonneg.2 (Real.log_nonpos measureReal_nonneg
      ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one))
    have mi : Measurable input := measurable_scalarGridEntropy (parentKernel.comap s ms) ma _
    have ii : Integrable input P := ij.mono mi.aestronglyMeasurable (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (nn z),abs_of_nonneg ((nn z).trans (low z))] using low z)
    exact integral_mono ii ij low

theorem terminal_graph_entropy_cost {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) {a c : IntervalSource → ℝ} (ma : Measurable a)
    (mc : Measurable c) {r h : ℝ} (hr : 0<r) (hh : 0<h) (hsmall : h≤1) :
    let G := terminalGraphGridEntropy b lam μ N a c r h
    let V := terminalHeightGridEntropy hb hs h1 μ N c h
    0≤G-V ∧ G-V≤r⁻¹+2 :=
  (terminal_graph_entropy_bounds hb hs h1 μ N ma mc hr hh hsmall).1

theorem matched_grid_meshes {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (n : ℕ) :
    let N := ⌊(Real.log 2/Real.log b)*n⌋₊
    ( ((2:ℝ)⁻¹)^n * b^N )⁻¹ ≤ b ∧ ((2:ℝ)⁻¹)^n/lam^N ≤ 1 ∧ ((2:ℝ)⁻¹)^n*b^N ≤ 1 := by
  intro N
  have bp := zero_lt_one.trans hb
  have bl := Real.log_pos hb
  have lp := (inv_pos.mpr bp).trans hs
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have f₁ : (N:ℝ) ≤ (Real.log 2/Real.log b)*n :=
    Nat.floor_le (mul_nonneg (div_nonneg hl.le bl.le) (Nat.cast_nonneg _))
  have f₂ : (Real.log 2/Real.log b)*n < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have round₁ := mul_le_mul_of_nonneg_right f₁ bl.le
  have round₂ := mul_le_mul_of_nonneg_right f₂.le bl.le
  have cancel : (Real.log 2/Real.log b)*(n:ℝ)*Real.log b=(n:ℝ)*Real.log 2 := by field_simp; ring
  rw [cancel] at round₁ round₂
  have lo : b^N ≤ (2:ℝ)^n := (Real.log_le_log_iff (pow_pos bp _) (by positivity)).1 (by simpa only [Real.log_pow] using round₁)
  have hi : (2:ℝ)^n ≤ b^N*b := by
    apply (Real.log_le_log_iff (by positivity) (mul_pos (pow_pos bp _) bp)).1
    rw [Real.log_mul (pow_pos bp _).ne' bp.ne',Real.log_pow,Real.log_pow]; linarith
  constructor
  · rw [inv_pow,mul_inv_rev,inv_inv,←div_eq_inv_mul,div_le_iff₀ (pow_pos bp _)]; linarith
  constructor
  · apply (div_le_one (pow_pos lp _)).2
    exact (by simpa only [inv_pow,one_div] using one_div_le_one_div_of_le (pow_pos bp _) lo :
      ((2:ℝ)⁻¹)^n ≤ (b⁻¹)^N) |>.trans (pow_le_pow_left₀ (inv_pos.mpr bp).le hs.le _)
  · rw [inv_pow,←div_eq_inv_mul]; exact (div_le_one (by positivity)).2 lo

/-- The normalized growth of the mean joint endpoint entropy is
eventually at least t minus any given epsilon. Both coordinates of
each grid may have their own measurable path-dependent translation. -/
theorem takagi_planar_window_entropy_lower {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam μ t ∧
    ∀ v : ℝ, 1<v → ∀ A C B D : ℕ → IntervalSource → ℝ,
      (∀ n, Measurable (A n)) → (∀ n, Measurable (C n)) →
      (∀ n, Measurable (B n)) → (∀ n, Measurable (D n)) →
      let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
      let L (n : ℕ) := ⌊v*n⌋₊
      let G (j n : ℕ) a c := terminalGraphGridEntropy b lam μ (N n) a c
        (((2:ℝ)⁻¹)^j*b^(N n)) (((2:ℝ)⁻¹)^j/lam^(N n))
      ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
        t-ε ≤ (G (L n) n (B n) (D n) - G n n (A n) (C n))/(((L n:ℝ)-n)*Real.log 2) := by
  obtain ⟨t,tp,t1,law,lim⟩ := takagi_vertical_window_entropy hb hs h1 μ hμ erg
  refine ⟨t,tp,t1,law,?_⟩
  intro v hv A C B D mA mC mB mD N L G ε hε
  let E (j n : ℕ) a := terminalHeightGridEntropy hb hs h1 μ (N n) a (((2:ℝ)⁻¹)^j/lam^(N n))
  let W (n : ℕ) := ((L n:ℝ)-n)*Real.log 2
  have Wbig : Tendsto W atTop atTop := by
    have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
    have growth : Tendsto (fun n : ℕ => ((v-1)*(n:ℝ)+(-1))*Real.log 2) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-1) ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.2 hv))).atTop_mul_const hl
    apply tendsto_atTop_mono _ growth
    intro n; apply mul_le_mul_of_nonneg_right _ hl.le; dsimp [L]; linarith [Nat.lt_floor_add_one (v*(n:ℝ))]
  have vert : Tendsto (fun n : ℕ => (E (L n) n (D n)-E n n (C n))/W n) atTop (𝓝 t) :=
    lim v hv C D mC mD
  have hlim := vert.sub (Wbig.const_div_atTop (b+2))
  rw [sub_zero] at hlim
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  filter_upwards [hlim.eventually_const_lt (show t-ε<t by linarith),Wbig.eventually_gt_atTop 0] with n he hw
  have matchN := matched_grid_meshes hb hs n
  have nl : n≤L n := Nat.le_floor (by simpa using mul_le_mul_of_nonneg_right hv.le (Nat.cast_nonneg (α := ℝ) n))
  have fineh : ((2:ℝ)⁻¹)^(L n)/lam^(N n)≤1 :=
    (div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) nl) (pow_pos lp _).le).trans matchN.2.1
  have hc := (terminal_graph_entropy_cost hb hs h1 μ (N n) (mA n) (mC n)
    (mul_pos (pow_pos (by norm_num : (0:ℝ)<2⁻¹) _) (pow_pos bp _)) (div_pos (pow_pos (by norm_num) _) (pow_pos lp _)) matchN.2.1).2.trans
      (add_le_add_right matchN.1 2)
  have hf := (terminal_graph_entropy_cost hb hs h1 μ (N n) (mB n) (mD n) (r := ((2:ℝ)⁻¹)^(L n)*b^(N n))
    (mul_pos (pow_pos (by norm_num : (0:ℝ)<2⁻¹) _) (pow_pos bp _)) (div_pos (pow_pos (by norm_num) _) (pow_pos lp _)) fineh).1
  change G n n (A n) (C n)-E n n (C n) ≤ b+2 at hc
  change 0 ≤ G (L n) n (B n) (D n)-E (L n) n (D n) at hf
  apply he.le.trans
  change _/W n-(b+2)/W n≤_/W n
  rw [←sub_div]; apply div_le_div_of_nonneg_right _ hw.le; linarith

end Takagi
