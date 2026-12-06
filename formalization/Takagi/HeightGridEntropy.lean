import Takagi.ScalarGridEntropy
import Takagi.PhaseHeightDimension

/-! The vertical entropy contribution in the projection window. The
terminal time, both observation depths and the translation of each
endpoint grid may vary with the window. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

private theorem measurable_clipped_kernel {S : Type*} [MeasurableSpace S]
    (κ : Kernel S ℝ) [IsMarkovKernel κ] (r : ℝ) :
    Measurable (fun p : S × ℝ => clippedBallInfo (κ p.1) r p.2) := by
  let K : Kernel (S × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  have B : MeasurableSet {v : (S × ℝ) × ℝ | dist v.2 v.1.2 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
  have m : Measurable (fun p : S × ℝ => κ p.1 (ball p.2 r)) :=
    Kernel.measurable_kernel_prodMk_left (κ := K) B
  exact measurable_const.min (Real.measurable_log.comp m.ennreal_toReal).neg

theorem mean_clipped_rate {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (P : Measure X) [IsProbabilityMeasure P] (κ : Kernel S ℝ) [IsMarkovKernel κ]
    {s : X → S} {Y : X → ℝ} (ms : Measurable s) (mY : Measurable Y)
    (joint : P.map (fun x => (s x,Y x)) = P.map s ⊗ₘ κ)
    {r : ℕ → ℝ} (hr : ∀ n, 0<r n ∧ r n≤1) (tiny : Tendsto r atTop (𝓝 0)) {t : ℝ} (t1 : t ≤ 1)
    (rate : ∀ᵐ x ∂P, Tendsto (fun r : ℝ => Real.log (κ (s x) (ball (Y x) r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 t)) :
    let C n (x : X) := ∫ y, clippedBallInfo (κ (s x)) (r n) y ∂κ (s x)
    Tendsto (fun n : ℕ => (∫ x, C n x ∂P)/(-Real.log (r n))) atTop (𝓝 t) := by
  intro C
  let g (n : ℕ) (p : S × ℝ) := clippedBallInfo (κ p.1) (r n) p.2
  have mg n : Measurable (g n) := measurable_clipped_kernel κ _
  have bounds n (p : S × ℝ) : 0≤g n p ∧ g n p ≤ -Real.log (r n) := clippedBallInfo_bounds _ (hr n).1 (hr n).2 _
  have mm := ms.prodMk mY
  let I (n : ℕ) (x : X) := g n (s x,Y x)/(-Real.log (r n))
  have small : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tiny,Eventually.of_forall fun n => (hr n).1⟩
  have lim : ∀ᵐ x ∂P, Tendsto (fun n => I n x) atTop (𝓝 t) := by
    filter_upwards [rate] with x hx
    have H := (tendsto_const_nhds (x := (1:ℝ))).min (hx.comp small)
    rw [min_eq_right t1] at H
    apply H.congr'
    filter_upwards [tiny.eventually_lt_const zero_lt_one] with n hn
    have lp := Real.log_neg (hr n).1 hn
    change min 1 (_/Real.log (r n)) = min (-Real.log (r n)) _ / (-Real.log (r n))
    rw [←min_div_div_right (neg_nonneg.2 lp.le),div_self (neg_ne_zero.2 lp.ne),neg_div_neg_eq]
    rfl
  have bnd n : ∀ᵐ x ∂P, ‖I n x‖≤1 := by
    apply Eventually.of_forall; intro x
    have h := bounds n (s x,Y x)
    have hl := neg_nonneg.2 (Real.log_nonpos (hr n).1.le (hr n).2)
    change ‖g n (s x,Y x)/(-Real.log (r n))‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg h.1 hl)]
    rcases eq_or_lt_of_le hl with e | positive
    · simp [←e]
    · exact (div_le_one positive).2 h.2
  have seq := tendsto_integral_of_dominated_convergence (fun _ : X => (1:ℝ))
    (fun n => (((mg n).comp mm).div_const _).aestronglyMeasurable) (integrable_const _) bnd lim
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at seq
  apply seq.congr; intro n
  let M := P.map s
  letI : IsProbabilityMeasure M := isProbabilityMeasure_map ms.aemeasurable
  have ig : Integrable (g n) (M ⊗ₘ κ) := (integrable_const (-Real.log (r n))).mono' (mg n).aestronglyMeasurable
    (Eventually.of_forall (fun p => by simpa [Real.norm_eq_abs,abs_of_nonneg (bounds n p).1] using (bounds n p).2))
  let h (z : S) := ∫ y, g n (z,y) ∂κ z
  have mh : Measurable h := (mg n).stronglyMeasurable.integral_kernel_prod_right'.measurable
  change (∫ x, g n (s x,Y x)/(-Real.log (r n)) ∂P) = _
  rw [integral_div]
  congr 1
  calc
    _ = ∫ p, g n p ∂P.map (fun x => (s x,Y x)) := (integral_map mm.aemeasurable (mg n).aestronglyMeasurable).symm
    _ = ∫ z, h z ∂M := by rw [joint]; exact Measure.integral_compProd ig
    _ = _ := integral_map ms.aemeasurable mh.aestronglyMeasurable

theorem moving_grid_rate {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (P : Measure X) [IsProbabilityMeasure P] (κ : Kernel S ℝ) [IsMarkovKernel κ]
    {s : X → S} (ms : Measurable s) {R : ℝ} (hR : 0≤R) (supp : ∀ v, ∀ᵐ y ∂κ v, y∈Icc (-R) R)
    {r : ℕ → ℝ} (hr : ∀ n, 0<r n ∧ r n≤1) (tiny : Tendsto r atTop (𝓝 0)) {L : ℝ}
    (mean : Tendsto (fun n : ℕ => (∫ x, ∫ y, clippedBallInfo (κ (s x)) (r n) y ∂κ (s x) ∂P)/(-Real.log (r n)))
      atTop (𝓝 L)) (T : ℕ → X → X) (pres : ∀ n, MeasurePreserving (T n) P P)
    (a : ℕ → X → ℝ) (ma : ∀ n, Measurable (a n)) :
    Tendsto (fun n : ℕ => (∫ x, scalarGridEntropy (κ (s (T n x))) (a n x) (r n) ∂P)/(-Real.log (r n))) atTop (𝓝 L) := by
  let C n (x : X) := ∫ y, clippedBallInfo (κ (s x)) (r n) y ∂κ (s x)
  have mC n : Measurable (C n) :=
    (measurable_clipped_kernel κ _).stronglyMeasurable.integral_kernel_prod_right'.measurable.comp ms
  let bound := 2*R+5
  let E n (x : X) := scalarGridEntropy (κ (s (T n x))) (a n x) (r n)
  have mE n : Measurable (E n) :=
    measurable_scalarGridEntropy (κ.comap (s ∘ T n) (ms.comp (pres n).measurable)) (ma n) _
  have both n x : 0 ≤ E n x-C n (T n x) ∧ E n x-C n (T n x)≤bound :=
    translated_grid_entropy_error _ hR (supp _) _ (hr n).1 (hr n).2
  have cap n x : 0≤C n x ∧ C n x≤ -Real.log (r n) := by
    have h y := clippedBallInfo_bounds (κ (s x)) (hr n).1 (hr n).2 y
    refine ⟨integral_nonneg (fun y => (h y).1),?_⟩
    simpa using integral_mono (clippedBallInfo_integrable _ (hr n).1 (hr n).2)
      (integrable_const (-Real.log (r n))) (fun y => (h y).2)
  have intC n : Integrable (C n) P := (integrable_const (-Real.log (r n))).mono' (mC n).aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (cap n x).1] using (cap n x).2))
  have err n : 0≤ (∫ x, E n x ∂P)-(∫ x, C n x ∂P) ∧
      (∫ x, E n x ∂P)-(∫ x, C n x ∂P) ≤ bound := by
    let V := fun x => C n (T n x)
    have mv : Measurable V := (mC _).comp (pres n).measurable
    have iv : Integrable V P := ((pres n).integrable_comp (mC _).aestronglyMeasurable).2 (intC _)
    have ecap (x : X) : 0≤E n x ∧ E n x ≤ -Real.log (r n)+bound := by
      have h := both n x; have c := cap n (T n x); constructor <;> linarith [h.1,h.2,c.1,c.2]
    have ie : Integrable (E n) P := (integrable_const (-Real.log (r n)+bound)).mono' (mE n).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (ecap x).1] using (ecap x).2)
    have eq : (∫ x, V x ∂P) = ∫ x, C n x ∂P := by
      change (∫ x, C n (T n x) ∂P) = _
      rw [←integral_map (pres n).measurable.aemeasurable (mC _).aestronglyMeasurable,(pres n).map_eq]
    rw [←eq,←integral_sub ie iv]
    exact ⟨integral_nonneg (fun x => (both n x).1),by simpa using integral_mono (ie.sub iv) (integrable_const bound) (fun x => (both n x).2)⟩
  have small : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tiny,Eventually.of_forall fun n => (hr n).1⟩
  have large : Tendsto (fun n => -Real.log (r n)) atTop atTop := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp small)
  have hi := mean.add (large.const_div_atTop bound)
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le mean hi
  · intro n; exact div_le_div_of_nonneg_right (by linarith [(err n).1]) (neg_nonneg.2 (Real.log_nonpos (hr n).1.le (hr n).2))
  · intro n; change _ ≤ _/(-Real.log (r n))+bound/(-Real.log (r n)); rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith [(err n).2]) (neg_nonneg.2 (Real.log_nonpos (hr n).1.le (hr n).2))

theorem parent_at_iterate (b : ℝ) (N : ℕ) (j : ℤ) (x : IntervalSource) :
    parentObservation b j (intervalShift^[N] x) = parentObservation b (j+N) x := by
  induction N generalizing j with
  | zero => simp
  | succ N ih => rw [Function.iterate_succ_apply',parentObservation_shift,ih]; push_cast; ring_nf

private theorem parent_height_bounded {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ R : ℝ, 0≤R ∧ ∀ s, ∀ᵐ y ∂parentHeightKernel hb hs h1 s, y∈Icc (-R) R := by
  obtain ⟨R,Rp,H⟩ := torus_unit_bound hb hs h1
  refine ⟨R,Rp.le,fun s => ?_⟩
  let f := torusHeight b lam s.1.1
  change ∀ᵐ y ∂(parentKernel s).map f, y∈Icc (-R) R
  apply (ae_map_iff (measurable_fixed_height hb hs h1 _).aemeasurable measurableSet_Icc).2
  change ∀ᵐ x ∂(ENNReal.ofReal (s.2.val.2-s.2.val.1))⁻¹ • volume.restrict (Icc s.2.val.1 s.2.val.2), f x ∈ Icc (-R) R
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
  exact abs_le.1 (H _ x ⟨s.2.property.1.trans hx.1,hx.2.trans s.2.property.2.2⟩)

/-- Mean grid entropy of the conditional Takagi height at the terminal
state of the length-N prefix. The grid origin may depend on the sample. -/
def terminalHeightGridEntropy {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) (a : IntervalSource → ℝ) (r : ℝ) : ℝ :=
  ∫ x, scalarGridEntropy (parentHeightKernel hb hs h1 (parentObservation b N x)) (a x) r
    ∂intervalSourceLaw (μ : Measure PhaseSpace)

theorem terminal_height_entropy_bound {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ B : ℝ, ∀ (μ : ProbabilityMeasure PhaseSpace) (N : ℕ) {a : IntervalSource → ℝ}, Measurable a →
      ∀ {r : ℝ}, 0<r → r≤1 → terminalHeightGridEntropy hb hs h1 μ N a r ≤ -Real.log r+B := by
  obtain ⟨R,Rp,H⟩ := parent_height_bounded hb hs h1
  refine ⟨2*R+5,?_⟩
  intro μ N a ma r hr hsmall
  let s := parentObservation b (N : ℤ)
  let κ := parentHeightKernel hb hs h1
  let V z := scalarGridEntropy (κ (s z)) (a z) r
  have mv : Measurable V := measurable_scalarGridEntropy (κ.comap s (measurable_parentObservation b N)) ma r
  have cap z := scalarGridEntropy_bounds (κ (s z)) Rp (H _) (a z) hr hsmall
  have iv : Integrable V (intervalSourceLaw (μ : Measure PhaseSpace)) :=
    (integrable_const (-Real.log r+(2*R+5))).mono' mv.aestronglyMeasurable (Eventually.of_forall fun z => by
      simpa only [V,Real.norm_eq_abs,abs_of_nonneg (cap z).1] using (cap z).2)
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using integral_mono iv
    (integrable_const (-Real.log r+(2*R+5))) (fun z => (cap z).2)

/-- The actual terminal height entropies have slope t at arbitrary meshes
tending to zero. A single t works for all deterministic prefix lengths,
all meshes, and every measurable choice of the grid origin at each depth. -/
theorem ergodic_phase_terminal_entropy {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam μ t ∧
      ∀ (N : ℕ → ℕ) (a : ℕ → IntervalSource → ℝ), (∀ n, Measurable (a n)) →
      ∀ r : ℕ → ℝ, (∀ n, 0<r n) → Tendsto r atTop (𝓝 0) →
      Tendsto (fun n => terminalHeightGridEntropy hb hs h1 μ (N n) (a n) (r n)/(-Real.log (r n))) atTop (𝓝 t) := by
  obtain ⟨t,tp,t1,law,rate⟩ := ergodic_phase_height_lower hb hs h1 μ hμ erg
  obtain ⟨R,hR,supp⟩ := parent_height_bounded hb hs h1
  refine ⟨t,tp,t1,law,?_⟩
  intro N a ma r rp tiny
  let q n := min (r n) 1
  have hq n : 0<q n ∧ q n≤1 := ⟨lt_min (rp n) zero_lt_one,min_le_right ..⟩
  have eq : ∀ᶠ n in atTop, q n=r n := (tiny.eventually_lt_const zero_lt_one).mono fun _ hn => min_eq_left hn.le
  have lim : Tendsto q atTop (𝓝 0) := tiny.congr' (eq.mono fun _ h => h.symm)
  let P := intervalSourceLaw (μ : Measure PhaseSpace)
  let κ := parentHeightKernel hb hs h1
  have ms := measurable_parentObservation b 0
  have mean := mean_clipped_rate P κ ms (measurable_sampledHeight hb hs h1) (parentHeight_joint hb hs h1 μ hμ) hq lim t1 rate
  have pres := (intervalShift_ergodic erg).toMeasurePreserving
  have H := moving_grid_rate P κ ms hR supp hq lim mean (fun n => intervalShift^[N n])
    (fun n => pres.iterate _) a ma
  apply H.congr'; filter_upwards [eq] with n he
  simp only [terminalHeightGridEntropy,κ,P,parent_at_iterate,zero_add,he]

private theorem floor_mul_rate {c : ℝ} (hc : 0≤c) :
    Tendsto (fun n : ℕ => (⌊c*n⌋₊:ℝ)/n) atTop (𝓝 c) := by
  have low := tendsto_const_nhds (x := c) |>.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have h := Nat.lt_floor_add_one (c*n)
    change c-1/(n:ℝ) ≤ _
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hp]; linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast hn)).2 (Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg _)))

private theorem small_mesh_of_rate {r : ℕ → ℝ} (pos : ∀ n, 0<r n) {c : ℝ} (hc : 0<c)
    (rate : Tendsto (fun n : ℕ => -Real.log (r n)/n) atTop (𝓝 c)) : Tendsto r atTop (𝓝 0) := by
  have deep : Tendsto (fun n => -Real.log (r n)) atTop atTop := by
    apply (rate.pos_mul_atTop hc tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  have H := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp deep)
  exact H.congr (fun n => by simp [Function.comp_def,Real.exp_log (pos n)])

/-- Vertical contribution to the unequal-scale entropy window of Section 3.
Here K=n, L=floor(v n) and N=floor(n log(2)/log(b)). The child meshes
are exactly the parent dyadic widths divided by λ^N. -/
theorem takagi_vertical_window_entropy {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam μ t ∧
      ∀ v : ℝ, 1<v → ∀ a f : ℕ → IntervalSource → ℝ, (∀ n, Measurable (a n)) → (∀ n, Measurable (f n)) →
      let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
      let L (n : ℕ) := ⌊v*n⌋₊
      let E := terminalHeightGridEntropy hb hs h1 μ
      Tendsto (fun n : ℕ =>
        (E (N n) (f n) (((2:ℝ)⁻¹)^(L n)/lam^(N n)) -
          E (N n) (a n) (((2:ℝ)⁻¹)^n/lam^(N n))) /
          ((((L n:ℕ):ℝ)-n)*Real.log 2)) atTop (𝓝 t) := by
  obtain ⟨t,tp,t1,law,rate⟩ := ergodic_phase_terminal_entropy hb hs h1 μ hμ erg
  refine ⟨t,tp,t1,law,?_⟩
  intro v hv a f ma mf N L E
  let h := Real.log 2
  let c := h/Real.log b
  let B := h+c*Real.log lam
  have hpos : 0<h := Real.log_pos (by norm_num)
  have bp := Real.log_pos hb
  have lp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  have cp : 0<c := div_pos hpos bp
  have Bp : 0<B := by
    have less := Real.log_lt_log (inv_pos.mpr (zero_lt_one.trans hb)) hs
    rw [Real.log_inv] at less
    dsimp [B,c]
    field_simp [bp.ne']; nlinarith [mul_pos hpos (show 0<Real.log b+Real.log lam by linarith)]
  have nlim : Tendsto (fun n : ℕ => (N n:ℝ)/n) atTop (𝓝 c) := floor_mul_rate cp.le
  have llim : Tendsto (fun n : ℕ => (L n:ℝ)/n) atTop (𝓝 v) := floor_mul_rate (zero_lt_one.trans hv).le
  let r (j n : ℕ) := ((2:ℝ)⁻¹)^j / lam^(N n)
  have pos j n : 0<r j n := div_pos (pow_pos (by norm_num) _) (pow_pos lp _)
  have width j n : -Real.log (r j n) = j*h+(N n:ℝ)*Real.log lam := by
    dsimp [r,h]; rw [Real.log_div (by positivity) (pow_pos lp _).ne',Real.log_pow,Real.log_pow,Real.log_inv]; ring
  have unit : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun n hn => (div_self (show (n:ℝ)≠0 by exact_mod_cast hn.ne')).symm)
  have scaled (J : ℕ → ℕ) {u : ℝ} (H : Tendsto (fun n : ℕ => (J n:ℝ)/n) atTop (𝓝 u)) :
      Tendsto (fun n : ℕ => -Real.log (r (J n) n)/n) atTop (𝓝 (u*h+c*Real.log lam)) := by
    apply ((H.mul_const h).add (nlim.mul_const (Real.log lam))).congr
    intro n; change _ + _ = _; rw [width]; ring
  have low : Tendsto (fun n : ℕ => -Real.log (r n n)/n) atTop (𝓝 B) := by simpa [B] using scaled id unit
  let F := v*h+c*Real.log lam
  have fine : Tendsto (fun n : ℕ => -Real.log (r (L n) n)/n) atTop (𝓝 F) := scaled L llim
  have W : 0<F-B := by dsimp [F,B]; nlinarith [mul_pos (sub_pos.2 hv) hpos]
  have Fp : 0<F := by linarith
  have endpoint (J : ℕ → ℕ) (A : ℕ → IntervalSource → ℝ) (mA : ∀ n, Measurable (A n))
      {d : ℝ} (dp : 0<d) (H : Tendsto (fun n : ℕ => -Real.log (r (J n) n)/n) atTop (𝓝 d)) :
      Tendsto (fun n : ℕ => E (N n) (A n) (r (J n) n)/n) atTop (𝓝 (t*d)) := by
    have tiny := small_mesh_of_rate (fun n => pos (J n) n) dp H
    have H' := rate N A mA _ (fun n => pos (J n) n) tiny
    apply (H'.mul H).congr'
    filter_upwards [tiny.eventually_lt_const zero_lt_one] with n hn
    field_simp [show Real.log (r (J n) n)≠0 from (Real.log_neg (pos ..) hn).ne] ; rfl
  have den := fine.sub low
  have num := (endpoint L f mf Fp fine).sub (endpoint id a ma Bp low)
  have ans := num.div den W.ne'
  rw [show (t*F-t*B)/(F-B)=t by field_simp [W.ne']; ring] at ans
  apply ans.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (_/(n:ℝ)-_/(n:ℝ))/(_/(n:ℝ)-_/(n:ℝ))=_
  rw [←sub_div,←sub_div,div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (n:ℝ)≠0),width,width]
  congr 1; ring

end Takagi
