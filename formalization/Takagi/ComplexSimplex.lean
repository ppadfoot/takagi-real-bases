import Takagi.ComplexSlope

/-! A nondegenerate tetrahedron of continuity points, with four different
slope values, in every disc of the complex contracting plane. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Filter
open scoped Topology

/-- In a complex disc the graph over continuity points escapes any finite
collection of specified continuous graphs. -/
theorem complexSlopeSeries_avoid_graphs {c : ℂ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) {q : ℝ} (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (G : List (ℂ → ℝ)) (hG : ∀ g ∈ G, Continuous g)
    (x : ℂ) {r : ℝ} (hr : 0<r) :
    ∃ z ∈ Metric.ball x r, ((∀ i, z ∉ complexKinkLevel c (U i) i) ∧
      ContinuousAt (complexSlopeSeries c q U) z) ∧
      ∀ g ∈ G, complexSlopeSeries c q U z ≠ g z := by
  let B := complexSlopeSeries c q U
  have reg := complexSlopeSeries_ae_continuousAt nz hq.le h1 U
  induction G generalizing x r with
  | nil =>
    obtain ⟨z,hz,ok⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (Metric.isOpen_ball.measure_pos volume ⟨x,Metric.mem_ball_self hr⟩).ne' (ae_restrict_of_ae ((complexKinkLevel_ae_avoid nz U).and reg))
    exact ⟨z,hz,ok,by simp⟩
  | cons g gs ih =>
    have cg := hG g (by simp)
    obtain ⟨a,ha,ca,off⟩ : ∃ a ∈ Metric.ball x r, ContinuousAt B a ∧ B a ≠ g a := by
      by_contra! same
      apply complexSlopeSeries_no_continuous_representative nz hc irr hq h1 U x hr g cg.continuousOn
      filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae reg] with w hw cw
      exact same w hw cw
    have stay := inter_mem (Metric.isOpen_ball.mem_nhds ha) ((ca.ne_iff_eventually_ne cg.continuousAt).mp off)
    obtain ⟨d,hd,region⟩ := Metric.mem_nhds_iff.mp stay
    obtain ⟨z,hz,cz,others⟩ := ih (fun f hf => hG f (List.mem_cons_of_mem _ hf)) a hd
    exact ⟨z,(region hz).1,cz,fun f hf => (List.mem_cons.mp hf).elim
      (fun e => e ▸ (region hz).2) (others f)⟩

/-- Determinant of the three edge vectors after translating the first
horizontal point to 0 and rotating and scaling the second to 1. -/
def slopeTetrahedron (B : ℂ → ℝ) (a b d e : ℂ) : ℝ :=
  let v := (d-a)/(b-a)
  let w := (e-a)/(b-a)
  v.im*(B e-B a-(B b-B a)*w.re)-w.im*(B d-B a-(B b-B a)*v.re)

private lemma off_axis_disc {x a b : ℂ} {r : ℝ} (ha : a ∈ Metric.ball x r) (diff : b ≠ a) :
    ∃ y : ℂ, ∃ d > 0, Metric.ball y d ⊆ {z ∈ Metric.ball x r | ((z-a)/(b-a)).im ≠ 0} := by
  let f (t : ℝ) := a+((t:ℂ)*Complex.I)*(b-a)
  have cf : Continuous f := by fun_prop
  have ap : ∀ᶠ t : ℝ in 𝓝 0, f t ∈ Metric.ball x r :=
    cf.continuousAt (Metric.isOpen_ball.mem_nhds (by simpa [f] using ha))
  have ok : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ {z ∈ Metric.ball x r | ((z-a)/(b-a)).im ≠ 0} := by
    filter_upwards [ap.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht pos
    exact ⟨ht,by simpa [f,mul_div_cancel_right₀ _ (sub_ne_zero.mpr diff)] using (ne_of_gt pos : t≠0)⟩
  obtain ⟨t,ht⟩ := ok.exists
  have cont : Continuous (fun z : ℂ => ((z-a)/(b-a)).im) := by fun_prop
  have op : IsOpen {z ∈ Metric.ball x r | ((z-a)/(b-a)).im ≠ 0} :=
    Metric.isOpen_ball.inter (isOpen_ne_fun cont continuous_const)
  exact ⟨f t,Metric.mem_nhds_iff.mp (op.mem_nhds ht)⟩

theorem complexSlopeSeries_tetrahedron {c : ℂ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) {q : ℝ} (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (x : ℂ) {r : ℝ} (hr : 0<r) :
    let B := complexSlopeSeries c q U
    ∃ p : Fin 4 → ℂ, (∀ i, p i ∈ Metric.ball x r ∧ (∀ j, p i ∉ complexKinkLevel c (U j) j) ∧
      ContinuousAt B (p i)) ∧
      Function.Injective (B ∘ p) ∧ slopeTetrahedron B (p 0) (p 1) (p 2) (p 3) ≠ 0 := by
  classical
  let B := complexSlopeSeries c q U
  let K (z : ℂ) := fun _ : ℂ => B z
  have avoid := complexSlopeSeries_avoid_graphs nz hc irr hq h1 U
  obtain ⟨a,ha,ca,_⟩ := avoid [] (by simp) x hr
  obtain ⟨b,hb,cb,ob⟩ := avoid [K a] (by simp [K,continuous_const]) x hr
  have ba : B b ≠ B a := ob (K a) (by simp)
  have diff : b ≠ a := fun e => ba (congrArg B e)
  obtain ⟨y,d,hd,within⟩ := off_axis_disc ha diff
  obtain ⟨v,hv,cv,ov⟩ := avoid [K a,K b] (by simp [K,continuous_const]) y hd
  have v0 := (within hv).2
  let Z (z : ℂ) := (z-a)/(b-a)
  let m := (B v-B a-(B b-B a)*(Z v).re)/(Z v).im
  let g (z : ℂ) := B a+(B b-B a)*(Z z).re+m*(Z z).im
  have cg : Continuous g := by dsimp [g,Z]; fun_prop
  obtain ⟨w,hw,cw,ow⟩ := avoid [g,K a,K b,K v] (by simp [K,cg,continuous_const]) x hr
  have va : B v ≠ B a := ov (K a) (by simp)
  have vb : B v ≠ B b := ov (K b) (by simp)
  have wa : B w ≠ B a := ow (K a) (by simp)
  have wb : B w ≠ B b := ow (K b) (by simp)
  have wv : B w ≠ B v := ow (K v) (by simp)
  let p : Fin 4 → ℂ := ![a,b,v,w]
  refine ⟨p,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact ⟨ha,ca⟩
    · exact ⟨hb,cb⟩
    · exact ⟨(within hv).1,cv⟩
    · exact ⟨hw,cw⟩
  · intro i j
    change B (p i)=B (p j) → i=j
    fin_cases i <;> fin_cases j <;> simp [p,ba,va,vb,wa,wb,wv,Ne.symm ba,
      Ne.symm va,Ne.symm vb,Ne.symm wa,Ne.symm wb,Ne.symm wv]
  · change slopeTetrahedron B a b v w ≠ 0
    intro eq
    apply ow g (by simp)
    change B w = B a+(B b-B a)*(Z w).re+((B v-B a-(B b-B a)*(Z v).re)/(Z v).im)*(Z w).im
    change (Z v).im*(B w-B a-(B b-B a)*(Z w).re)-(Z w).im*(B v-B a-(B b-B a)*(Z v).re)=0 at eq
    field_simp [show (Z v).im≠0 from v0]; linear_combination eq

end Takagi
