import Takagi.HeightBranch
import Takagi.IntervalBranch
import Takagi.ScalarRate

/-! Equations (B), (E) and (H) on the same stationary interval process.
The hypotheses describe the horizontal conditional intervals and the
phase update. The distribution and entropy of the vertical observable
are conclusions. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ProbabilityTheory Topology

private theorem torus_unit_bound {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ B : ℝ, 0<B ∧ ∀ (V : PhaseSpace) (u : ℝ), u ∈ Icc 0 1 → |torusHeight b lam V u| ≤ B := by
  obtain ⟨B,hB,H⟩ := tent_height_unit_bound hb hs h1
  refine ⟨B,hB,fun V u hu => ?_⟩
  have lift (j : ℤ) := QuotientAddGroup.mk_surjective (V j)
  choose W hw using lift
  rw [←show (fun j => (W j : PhaseCircle))=V from funext hw,torusHeight_of_real]
  exact H W u (by rw [abs_of_nonneg hu.1]; exact hu.2)

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]

/-- Input data for the stationary interval coding. The state s includes
the current branch label for sampling. The parent phase, interval, and
parent kernel are constant across its labels in the paper's model. -/
structure StationaryIntervalCoding (μ : Measure X) (T : X → X) (m : Measure S)
    (ρ ν : Kernel S ℝ) (s : X → S) (y : X → ℝ) (V : S → PhaseSpace) (b : ℝ) where
  ms : Measurable s
  my : Measurable y
  mV : Measurable V
  joint : μ.map (fun x => (s x,y x))=m ⊗ₘ ρ
  dominated : ∀ a, ρ a≤ν a
  left : S → ℝ
  right : S → ℝ
  mleft : Measurable left
  mright : Measurable right
  endpoints : ∀ a, 0≤left a ∧ left a<right a ∧ right a≤1
  parent : ∀ a, ν a=(ENNReal.ofReal (right a-left a))⁻¹ • volume.restrict (Icc (left a) (right a))
  offset : S → ℝ
  next : ∀ᵐ x ∂μ, V (s (T x))=phaseShift (V (s x))+translationOrbit b (offset (s x)) ∧ y (T x)=b*y x-offset (s x)
  cell : ∀ᵐ x ∂μ, ρ (s x)=(ENNReal.ofReal (right (s x)-left (s x)))⁻¹ • volume.restrict
    (Icc ((left (s (T x))+offset (s x))/b) ((right (s (T x))+offset (s x))/b))

set_option maxHeartbeats 850000 in
/-- The conditional height has a common local dimension t between zero
and one. Its posterior branch entropy is log b + t log λ and is strictly
positive throughout the supercritical range. -/
theorem stationary_takagi_height_entropy {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (erg : Ergodic T μ)
    (m : Measure S) [IsFiniteMeasure m] (ρ ν : Kernel S ℝ) [IsFiniteKernel ρ] [IsMarkovKernel ν]
    (s : X → S) (y : X → ℝ) (V : S → PhaseSpace) {b lam : ℝ}
    (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (code : StationaryIntervalCoding μ T m ρ ν s y V b) :
    let F := fun z : S × ℝ => torusHeight b lam (V z.1) z.2
    let H := measurable_height_state V code.mV hb hs h1
    let η := observableKernel ν F H
    let κ := observableKernel ρ F H
    let Z := fun x => F (s x,y x)
    ∃ R t : ℝ, 0<R ∧ 0≤t ∧ t≤1 ∧
      (∫ x, -Real.log (ρ (s x) univ).toReal ∂μ)=Real.log b ∧
      (∫ x, limitingInfo κ η s Z (fun n => R*lam^n) x ∂μ)=Real.log b+t*Real.log lam ∧
      0<Real.log b+t*Real.log lam ∧ ∀ᵐ x ∂μ,
        Tendsto (fun u : ℝ => Real.log (η (s x) (ball (Z x) u)).toReal/Real.log u) (𝓝[>] 0) (𝓝 t) := by
  intro F H η κ Z
  let L (a : S) := code.right a-code.left a
  have lp (a : S) : 0<L a := sub_pos.2 (code.endpoints a).2.1
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  have logpos : 0 < -Real.log lam := neg_pos.2 (Real.log_neg l0 h1)
  have both : ∀ᵐ x ∂μ, (ρ (s x) univ).toReal=L (s (T x))/(b*L (s x)) ∧
      ρ (s x)=ρ (s x) univ • (ν (s (T x))).map (fun z => (z+code.offset (s x))/b) := by
    filter_upwards [code.cell] with x cell
    rw [cell,code.parent (s (T x))]
    exact affine_interval_branch b0 (lp _) (code.endpoints _).2.1 _
  have mj := observableKernel_joint μ m ρ s y code.ms code.my code.joint F H
  have mz : Measurable Z := H.comp (code.ms.prodMk code.my)
  have dom := observableKernel_mono ρ ν code.dominated F H
  have step := takagi_height_similarity_branch T s y V code.mV code.offset ρ ν hb hs h1 code.next (both.mono fun _ h => h.2)
  have supported (a : S) : ∀ᵐ z ∂ν a, z ∈ Icc (0:ℝ) 1 := by
    rw [code.parent]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc |>.mono (fun z hz =>
      ⟨(code.endpoints a).1.trans hz.1,hz.2.trans (code.endpoints a).2.2⟩)) _
  have typical : ∀ᵐ x ∂μ, y x ∈ Icc (0:ℝ) 1 := by
    have mset : MeasurableSet {z : S × ℝ | z.2 ∈ Icc 0 1} := measurable_snd measurableSet_Icc
    have aej := Measure.ae_compProd_of_ae_ae (μ := m) mset (Eventually.of_forall
      (fun a => (Measure.absolutelyContinuous_of_le (code.dominated a)).ae_le (supported a)))
    rw [←code.joint,ae_map_iff (code.ms.prodMk code.my).aemeasurable mset] at aej
    exact aej
  obtain ⟨B,Bpos,bdd⟩ := torus_unit_bound hb hs h1
  let R := 2*B
  have Rpos : 0<R := by dsimp [R]; positivity
  have full : ∀ᵐ x ∂μ, η (s x) (closedBall (Z x) R)=1 := by
    filter_upwards [typical] with x hx
    change (Measure.map (fun z => F (s x,z)) (ν (s x))) (closedBall (Z x) R)=1
    have mf : Measurable (fun z => F (s x,z)) := H.comp measurable_prodMk_left
    rw [Measure.map_apply mf measurableSet_closedBall,←mem_ae_iff_prob_eq_one (mf measurableSet_closedBall)]
    filter_upwards [supported (s x)] with z hz
    change |F (s x,z)-F (s x,y x)|≤2*B
    linarith [abs_sub (F (s x,z)) (F (s x,y x)),bdd (V (s x)) z hz,bdd (V (s x)) (y x) hx]
  let W := fun x => -Real.log (ρ (s x) univ).toReal
  let g := limitingInfo κ η s Z (fun n => R*lam^n)
  have ⟨iw,_,rate⟩ := stationary_similarity_mass_rate erg m κ η dom s Z code.ms mz mj Rpos l0 h1 full step
  have weq (x : X) : -Real.log (κ (s x) univ).toReal=W x := by rw [observableKernel_univ]
  simp_rw [weq] at iw rate
  have prior := interval_branch_entropy erg.toMeasurePreserving b0 (fun x => L (s x)) (fun x => (ρ (s x) univ).toReal)
    ((code.mright.sub code.mleft).comp code.ms) iw (Eventually.of_forall fun x => lp (s x)) (both.mono fun _ h => h.1)
  let A := (∫ x, W x ∂μ)-(∫ x, g x ∂μ)
  let t := A/(-Real.log lam)
  have bounds := scalar_rate_bounds m κ η dom s Z code.ms mz mj Rpos l0 h1 rate
  have t0 : 0≤t := div_nonneg bounds.1 logpos.le
  have t1 : t≤1 := (div_le_one logpos).2 bounds.2
  have ident : t*(-Real.log lam)=A := div_mul_cancel₀ _ logpos.ne'
  change (∫ x, W x ∂μ)=Real.log b at prior
  have post : (∫ x, g x ∂μ)=Real.log b+t*Real.log lam := by dsimp [A] at ident; linarith [ident,prior]
  have strict : 0<Real.log b+Real.log lam := by
    have h := Real.log_lt_log (inv_pos.mpr b0) hs
    rw [Real.log_inv] at h
    linarith
  refine ⟨R,t,Rpos,t0,t1,prior,post,?_,?_⟩
  · linarith [mul_le_mul_of_nonpos_right t1 (Real.log_neg l0 h1).le]
  · exact rate.mono fun x h => dimension_of_geometric_rate (η (s x)) (Z x) Rpos l0 h1 h.1 h.2

end Takagi
