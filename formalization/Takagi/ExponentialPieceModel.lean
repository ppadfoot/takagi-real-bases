import Takagi.AffinePieces
import Takagi.ScalarPieceConstruction
import Takagi.PhaseHeightDimension

/-! The exponential test supplies the original scalar laws on the affine
pieces. Only the marked ergodic decomposition is needed to invoke Wu. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem parent_input_ac (s : ParentObservation) : parentKernel s ≪ volume.restrict (Icc (0:ℝ) 1) := by
  apply Measure.AbsolutelyContinuous.smul_left
  apply Measure.absolutelyContinuous_of_le
  apply Measure.restrict_mono_set
  exact Icc_subset_Icc s.2.property.1 s.2.property.2.2

set_option maxHeartbeats 650000 in
/-- The perturbed scalar height at the actual parent observation retains
the stationary unit-height dimension under any fixed physical shift. -/
theorem physical_external_scalar_rate {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (flip : PhaseSpace) (phys : flip ∈ orbitGroup b) {t : ℝ}
    (typ : ∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs hl V) t) :
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    ∀ᵐ p ∂P, localProjectionRate (condDistrib
      (fun p : ShiftedPlanarSource => torusHeight b lam ((s p).1.1 + flip) (timeInput 0 p.1)) s P (s p)) t := by
  intro P₀ P s
  let W (p : ParentObservation) := p.1.1 + flip
  let X (p : ShiftedPlanarSource) := timeInput 0 p.1
  let Y (p : ShiftedPlanarSource) := torusHeight b lam (W (s p)) (X p)
  change ∀ᵐ p ∂P, localProjectionRate (condDistrib Y s P (s p)) t
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have mW : Measurable W := measurable_fst.fst.add measurable_const
  have mx : Measurable X := (timeInput_measurable 0).comp measurable_fst
  have mfirst : Measurable (Prod.fst : ParentObservation × ℝ → ParentObservation) := measurable_fst
  have msecond : Measurable (Prod.snd : ParentObservation × ℝ → ℝ) := measurable_snd
  have mf0 := (measurable_torusHeight hb hs hl).comp ((mW.comp mfirst).prodMk msecond)
  have mf : Measurable (fun z : ParentObservation × ℝ => torusHeight b lam (W z.1) z.2) := mf0
  have my0 := mf.comp (ms.prodMk mx)
  have my : Measurable Y := my0
  have stLaw := stat
  have fp : MeasurePreserving (Prod.fst : ShiftedPlanarSource → _) P P₀ := ⟨measurable_fst,by simp [P]⟩
  have xjoint : P.map (fun p => (s p,X p)) = P.map s ⊗ₘ parentKernel := by
    let s₀ := parentObservation b 0
    have pp := parentObservation_joint hb η stLaw (0:ℤ)
    have jointm : Measurable (fun z : IntervalSource => (s₀ z,timeInput 0 z)) := (measurable_parentObservation b 0).prodMk (timeInput_measurable 0)
    change P.map ((fun z => (s₀ z,timeInput 0 z)) ∘ Prod.fst) = P.map (s₀ ∘ Prod.fst) ⊗ₘ _
    rw [←Measure.map_map jointm measurable_fst,←Measure.map_map (measurable_parentObservation b 0) measurable_fst,fp.map_eq]
    exact pp
  let K := observableKernel parentKernel (fun z => torusHeight b lam (W z.1) z.2) mf
  have joint := observableKernel_joint P (P.map s) parentKernel s X ms mx xjoint
    (fun z => torusHeight b lam (W z.1) z.2) mf
  have eq := ae_of_ae_map ms.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd ms my K joint)
  have Vpres : MeasurePreserving (fun p : ShiftedPlanarSource => (s p).1.1) P (η : Measure PhaseSpace) := by
    let H := timePhase_path_law b stLaw.1 (fun d => stLaw.2 ⟨translationOrbit b d,(translationOrbit b).range.le_topologicalClosure ⟨d,rfl⟩⟩) (0:ℤ)
    have first : MeasurePreserving (Prod.fst : IntervalSource → PhaseSpace) (intervalSourceLaw (η : Measure PhaseSpace)) (η : Measure PhaseSpace) :=
      ⟨measurable_fst,by simp [intervalSourceLaw]⟩
    exact (first.comp H).comp fp
  have moved := ((stLaw.2 ⟨flip,phys⟩).comp Vpres).quasiMeasurePreserving.ae typ
  filter_upwards [eq,moved] with p h g
  rw [←h]
  apply localProjectionRate_of_absolutelyContinuous _ _ _ g
  exact (parent_input_ac (s p)).map (measurable_fixed_height hb hs hl (W (s p)))

set_option maxHeartbeats 650000 in
/-- A fixed physical phase perturbation with a measurable local affine
slope gives exact-dimensional scalar laws on countably many pieces. -/
theorem physical_scalar_pieces_of_affine_perturbation {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (hl : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b)
    (flip : PhaseSpace) (phys : flip ∈ orbitGroup b) {dir : ProjectionMark ParentObservation → ℝ}
    (md : Measurable dir) :
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    let a (p : ShiftedPlanarSource) := planarGridOrigin p.2
    let u (p : ShiftedPlanarSource) := planarSample b lam p.1
    let mark (p : ShiftedPlanarSource) := ((s p,a p),u p)
    (∀ᵐ p ∂P, ∃ d : ℝ, 0<d ∧ ∀ h : ℝ, |h|<d →
      let V := (s p).1.1
      let x := timeInput 0 p.1
      (torusHeight b lam (V+flip) (x+h) - torusHeight b lam (V+flip) x) -
        (torusHeight b lam V (x+h) - torusHeight b lam V x) = dir (mark p)*h) →
    ∀ {t : ℝ}, (∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs hl V) t) →
      ScalarPieceModel ℕ P s a u dir t := by
  intro P₀ P s a u mark aff t typ
  let W (p : ParentObservation) := p.1.1 + flip
  let X (p : ShiftedPlanarSource) := timeInput 0 p.1
  let Y (p : ShiftedPlanarSource) := torusHeight b lam (W (s p)) (X p)
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable a := measurable_planarGridOrigin.comp measurable_snd
  have mu : Measurable u := (measurable_planarSample hb hs hl).comp measurable_fst
  have mm : Measurable mark := (ms.prodMk ma).prodMk mu
  have mW : Measurable W := measurable_fst.fst.add measurable_const
  have mx : Measurable X := (timeInput_measurable 0).comp measurable_fst
  have mfirst : Measurable (Prod.fst : ParentObservation × ℝ → ParentObservation) := measurable_fst
  have msecond : Measurable (Prod.snd : ParentObservation × ℝ → ℝ) := measurable_snd
  have mf0 := (measurable_torusHeight hb hs hl).comp ((mW.comp mfirst).prodMk msecond)
  have mf : Measurable (fun z : ParentObservation × ℝ => torusHeight b lam (W z.1) z.2) := mf0
  have my0 := mf.comp (ms.prodMk mx)
  have my : Measurable Y := my0
  let Δ (z : ParentObservation × ℝ) := torusHeight b lam (W z.1) z.2 - torusHeight b lam z.1.1.1 z.2
  have mv : Measurable (fun z : ParentObservation × ℝ => z.1.1.1) := measurable_fst.fst.fst
  have pairV : Measurable (fun z : ParentObservation × ℝ => (z.1.1.1,z.2)) := mv.prodMk measurable_snd
  have base0 := (measurable_torusHeight hb hs hl).comp pairV
  have differenceBase : Measurable (fun z : ParentObservation × ℝ => torusHeight b lam z.1.1.1 z.2) :=
    base0
  have subtract := mf.sub differenceBase
  have mΔ : Measurable Δ := subtract
  obtain ⟨label,θ,c,ml,mθ,mc,select⟩ := measurable_affine_piece_selection
    (s := fun z : ProjectionMark ParentObservation => z.1.1) measurable_fst.fst
    (x := fun z => z.2 0) ((measurable_pi_apply 0).comp measurable_snd) mΔ md
  let st p := (s p,label (mark p))
  have dx (p : ShiftedPlanarSource) : u p 0 = X p := by simp [u,X,planarSample,planarCoordinates]
  have dy (p : ShiftedPlanarSource) : u p 1 = torusHeight b lam (s p).1.1 (X p) := by
    simp [u,s,X,planarSample,planarCoordinates,sampledHeight,Function.comp_def,parentObservation]
  have same : ∀ᵐ p ∂P, dir (mark p) = θ (st p) ∧
      Δ (s p,X p) = θ (st p)*X p+c (st p) := by
    filter_upwards [aff] with p hp
    obtain ⟨d,pos,H⟩ := hp
    have e := select (mark p) ⟨d,pos,fun h small => by
      change Δ (s p,u p 0+h) - Δ (s p,u p 0) = _
      rw [dx]; dsimp [Δ]
      have B := H h small
      change (torusHeight b lam (W (s p)) (X p+h)-torusHeight b lam (W (s p)) (X p)) -
        (torusHeight b lam (s p).1.1 (X p+h)-torusHeight b lam (s p).1.1 (X p)) = _ at B
      linarith only [B]⟩
    exact ⟨e.1,by simpa only [mark,dx,st] using e.2⟩
  have ytyp := physical_external_scalar_rate hb hs hl η stat flip phys typ
  obtain ⟨B,hB,bnd⟩ := torus_unit_bound hb hs hl
  apply scalar_piece_model_of_observation P ms ma mu ml mθ mc my (R := 1+B) (by linarith)
  · apply (ae_map_iff mm.aemeasurable (measurableSet_eq_fun md (mθ.comp (measurable_fst.fst.prodMk ml)))).2
    exact same.mono fun _ h => h.1
  · exact ytyp
  · filter_upwards [same] with p h
    change (θ (st p)*u p 0+u p 1)/_ = (Y p-c (st p))/_
    rw [dx,dy]; apply congrArg (fun y : ℝ => y/Real.sqrt (1+θ (st p)^2))
    have fix := h.2
    change Y p - torusHeight b lam (s p).1.1 (X p) = _ at fix
    linarith only [fix]
  · apply Eventually.of_forall; intro p
    have unit : X p ∈ Icc 0 1 := ⟨(unitRep_spec _).1.1,(unitRep_spec _).1.2.le⟩
    let D := Real.sqrt (1+θ (st p)^2)
    have dp : 0<D := Real.sqrt_pos.2 (by positivity)
    have ds : D^2 = 1+θ (st p)^2 := Real.sq_sqrt (by positivity)
    have d1 : 1≤D := by nlinarith [sq_nonneg (θ (st p))]
    have dθ : |θ (st p)|≤D := by nlinarith [sq_abs (θ (st p)),abs_nonneg (θ (st p))]
    apply abs_le.1
    change |(θ (st p)*u p 0 + u p 1)/D| ≤ 1+B
    rw [dx,dy,abs_div,abs_of_pos dp]
    apply (div_le_iff₀ dp).2
    have lhs := abs_add_le (θ (st p)*X p) (torusHeight b lam (s p).1.1 (X p))
    rw [abs_mul,abs_of_nonneg unit.1] at lhs
    nlinarith only [lhs,mul_le_of_le_one_right (abs_nonneg (θ (st p))) unit.2,dθ,bnd (s p).1.1 (X p) unit,
      mul_le_mul_of_nonneg_left d1 hB.le]

set_option maxHeartbeats 650000 in
/-- At every flip the resampled scalar output on the piece has the exact
dimension of the stationary height. The label is chosen from rational
secants at the actual center. -/
theorem exp_four_scalar_piece_models :
    let b := Real.exp 4
    let lam := Real.exp (-2)
    let hb : 1 < b := Real.one_lt_exp_iff.2 (by norm_num)
    let hs : b⁻¹ < lam := by dsimp [b,lam]; rw [←Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)
    let hl : lam < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    let η := physicalHaar b
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    let a (p : ShiftedPlanarSource) := planarGridOrigin p.2
    let u (p : ShiftedPlanarSource) := planarSample b lam p.1
    ∀ {t : ℝ}, (∀ᵐ V ∂(η : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs hl V) t) →
      ∀ v : FlipAddress, ScalarPieceModel ℕ P s a u (fun z => expFourMarkedSlope (z,v)) t := by
  intro b lam hb hs hl η P₀ P s a u t typ v
  let w (j : ℤ) : PhaseCircle := pastFlip 1 v j
  have pairFlip : Measurable (fun z : ProjectionMark ParentObservation => (z,v)) := measurable_id.prodMk measurable_const
  have md := exp_four_marked_slopes.1.comp pairFlip
  apply physical_scalar_pieces_of_affine_perturbation hb hs hl η (physicalHaar_stationary hb) w
    (exp_four_atomless_directions.1 v) md _ typ
  filter_upwards [exp_four_affine_at_actual_marks] with p hp
  obtain ⟨d,pos,H⟩ := hp
  exact ⟨d,pos,H v⟩

end Takagi
