import Takagi.PieceHeight
import Takagi.ResampledHeight

/-! The explicit exponential resampling directions, measured at the
actual centers and expressed in the marked chart of the CP limit. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

def expFourCenteredPhase (z : ProjectionMark ParentObservation) :=
  z.1.1.1.1 + translationOrbit (Real.exp 4) (z.2 0)

def expFourMarkedSlope (p : ProjectionMark ParentObservation × FlipAddress) :=
  let U := fun j => phaseLift (expFourCenteredPhase p.1 j)
  let q := ((Real.exp 4)*(Real.exp (-2)))⁻¹
  pastSlopeValue q (fun j => U j + pastFlip 1 p.2 j) - pastSlopeValue q U

theorem exp_four_marked_slopes :
    Measurable expFourMarkedSlope ∧ ∀ z, NoAtoms (flipLaw.map (fun v => expFourMarkedSlope (z,v))) := by
  constructor
  · have mc : Measurable expFourCenteredPhase := by
      apply measurable_pi_lambda; intro j
      exact ((measurable_pi_apply j).comp measurable_fst.fst.fst.fst).add
        ((AddCircle.continuous_mk' (1:ℝ)).measurable.comp (measurable_const.mul ((measurable_pi_apply 0).comp measurable_snd)))
    have mU (j : ℤ) : Measurable (fun p : ProjectionMark ParentObservation × FlipAddress => phaseLift (expFourCenteredPhase p.1 j)) := measurePreserving_phaseLift.measurable.comp (((measurable_pi_apply j).comp mc).comp measurable_fst)
    have mF (j : ℤ) : Measurable (fun p : ProjectionMark ParentObservation × FlipAddress => pastFlip 1 p.2 j) := by
      cases j with
      | ofNat j => exact measurable_const
      | negSucc j =>
        let f (z : Fin 2) := if 1 ∣ j ∧ z≠0 then (1/2:ℝ) else 0
        exact (measurable_of_countable (f := f)).comp ((measurable_pi_apply (j/1)).comp measurable_snd)
    have mt : Measurable tentSlope := (measurable_of_countable (f := fun j : ℤ => (-1:ℝ)^j)).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))
    let q := ((Real.exp 4)*(Real.exp (-2)))⁻¹
    have q0 : 0 ≤ q := by positivity
    have q1 : q < 1 := by
      dsimp [q]; rw [←Real.exp_add,inv_lt_one₀ (Real.exp_pos _)]
      exact Real.one_lt_exp_iff.2 (by norm_num)
    have series : Measurable (pastSlopeValue q) := by
      let f (j : ℕ) (U : ℤ → ℝ) := q^(j+1)*tentSlope (U (Int.negSucc j))
      apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ)) (f := fun J U => ∑ j ∈ J, f j U)
      · intro J; exact Finset.measurable_sum J (fun j _ => measurable_const.mul (mt.comp (measurable_pi_apply (Int.negSucc j))))
      · apply tendsto_pi_nhds.2; intro U
        have S : Summable (fun j : ℕ => q^(j+1)) := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one q0 q1)
        exact (Summable.of_norm_bounded (f := fun j => f j U) _ S (fun j => by simp [f,tentSlope,norm_mul,Real.norm_of_nonneg (pow_nonneg q0 _),norm_zpow])).hasSum
    exact (series.comp (measurable_pi_lambda _ fun j => (mU j).add (mF j))).sub
      (series.comp (measurable_pi_lambda _ mU))
  · intro z
    exact (exp_four_atomless_directions.2.2 (fun j => phaseLift (expFourCenteredPhase z j))).2.2

private theorem torus_recenter {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (V : PhaseSpace) (x h : ℝ) :
    torusHeight b lam (V+translationOrbit b x) h = torusHeight b lam V (x+h) - torusHeight b lam V x := by
  let U j := phaseLift (V j)
  have e : (fun j => (U j : PhaseCircle))=V := funext fun j => (phaseLift_spec _).2
  have E : (fun j => (physical U b x j : PhaseCircle))=V+translationOrbit b x := by
    rw [←e]; funext j; exact AddCircle.coe_add ..
  rw [←E,←e,torusHeight_of_real,torusHeight_of_real,torusHeight_of_real]
  exact height_translate tent_lipschitz tent_norm_le hb hs h1 U x h

/-- At almost every actual Takagi mark the same neighborhood works for
all perturbations. On that interval the perturbed height differs from
the unperturbed height by an affine function with the marked slope. -/
theorem exp_four_affine_at_actual_marks :
    let b := Real.exp 4
    let lam := Real.exp (-2)
    let P := (intervalSourceLaw (physicalHaar b : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let mark (p : ShiftedPlanarSource) := ((parentObservation b 0 p.1,planarGridOrigin p.2),planarSample b lam p.1)
    ∀ᵐ p ∂P, ∃ d : ℝ, 0<d ∧ ∀ (v : FlipAddress) (h : ℝ), |h|<d →
      let V := timePhase b 0 p.1
      let x := timeInput 0 p.1
      let W := V + (fun j => (pastFlip 1 v j : PhaseCircle))
      (torusHeight b lam W (x+h)-torusHeight b lam W x) -
        (torusHeight b lam V (x+h)-torusHeight b lam V x) = expFourMarkedSlope (mark p,v)*h := by
  intro b lam P mark
  have hb : 1<b := Real.one_lt_exp_iff.2 (by norm_num)
  have hs : b⁻¹<lam := by dsimp [b,lam]; rw [←Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hl : lam<1 := Real.exp_lt_one_iff.2 (by norm_num)
  have fp : MeasurePreserving (fun p : ShiftedPlanarSource => p.1.1) P (physicalHaar b : Measure PhaseSpace) := by
    have e : MeasurePreserving (Prod.fst : ShiftedPlanarSource → _) P (intervalSourceLaw (physicalHaar b : Measure PhaseSpace)) :=
      ⟨measurable_fst,by simp [P]⟩
    exact (show MeasurePreserving (Prod.fst : IntervalSource → _) (intervalSourceLaw (physicalHaar b : Measure PhaseSpace)) _ from
      ⟨measurable_fst,by simp [intervalSourceLaw]⟩).comp e
  filter_upwards [fp.quasiMeasurePreserving.ae exp_four_height_directions] with p hp
  obtain ⟨d,pos,H⟩ := hp
  refine ⟨d,pos,?_⟩
  intro v h small V x W
  let U j := phaseLift (p.1.1 j)
  let F (j : ℤ) : PhaseCircle := pastFlip 1 v j
  have shift : V+translationOrbit b x=p.1.1 := by
    change (fun j => p.1.1 (j+0))-translationOrbit b x+translationOrbit b x=_
    simp
  have center : expFourCenteredPhase (mark p) = p.1.1 := by
    change timePhase b 0 p.1 + translationOrbit b ((planarSample b lam p.1) 0) = _
    simpa only [planarSample,planarCoordinates,if_pos rfl] using shift
  have eqU : (fun j => (U j : PhaseCircle))=p.1.1 := funext fun j => (phaseLift_spec _).2
  have eqF : (fun j => (↑(U j + pastFlip 1 v j) : PhaseCircle)) = p.1.1 + F := by
    funext j; rw [AddCircle.coe_add,(phaseLift_spec _).2]; rfl
  have shiftW : W+translationOrbit b x=p.1.1+F := by
    change V+F+translationOrbit b x=_
    rw [add_right_comm,shift]
  rw [←torus_recenter hb hs hl W x h,←torus_recenter hb hs hl V x h,shiftW,shift,←eqF,←eqU,torusHeight_of_real,torusHeight_of_real]
  unfold expFourMarkedSlope; rw [center]
  exact H.2 v h small

/-- The two remaining inputs for the exponential test are the scalar laws
on the selected pieces and a marked ergodic decomposition. Atomlessness
and joint measurability of the actual slope family are supplied here. -/
theorem exp_four_height_one_from_scalar_pieces {E : Type*} [MeasurableSpace E] (wu : MengWuPlanarProjection) :
    let b := Real.exp 4
    let lam := Real.exp (-2)
    let hb : 1 < b := Real.one_lt_exp_iff.2 (by norm_num)
    let hs : b⁻¹ < lam := by dsimp [b,lam]; rw [←Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)
    let hl : lam < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    let P₀ := intervalSourceLaw (physicalHaar b : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let s (p : ShiftedPlanarSource) := parentObservation b 0 p.1
    let a (p : ShiftedPlanarSource) := planarGridOrigin p.2
    let u (p : ShiftedPlanarSource) := planarSample b lam p.1
    let mark x := ((s x,a x),u x)
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs hl (parentObservation b 0 z)).real
        (ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∃ (Q : Kernel (ProjectionMark ParentObservation) PlanarPair) (_ : IsMarkovKernel Q),
        (∀ᵐ z ∂P.map mark, DyadicCP (Q z) ∧ ∀ᵐ p ∂Q z, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0) ∧
        ((∀ᵐ v ∂flipLaw, ScalarPieceModel ℕ P s a u (fun z => expFourMarkedSlope (z,v)) t) →
         ∀ (ν : Measure E) [IsProbabilityMeasure ν] (C : Kernel E PlanarPair) [IsMarkovKernel C]
           (base : E → ProjectionMark ParentObservation), Measurable base →
           (ν ⊗ₘ C).map (fun p => (base p.1,p.2)) = P.map mark ⊗ₘ Q →
           (∀ᵐ e ∂ν, DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e)) → t = 1) := by
  intro b lam hb hs hl P₀ P s a u mark
  obtain ⟨t,tp,t1,rate,Q,mQ,Qgood,finish⟩ :=
    takagi_height_one_from_resampling (E := E) (I := ℕ) hb hs hl (physicalHaar b)
      (physicalHaar_stationary hb) (physicalHaar_ergodic hb) wu flipLaw exp_four_marked_slopes.1
  exact ⟨t,tp,t1,rate,Q,mQ,Qgood,fun models => finish models (Eventually.of_forall exp_four_marked_slopes.2)⟩

end Takagi
