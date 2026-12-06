import Takagi.MarkedWu
import Takagi.AbsoluteContinuousDimension

/-! Constructing the scalar laws on countably many pieces from an
exact-dimensional external scalar observation. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

private theorem conditional_piece_ac {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} (ms : Measurable s)
    {i : Ω → ℕ} (mi : Measurable i) {y : Ω → ℝ} (my : Measurable y) :
    ∀ᵐ x ∂μ, condDistrib y (fun x => (s x,i x)) μ (s x,i x) ≪ condDistrib y s μ (s x) := by
  let obs x := (i x,y x)
  let κ := condDistrib obs s μ
  have mo : Measurable obs := mi.prodMk my
  have split := conditional_law_refine_cell μ ms mo measurable_fst (T := Prod.snd) measurable_snd
  have joint := observableKernel_joint μ (μ.map s) κ s obs ms mo (compProd_map_condDistrib mo.aemeasurable).symm
    (fun z => z.2.2) measurable_snd.snd
  have marginal := ae_of_ae_map ms.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd ms my _ joint)
  filter_upwards [split,marginal] with x hx marg
  let K := κ (s x)
  let D : Set (ℕ × ℝ) := Prod.fst ⁻¹' {i x}
  change condDistrib (Prod.snd ∘ obs) (fun y => (s y,(obs y).1)) μ (s x,(obs x).1) ≪ _
  rw [hx.2,←marg]
  exact (Measure.absolutelyContinuous_of_le (Measure.map_mono (μ := K.restrict D) Measure.restrict_le_self measurable_snd)).smul_left _

set_option maxHeartbeats 1300000 in
/-- An external scalar law of dimension t may be restricted to the
selected positive piece and changed by the affine similarity of the
projection chart. The resulting kernel is constructed from the source. -/
theorem scalar_piece_model_of_observation {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {a u : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u)
    {label : ProjectionMark S → ℕ} (ml : Measurable label) {θ c : S × ℕ → ℝ} (mθ : Measurable θ) (mc : Measurable c)
    {dir : ProjectionMark S → ℝ} {Y : Ω → ℝ} (my : Measurable Y) {t R : ℝ} (hR : 0 ≤ R) :
    let mark x := ((s x,a x),u x)
    let st x := (s x,label (mark x))
    let out x := planarForm (θ (st x)) (u x)
    (∀ᵐ z ∂μ.map mark, dir z = θ (z.1.1,label z)) →
    (∀ᵐ x ∂μ, localProjectionRate (condDistrib Y s μ (s x)) t) →
    (∀ᵐ x ∂μ, out x = (Y x - c (st x))/Real.sqrt (1 + θ (st x)^2)) →
    (∀ᵐ x ∂μ, out x ∈ Icc (-R) R) → ScalarPieceModel ℕ μ s a u dir t := by
  intro mark st out dir_ok ytyp aff bd
  have mm : Measurable mark := (ms.prodMk ma).prodMk mu
  have mst : Measurable st := ms.prodMk (ml.comp mm)
  have mout : Measurable out := by unfold out planarForm; fun_prop
  let K := condDistrib Y st μ
  let B (z : S × ℕ) := Real.sqrt (1+θ z^2)
  have bp z : 0 < B z := Real.sqrt_pos.2 (by positivity)
  let F (z : (S × ℕ) × ℝ) := (z.2-c z.1)/B z.1
  have mF : Measurable F := by dsimp [F,B]; fun_prop
  let κ := observableKernel K F mF
  letI : IsMarkovKernel κ := observableKernel_markov ..
  have Kjoint : μ.map (fun x => (st x,Y x)) = μ.map st ⊗ₘ K := (compProd_map_condDistrib my.aemeasurable).symm
  have joint : μ.map (fun x => (st x,out x)) = μ.map st ⊗ₘ κ :=
    (Measure.map_congr (aff.mono fun x h => congrArg (Prod.mk (st x)) h)).trans
      (observableKernel_joint μ (μ.map st) K st Y mst my Kjoint F mF)
  have ac := conditional_piece_ac μ ms (ml.comp mm) my
  have yp : ∀ᵐ x ∂μ, localProjectionRate (K (st x)) t := by
    filter_upwards [ac,ytyp] with x ax tx; exact localProjectionRate_of_absolutelyContinuous _ _ ax tx
  -- Transfer componentwise dimension to samples through a measurable
  -- countable-radius event, so no measurability of a choice of witnesses is needed.
  have yp' : ∀ᵐ z ∂μ.map st, localProjectionRate (K z) t := by
    apply (ae_map_iff _ _).2 yp
    · exact mst.aemeasurable
    · exact measurableSet_localProjectionRate K t
  have realY := sample_of_scalar_dimension μ mst my K Kjoint yp'
  have typ : ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => Real.log ((κ (st x)).real (ball (out x) r))/Real.log r) (𝓝[>] 0) (𝓝 t) := by
    filter_upwards [aff,realY] with x h a
    rw [h]
    exact affine_scalar_dimension_at (K (st x)) (Y x) (c (st x)) (D := B (st x)) (t := t) (bp (st x)) a.1 a.2
  let clip (v : ℝ) := max (-R) (min R v)
  have mclip : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  let κ' := observableKernel κ (fun z => clip z.2) (mclip.comp measurable_snd)
  letI : IsMarkovKernel κ' := observableKernel_markov ..
  have bounds (z : S × ℕ) : ∀ᵐ y ∂κ' z, y ∈ Icc (-R) R := by
    change ∀ᵐ y ∂(κ z).map clip, y ∈ Icc (-R) R
    apply (ae_map_iff (p := fun y => y ∈ Icc (-R) R) mclip.aemeasurable measurableSet_Icc).2
    exact Eventually.of_forall fun x => ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have j' : μ.map (fun x => (st x,out x)) = μ.map st ⊗ₘ κ' := by
    apply (Measure.map_congr ?_).trans (observableKernel_joint μ (μ.map st) κ st out mst mout joint (fun z => clip z.2) (mclip.comp measurable_snd))
    filter_upwards [bd] with x h
    apply congrArg (Prod.mk (st x)); simp [clip,min_eq_right h.2,max_eq_right h.1]
  have equal : ∀ᵐ z ∂μ.map st, κ' z = κ z := by
    filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd mst mout κ' j',
      condDistrib_ae_eq_of_measure_eq_compProd mst mout κ joint] with z h1 h2
    exact h1.trans h2.symm
  refine ⟨label,θ,κ',inferInstance,R,ml,mθ,dir_ok,hR,bounds,j',?_⟩
  filter_upwards [ae_of_ae_map mst.aemeasurable equal,typ] with x e h
  change κ' (st x) = κ (st x) at e; rw [e]; exact h

end Takagi
