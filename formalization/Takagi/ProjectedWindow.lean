import Takagi.ProjectedCellBound

/-! A projected magnification is bounded by the entropy increment
of the scalar image of the original source at the two output depths. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

def planarForm (a : ℝ) (u : Fin 2 → ℝ) := (a*u 0+u 1)/Real.sqrt (1+a^2)

def outputIndex (a : ℝ) (k : ℕ) (u : Fin 2 → ℝ) := ⌊(2:ℝ)^k*planarForm a u⌋

private def cellOffset (a : ℝ) (c : Fin 2 → ℤ) := planarForm a (fun i => (c i:ℝ))

private theorem output_recenter (a : ℝ) (u : Fin 2 → ℝ) (k l : ℕ) :
    outputIndex a (k+l) u = ⌊(2:ℝ)^l*(cellOffset a (translatedCell 0 u k)+scalarProjection a (translatedCellPoint 0 u k))⌋ := by
  unfold outputIndex
  apply congrArg Int.floor
  have E i : (2:ℝ)^k*u i=(translatedCell 0 u k i:ℝ)+(translatedCellPoint 0 u k i:ℝ) := by
    simp [translatedCell,translatedCellPoint,add_comm]
  unfold cellOffset scalarProjection planarForm
  rw [pow_add]; linear_combination (2:ℝ)^l*a*(Real.sqrt (1+a^2))⁻¹ * E 0 + (2:ℝ)^l*(Real.sqrt (1+a^2))⁻¹ * E 1

private theorem close_of_index (L x y d : ℝ) (pos : 0<L) (e : ⌊L*(d+x)⌋=⌊L*(d+y)⌋) : dist x y < L⁻¹ := by
  have a := Int.floor_le (L*(d+x))
  have b := Int.lt_floor_add_one (L*(d+x))
  have c := Int.floor_le (L*(d+y))
  have f := Int.lt_floor_add_one (L*(d+y))
  rw [e] at a b
  rw [Real.dist_eq,abs_lt,←one_div,←neg_div]
  exact ⟨(div_lt_iff₀ pos).2 (by nlinarith),(lt_div_iff₀ pos).2 (by nlinarith)⟩

/-- The expected clipped ball information in the projected actual cell,
in nats, is at most the scalar output entropy increment plus five.
The cell law conditions on the full supplied state and the input cell. -/
theorem projected_cell_entropy_increment {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {u : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (mu : Measurable u) (a : ℝ) (k l : ℕ)
    (it : ∀ i, Integrable (fun x => -Real.log (μ.real ((outputIndex a i ∘ u) ⁻¹' {outputIndex a i (u x)}))) μ) :
    let Y := cellWindowPair μ s (fun _ => 0) u k
    let J (i : ℕ) := observationEntropy μ (outputIndex a i ∘ u)
    let L := -Real.log (((2:ℝ)⁻¹)^(l+1))
    (∫ x, projectedInformation l a (Y x).1 * L ∂μ) ≤ J (k+(l+1))-J k+5 := by
  intro Y J L
  let c (x : Ω) := translatedCell 0 (u x) k
  let v (x : Ω) := translatedCellPoint 0 (u x) k
  let data x := (s x,c x)
  let K := condDistrib v data μ
  let law (z : S × (Fin 2 → ℤ)) : PlanarLaw := ⟨K z,inferInstance⟩
  let out (i : ℕ) := outputIndex a i ∘ u
  let j := out (k+(l+1))
  let r := ((2:ℝ)⁻¹)^(l+1)
  let F (z : (S × (Fin 2 → ℤ)) × ObservationCube 2) := ⌊(2:ℝ)^(l+1)*(cellOffset a z.1.2+scalarProjection a z.2)⌋
  have cf := translated_cell_measurable (a := fun _ => 0) measurable_const mu k
  have md : Measurable data := ms.prodMk cf.1
  have pi : Measurable (scalarProjection a) := measurable_scalarProjection.comp (measurable_const.prodMk measurable_id)
  have ofm : Measurable (cellOffset a) := measurable_of_countable _
  have mf : Measurable F := Int.measurable_floor.comp (measurable_const.mul ((ofm.comp measurable_fst.snd).add (pi.comp measurable_snd)))
  have mout i : Measurable (out i) := Int.measurable_floor.comp (measurable_const.mul
    (((measurable_const.mul ((measurable_pi_apply 0).comp mu)).add ((measurable_pi_apply 1).comp mu)).div_const _))
  have jeq : (fun x => F (data x,v x))=j := funext fun x => (output_recenter a (u x) k (l+1)).symm
  have joint := observableKernel_joint μ (μ.map data) K data v md cf.2 (compProd_map_condDistrib cf.2.aemeasurable).symm F mf
  rw [show (fun x => (data x,F (data x,v x)))=(fun x => (data x,j x)) from funext (fun x => congrArg (Prod.mk _) (congrFun jeq x))] at joint
  have eq := condDistrib_ae_eq_of_measure_eq_compProd md (mout _) _ joint
  let nu (z : S × (Fin 2 → ℤ)) := projectionKernel (a,law z)
  let G (p : (S × (Fin 2 → ℤ)) × ObservationCube 2) := clippedBallInfo (nu p.1) r (scalarProjection a p.2)
  have rp : 0<r := by positivity
  have r1 : r<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have lpos : 0<L := neg_pos.mpr (Real.log_neg rp r1)
  have mnu : Measurable (fun z : S × (Fin 2 → ℤ) => (a,law z)) := measurable_const.prodMk (kernelLaw_measurable K)
  let source := projectionKernel.comap (fun z : S × (Fin 2 → ℤ) => (a,law z)) mnu
  let K' : Kernel ((S × (Fin 2 → ℤ)) × ObservationCube 2) ℝ := source.comap Prod.fst measurable_fst
  have ballset : MeasurableSet {q : ((S × (Fin 2 → ℤ)) × ObservationCube 2) × ℝ | dist q.2 (scalarProjection a q.1.2)<r} :=
    measurableSet_lt (measurable_snd.dist (pi.comp measurable_fst.snd)) measurable_const
  have mass : Measurable (fun p : (S × (Fin 2 → ℤ)) × ObservationCube 2 => nu p.1 (ball (scalarProjection a p.2) r)) :=
    Kernel.measurable_kernel_prodMk_left (κ := K') ballset
  have mG : Measurable G := measurable_const.min (Real.measurable_log.comp mass.ennreal_toReal).neg
  have intG : Integrable G (μ.map (fun x => (data x,v x))) := by
    apply (integrable_const L).mono' mG.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      have h := clippedBallInfo_bounds (nu p.1) rp r1.le (scalarProjection a p.2)
      simpa only [G,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have itf := (integrable_map_measure mG.aestronglyMeasurable (md.prodMk cf.2).aemeasurable).1 intG
  let candidate (i : Fin 5) (z : S × (Fin 2 → ℤ)) := ⌊cellOffset a z.2⌋+i.val-2
  have mcand i : Measurable (candidate i) := ((Int.measurable_floor.comp (ofm.comp measurable_snd)).add_const _).sub_const _
  have bound := conditional_output_cell_bound μ md (mout (k+(l+1))) (mout k)
    (parent := fun z => z/(2:ℤ)^(l+1)) (fun x => by
      have H := translatedCell_parent (Nat.le_add_right k (l+1)) (0 : Fin 1 → ℝ) (fun _ => planarForm a (u x)) (0:Fin 1)
      simpa only [translatedCell,Pi.zero_apply,sub_zero,Nat.add_sub_cancel_left] using H)
    candidate mcand (Eventually.of_forall fun x => planar_output_candidates a (u x) k)
    (it _) (it _) itf
  have score : ∀ᵐ x ∂μ, G (data x,v x) ≤ -Real.log ((condDistrib j data μ (data x)).real {j x}) := by
    filter_upwards [ae_of_ae_map md.aemeasurable eq,conditional_atom_positive μ md (mout (k+(l+1)))] with x hx nz
    let D := (fun z => F (data x,z)) ⁻¹' {j x}
    have massEq : (condDistrib j data μ (data x)) {j x} = K (data x) D := by
      rw [←hx]; exact Measure.map_apply (mf.comp measurable_prodMk_left) (measurableSet_singleton _)
    -- The realised fine cell is contained in the projected open ball.
    have into : D ⊆ scalarProjection a ⁻¹' ball (scalarProjection a (v x)) r := by
      intro z hz
      have he : F (data x,z) = F (data x,v x) := (show F (data x,z)=j x from hz).trans (congrFun jeq x).symm
      simpa only [r,inv_pow] using close_of_index ((2:ℝ)^(l+1)) _ _ _ (by positivity) he
    have le : (condDistrib j data μ (data x)).real {j x} ≤ (nu (data x)).real (ball (scalarProjection a (v x)) r) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _); rw [massEq]
      change _ ≤ (Measure.map (scalarProjection a) (K (data x))) _
      rw [Measure.map_apply pi measurableSet_ball]; exact measure_mono into
    apply (min_le_right ..).trans
    apply neg_le_neg; apply Real.log_le_log _ le
    exact ENNReal.toReal_pos nz (measure_ne_top _ _)
  have result := bound score
  refine le_trans (le_of_eq ?_) result
  have CE := condExp_prod_ae_eq_integral_condDistrib' md cf.2.aemeasurable intG
  have intEq := (integral_condExp md.comap_le (f := fun x => G (data x,v x)) (μ := μ)).symm.trans (integral_congr_ae CE)
  change _ = ∫ x, G (data x,v x) ∂μ
  rw [intEq]; apply integral_congr_ae; apply Eventually.of_forall; intro x
  change (∫ y, clippedBallInfo (nu (data x)) r y / L ∂nu (data x))*L = _
  rw [integral_div,div_mul_cancel₀ _ lpos.ne']
  change (∫ y, clippedBallInfo (nu (data x)) r y ∂(K (data x)).map (scalarProjection a)) = _
  exact integral_map (μ := K (data x)) pi.aemeasurable (clippedBallInfo_integrable (nu (data x)) rp r1.le).aestronglyMeasurable

end Takagi
