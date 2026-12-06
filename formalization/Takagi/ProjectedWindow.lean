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

private theorem output_recenter (a : ℝ) (u o : Fin 2 → ℝ) (k l : ℕ) :
    outputIndex a (k+l) u = ⌊(2:ℝ)^l*((cellOffset a (translatedCell o u k)+(2:ℝ)^k*planarForm a o)+scalarProjection a (translatedCellPoint o u k))⌋ := by
  unfold outputIndex
  apply congrArg Int.floor
  have E i : (2:ℝ)^k*(u i-o i)=(translatedCell o u k i:ℝ)+(translatedCellPoint o u k i:ℝ) := by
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

def scalarAddress (k : ℕ) (y : ℝ) : ℤ := ⌊(2:ℝ)^k*y⌋

def scalarCellInfo (ν : Measure ℝ) (k : ℕ) (y : ℝ) := -Real.log (ν.real (scalarAddress k ⁻¹' {scalarAddress k y}))

theorem measurable_planarForm (a : ℝ) : Measurable (planarForm a) :=
  (((measurable_const.mul (measurable_pi_apply 0)).add (measurable_pi_apply 1)).div_const _)

theorem measurable_scalarAddress (k : ℕ) : Measurable (scalarAddress k) := Int.measurable_floor.comp (measurable_const.mul measurable_id)

/-- The expected clipped ball information in the projected actual cell,
in nats, is at most the scalar output entropy increment plus five.
The cell law conditions on the full supplied state and the input cell. -/
theorem state_projected_cell_increment {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {u : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (mu : Measurable u) (o : S → Fin 2 → ℝ) (mo : Measurable o) (a : S → ℝ) (ma : Measurable a) (k l : ℕ)
    (prior : Kernel S ℝ) [IsMarkovKernel prior]
    (nz : ∀ i, ∀ᵐ x ∂μ, prior (s x) (scalarAddress i ⁻¹' {outputIndex (a (s x)) i (u x)})≠0)
    (it : ∀ i, Integrable (fun x => scalarCellInfo (prior (s x)) i (planarForm (a (s x)) (u x))) μ) :
    let Y := cellWindowPair μ s (o ∘ s) u k
    let J (i : ℕ) := ∫ x, scalarCellInfo (prior (s x)) i (planarForm (a (s x)) (u x)) ∂μ
    let L := -Real.log (((2:ℝ)⁻¹)^(l+1))
    (∫ x, projectedInformation l (a (s x)) (Y x).1 * L ∂μ) ≤ J (k+(l+1))-J k+5 := by
  intro Y J L
  let c (x : Ω) := translatedCell (o (s x)) (u x) k
  let v (x : Ω) := translatedCellPoint (o (s x)) (u x) k
  let data x := (s x,c x)
  let K := condDistrib v data μ
  let law (z : S × (Fin 2 → ℤ)) : PlanarLaw := ⟨K z,inferInstance⟩
  let out (i : ℕ) (x : Ω) := outputIndex (a (s x)) i (u x)
  let j := out (k+(l+1))
  let r := ((2:ℝ)⁻¹)^(l+1)
  let F (z : (S × (Fin 2 → ℤ)) × ObservationCube 2) := ⌊(2:ℝ)^(l+1)*((cellOffset (a z.1.1) z.1.2+(2:ℝ)^k*planarForm (a z.1.1) (o z.1.1))+scalarProjection (a z.1.1) z.2)⌋
  have cf := translated_cell_measurable (mo.comp ms) mu k
  have md : Measurable data := ms.prodMk cf.1
  have pi (t : S) : Measurable (scalarProjection (a t)) := measurable_scalarProjection.comp (measurable_const.prodMk measurable_id)
  have mp : Measurable (fun z : (S × (Fin 2 → ℤ)) × ObservationCube 2 => scalarProjection (a z.1.1) z.2) :=
    measurable_scalarProjection.comp ((ma.comp measurable_fst.fst).prodMk measurable_snd)
  have form : Measurable (fun p : ℝ × (Fin 2 → ℝ) => planarForm p.1 p.2) := by unfold planarForm; fun_prop
  have output := form.comp ((ma.comp ms).prodMk mu)
  have ofm : Measurable (fun z : S × (Fin 2 → ℤ) => cellOffset (a z.1) z.2) :=
    form.comp ((ma.comp measurable_fst).prodMk ((measurable_of_countable (f := fun z : Fin 2 → ℤ => fun j => (z j : ℝ))).comp measurable_snd))
  have offs : Measurable (fun z : S × (Fin 2 → ℤ) => cellOffset (a z.1) z.2+(2:ℝ)^k*planarForm (a z.1) (o z.1)) :=
    ofm.add (measurable_const.mul ((form.comp (ma.prodMk mo)).comp measurable_fst))
  have mf : Measurable F := Int.measurable_floor.comp (measurable_const.mul ((offs.comp measurable_fst).add mp))
  have mout i : Measurable (out i) := (measurable_scalarAddress i).comp output
  have jeq : (fun x => F (data x,v x))=j := funext fun x => (output_recenter (a (s x)) (u x) (o (s x)) k (l+1)).symm
  have joint := observableKernel_joint μ (μ.map data) K data v md cf.2 (compProd_map_condDistrib cf.2.aemeasurable).symm F mf
  rw [show (fun x => (data x,F (data x,v x)))=(fun x => (data x,j x)) from funext (fun x => congrArg (Prod.mk _) (congrFun jeq x))] at joint
  have eq := condDistrib_ae_eq_of_measure_eq_compProd md (mout _) _ joint
  let nu (z : S × (Fin 2 → ℤ)) := projectionKernel (a z.1,law z)
  let G (p : (S × (Fin 2 → ℤ)) × ObservationCube 2) := clippedBallInfo (nu p.1) r (scalarProjection (a p.1.1) p.2)
  have rp : 0<r := by positivity
  have r1 : r<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have lpos : 0<L := neg_pos.mpr (Real.log_neg rp r1)
  have mnu : Measurable (fun z : S × (Fin 2 → ℤ) => (a z.1,law z)) := (ma.comp measurable_fst).prodMk (kernelLaw_measurable K)
  let source := projectionKernel.comap (fun z : S × (Fin 2 → ℤ) => (a z.1,law z)) mnu
  let K' : Kernel ((S × (Fin 2 → ℤ)) × ObservationCube 2) ℝ := source.comap Prod.fst measurable_fst
  have ballset : MeasurableSet {q : ((S × (Fin 2 → ℤ)) × ObservationCube 2) × ℝ | dist q.2 (scalarProjection (a q.1.1.1) q.1.2)<r} :=
    measurableSet_lt (measurable_snd.dist (mp.comp measurable_fst)) measurable_const
  have mass : Measurable (fun p : (S × (Fin 2 → ℤ)) × ObservationCube 2 => nu p.1 (ball (scalarProjection (a p.1.1) p.2) r)) :=
    Kernel.measurable_kernel_prodMk_left (κ := K') ballset
  have mG : Measurable G := measurable_const.min (Real.measurable_log.comp mass.ennreal_toReal).neg
  have intG : Integrable G (μ.map (fun x => (data x,v x))) := by
    apply (integrable_const L).mono' mG.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      have h := clippedBallInfo_bounds (nu p.1) rp r1.le (scalarProjection (a p.1.1) p.2)
      simpa only [G,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have itf := (integrable_map_measure mG.aestronglyMeasurable (md.prodMk cf.2).aemeasurable).1 intG
  let candidate (i : Fin 5) (z : S × (Fin 2 → ℤ)) := ⌊cellOffset (a z.1) z.2+(2:ℝ)^k*planarForm (a z.1) (o z.1)⌋+i.val-2
  have mcand i : Measurable (candidate i) := ((Int.measurable_floor.comp offs).add_const _).sub_const _
  have bound := reference_output_cell_bound μ md output (measurable_scalarAddress (k+(l+1))) (measurable_scalarAddress k) (prior.comap Prod.fst measurable_fst)
    (parent := fun z => z/(2:ℤ)^(l+1)) (fun x => by
      have H := translatedCell_parent (Nat.le_add_right k (l+1)) (0 : Fin 1 → ℝ) (fun _ => x) (0:Fin 1)
      simpa only [translatedCell,Pi.zero_apply,sub_zero,Nat.add_sub_cancel_left] using H)
    candidate mcand (Eventually.of_forall fun x => translated_output_candidates (a (s x)) (u x) (o (s x)) k)
    (nz _) (it _) (it _) itf
  have score : ∀ᵐ x ∂μ, G (data x,v x) ≤ -Real.log ((condDistrib j data μ (data x)).real {j x}) := by
    filter_upwards [ae_of_ae_map md.aemeasurable eq,conditional_atom_positive μ md (mout (k+(l+1)))] with x hx nz
    let D := (fun z => F (data x,z)) ⁻¹' {j x}
    have massEq : (condDistrib j data μ (data x)) {j x} = K (data x) D := by
      rw [←hx]; exact Measure.map_apply (mf.comp measurable_prodMk_left) (measurableSet_singleton _)
    -- The realised fine cell is contained in the projected open ball.
    have into : D ⊆ scalarProjection (a (s x)) ⁻¹' ball (scalarProjection (a (s x)) (v x)) r := by
      intro z hz
      have he : F (data x,z) = F (data x,v x) := (show F (data x,z)=j x from hz).trans (congrFun jeq x).symm
      simpa only [r,inv_pow] using close_of_index ((2:ℝ)^(l+1)) _ _ _ (by positivity) he
    have le : (condDistrib j data μ (data x)).real {j x} ≤ (nu (data x)).real (ball (scalarProjection (a (s x)) (v x)) r) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _); rw [massEq]
      change _ ≤ (Measure.map (scalarProjection (a (s x))) (K (data x))) _
      rw [Measure.map_apply (pi _) measurableSet_ball]; exact measure_mono into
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
  change (∫ y, clippedBallInfo (nu (data x)) r y ∂(K (data x)).map (scalarProjection (a (s x)))) = _
  exact integral_map (μ := K (data x)) (pi _).aemeasurable (clippedBallInfo_integrable (nu (data x)) rp r1.le).aestronglyMeasurable


/-- Fixed-direction specialization. -/
theorem reference_projected_cell_increment {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {u : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (mu : Measurable u) (o : S → Fin 2 → ℝ) (mo : Measurable o) (a : ℝ) (k l : ℕ)
    (prior : Kernel S ℝ) [IsMarkovKernel prior]
    (nz : ∀ i, ∀ᵐ x ∂μ, prior (s x) (scalarAddress i ⁻¹' {outputIndex a i (u x)})≠0)
    (it : ∀ i, Integrable (fun x => scalarCellInfo (prior (s x)) i (planarForm a (u x))) μ) :
    let Y := cellWindowPair μ s (o ∘ s) u k
    let J (i : ℕ) := ∫ x, scalarCellInfo (prior (s x)) i (planarForm a (u x)) ∂μ
    let L := -Real.log (((2:ℝ)⁻¹)^(l+1))
    (∫ x, projectedInformation l a (Y x).1 * L ∂μ) ≤ J (k+(l+1))-J k+5 := by
  exact state_projected_cell_increment μ ms mu o mo (fun _ => a) measurable_const k l prior nz it

/-- The expected clipped ball information in the projected actual cell,
in nats, is at most the scalar output entropy increment plus five.
The cell law conditions on the full supplied state and the input cell. -/
theorem shifted_projected_cell_entropy_increment {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {u : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (mu : Measurable u) (o : S → Fin 2 → ℝ) (mo : Measurable o) (a : ℝ) (k l : ℕ)
    (it : ∀ i, Integrable (fun x => -Real.log (μ.real ((outputIndex a i ∘ u) ⁻¹' {outputIndex a i (u x)}))) μ) :
    let Y := cellWindowPair μ s (o ∘ s) u k
    let J (i : ℕ) := observationEntropy μ (outputIndex a i ∘ u)
    let L := -Real.log (((2:ℝ)⁻¹)^(l+1))
    (∫ x, projectedInformation l a (Y x).1 * L ∂μ) ≤ J (k+(l+1))-J k+5 := by
  let y := planarForm a ∘ u
  have my : Measurable y := (measurable_planarForm a).comp mu
  let prior := Kernel.const S (μ.map y)
  letI : IsProbabilityMeasure (μ.map y) := isProbabilityMeasure_map my.aemeasurable
  have mass i x : prior (s x) (scalarAddress i ⁻¹' {outputIndex a i (u x)}) = μ ((outputIndex a i ∘ u) ⁻¹' {outputIndex a i (u x)}) :=
    Measure.map_apply my ((measurable_scalarAddress i) (measurableSet_singleton _))
  have pos i : ∀ᵐ x ∂μ, prior (s x) (scalarAddress i ⁻¹' {outputIndex a i (u x)})≠0 := by
    simp_rw [mass]; exact output_atom_positive μ ((measurable_scalarAddress i).comp my)
  have cost i x : scalarCellInfo (prior (s x)) i (planarForm a (u x)) = -Real.log (μ.real ((outputIndex a i ∘ u) ⁻¹' {outputIndex a i (u x)})) :=
    congrArg (fun m : ℝ≥0∞ => -Real.log m.toReal) (mass i x)
  have result := reference_projected_cell_increment μ ms mu o mo a k l prior pos (fun i => (it i).congr (Eventually.of_forall fun x => (cost i x).symm))
  simpa only [cost,observationEntropy] using result

theorem projected_cell_entropy_increment {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {u : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (mu : Measurable u) (a : ℝ) (k l : ℕ)
    (it : ∀ i, Integrable (fun x => -Real.log (μ.real ((outputIndex a i ∘ u) ⁻¹' {outputIndex a i (u x)}))) μ) :
    let Y := cellWindowPair μ s (fun _ => 0) u k
    let J (i : ℕ) := observationEntropy μ (outputIndex a i ∘ u)
    let L := -Real.log (((2:ℝ)⁻¹)^(l+1))
    (∫ x, projectedInformation l a (Y x).1 * L ∂μ) ≤ J (k+(l+1))-J k+5 := by
  exact shifted_projected_cell_entropy_increment μ ms mu (fun _ => 0) measurable_const a k l it

end Takagi
