import Takagi.ConditionalLikelihood
import Takagi.PlanarProjection

/-! Conditional information of a fine output cell. The observed input
state may contain arbitrary additional prefix data. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

theorem output_atom_positive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {j : Ω → ℤ} (_mj : Measurable j) : ∀ᵐ x ∂μ, μ (j ⁻¹' {j x})≠0 := by
  have all : ∀ᵐ x ∂μ, ∀ i : ℤ, j x=i → μ (j ⁻¹' {i})≠0 := by
    rw [ae_all_iff]; intro i
    by_cases h : μ (j ⁻¹' {i})=0
    · exact (measure_zero_iff_ae_nmem.mp h).mono fun _ e H => (e H).elim
    · exact Eventually.of_forall fun _ _ => h
  exact all.mono fun x h => h _ rfl

theorem conditional_atom_positive {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {j : Ω → ℤ} (ms : Measurable s) (mj : Measurable j) :
    ∀ᵐ x ∂μ, condDistrib j s μ (s x) {j x}≠0 := by
  let P := condDistrib j s μ
  have mg : Measurable (fun z : S × ℤ => P z.1 {z.2}) :=
    measurable_from_prod_countable (fun i => P.measurable_coe (measurableSet_singleton i))
  have g : ∀ᵐ z ∂μ.map s ⊗ₘ P, P z.1 {z.2} ≠ 0 := by
    apply Measure.ae_compProd_of_ae_ae (mg (measurableSet_singleton 0)).compl
    exact Eventually.of_forall fun a => output_atom_positive (P a) measurable_id
  rw [compProd_map_condDistrib mj.aemeasurable] at g
  exact (ae_map_iff (ms.prodMk mj).aemeasurable (mg (measurableSet_singleton 0)).compl).1 g

/-- A reference law may depend on all the observed data. Predicting a
fine cell by its reference-law weight in one of m candidate coarse cells
costs at most m nats on average. -/
theorem reference_output_cell_bound_on_covered_scores {Ω S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {y : Ω → X} {j h : X → ℤ}
    (ms : Measurable s) (my : Measurable y) (mj : Measurable j) (mh : Measurable h)
    (κ : Kernel S X) [IsMarkovKernel κ] {parent : ℤ → ℤ} (refines : ∀ x, parent (j x)=h x) {m : ℕ}
    (v : Fin m → S → ℤ) (mv : ∀ i, Measurable (v i))
    (positive : ∀ᵐ x ∂μ, κ (s x) (j ⁻¹' {j (y x)})≠0)
    (ij : Integrable (fun x => -Real.log ((κ (s x)).real (j ⁻¹' {j (y x)}))) μ)
    (ih : Integrable (fun x => -Real.log ((κ (s x)).real (h ⁻¹' {h (y x)}))) μ)
    {f : Ω → ℝ} (intf : Integrable f μ)
    (cover : ∀ᵐ x ∂μ, f x ≤ 0 ∨ ∃ i, v i (s x)=h (y x))
    (score : ∀ᵐ x ∂μ, f x ≤ -Real.log ((condDistrib (j ∘ y) s μ (s x)).real {j (y x)})) :
    (∫ x, f x ∂μ) ≤ (∫ x, -Real.log ((κ (s x)).real (j ⁻¹' {j (y x)})) ∂μ)-
      (∫ x, -Real.log ((κ (s x)).real (h ⁻¹' {h (y x)})) ∂μ)+m := by
  classical
  let K := condDistrib (j ∘ y) s μ
  let B := cellImageKernel κ h mh j mj
  let q (i : Fin m) := (normalizedKernel B).comap (fun a => (a,v i a)) (measurable_id.prodMk (mv i))
  have cap i a : q i a univ ≤ 1 := by
    change (B (a,v i a) univ)⁻¹*B (a,v i a) univ≤1
    by_cases h : B (a,v i a) univ=0
    · simp [h]
    · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
  let R (i : Fin m) (x : Ω) := ((q i (s x) {j (y x)})/(K (s x) {j (y x)})).toReal
  have rc (i : Fin m) : Integrable (R i) μ ∧ ∫ x, R i x ∂μ ≤ 1 :=
    subprobability_likelihood_bound μ ms (mj.comp my) K (q i) (cap i) (compProd_map_condDistrib (mj.comp my).aemeasurable).symm
  let cost (g : X → ℤ) (x : Ω) := -Real.log ((κ (s x)).real (g ⁻¹' {g (y x)}))
  have d : ∀ᵐ x ∂μ, f x ≤ cost j x-cost h x+∑ i, R i x := by
    filter_upwards [score,cover,positive,conditional_atom_positive μ ms (mj.comp my)] with x fx hx hf hp
    have sub : j ⁻¹' {j (y x)} ⊆ h ⁻¹' {h (y x)} := fun z e =>
      (refines z).symm.trans ((congrArg parent e).trans (refines (y x)))
    have hc := (pos_of_ne_zero hf).trans_le (measure_mono sub)
    rcases hx with off | ⟨i,hi⟩
    · have increment : 0 ≤ cost j x-cost h x := by
        apply sub_nonneg.2; apply neg_le_neg; apply Real.log_le_log
        · exact ENNReal.toReal_pos hf (measure_ne_top _ _)
        · exact measureReal_mono sub
      have total : 0 ≤ ∑ i, R i x := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      linarith
    have weight : q i (s x) {j (y x)} = (κ (s x) (h ⁻¹' {h (y x)}))⁻¹*κ (s x) (j ⁻¹' {j (y x)}) := by
      change ((B (s x,v i (s x)) univ)⁻¹)*(B (s x,v i (s x)) {j (y x)})=_
      rw [hi]; change (((κ (s x)).restrict _).map j univ)⁻¹*(((κ (s x)).restrict _).map j {j (y x)})=_
      rw [Measure.map_apply mj MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,Measure.map_apply mj (measurableSet_singleton _),
        Measure.restrict_apply (mj (measurableSet_singleton _)),inter_eq_left.mpr sub]
    change K (s x) {j (y x)}≠0 at hp
    have ppos := ENNReal.toReal_pos hp (measure_ne_top _ _)
    have hpos := ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)
    have fpos := ENNReal.toReal_pos hf (measure_ne_top _ _)
    have qpos : 0<(q i (s x) {j (y x)}).toReal := by rw [weight,ENNReal.toReal_mul,ENNReal.toReal_inv]; positivity
    have lr := Real.log_le_self (div_nonneg qpos.le ppos.le)
    rw [Real.log_div qpos.ne' ppos.ne'] at lr
    have c : Real.log (q i (s x) {j (y x)}).toReal = -(cost j x-cost h x) := by
      rw [weight,ENNReal.toReal_mul,ENNReal.toReal_inv,Real.log_mul (inv_ne_zero hpos.ne') fpos.ne',Real.log_inv]
      dsimp [cost,Measure.real]; ring
    have same : R i x=(q i (s x) {j (y x)}).toReal/(K (s x) {j (y x)}).toReal := ENNReal.toReal_div ..
    have total : R i x ≤ ∑ a, R a x := Finset.single_le_sum (f := fun a => R a x) (fun a _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    rw [←same,c] at lr
    change f x ≤ -Real.log (K (s x) {j (y x)}).toReal at fx
    linarith
  have ir := integrable_finset_sum Finset.univ (fun i _ => (rc i).1)
  have bd := integral_mono_ae intf ((ij.sub ih).add ir) d
  change (∫ x, f x ∂μ) ≤ ∫ x, (cost j x-cost h x)+(∑ i, R i x) ∂μ at bd
  have ip : Integrable (fun x => cost j x-cost h x) μ := ij.sub ih
  rw [integral_add ip ir,integral_sub ij ih,integral_finset_sum _ (fun i _ => (rc i).1)] at bd
  exact bd.trans (add_le_add_left (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (rc i).2)) _)

/-- The expected fine-cell score given a covering list for every sampled
coarse address is at most the reference entropy increment plus the list size. -/
theorem reference_output_cell_bound {Ω S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {y : Ω → X} {j h : X → ℤ}
    (ms : Measurable s) (my : Measurable y) (mj : Measurable j) (mh : Measurable h)
    (κ : Kernel S X) [IsMarkovKernel κ] {parent : ℤ → ℤ} (refines : ∀ x, parent (j x)=h x) {m : ℕ}
    (v : Fin m → S → ℤ) (mv : ∀ i, Measurable (v i))
    (cover : ∀ᵐ x ∂μ, ∃ i, v i (s x)=h (y x))
    (positive : ∀ᵐ x ∂μ, κ (s x) (j ⁻¹' {j (y x)})≠0)
    (ij : Integrable (fun x => -Real.log ((κ (s x)).real (j ⁻¹' {j (y x)}))) μ)
    (ih : Integrable (fun x => -Real.log ((κ (s x)).real (h ⁻¹' {h (y x)}))) μ)
    {f : Ω → ℝ} (intf : Integrable f μ)
    (score : ∀ᵐ x ∂μ, f x ≤ -Real.log ((condDistrib (j ∘ y) s μ (s x)).real {j (y x)})) :
    (∫ x, f x ∂μ) ≤ (∫ x, -Real.log ((κ (s x)).real (j ⁻¹' {j (y x)})) ∂μ)-
      (∫ x, -Real.log ((κ (s x)).real (h ⁻¹' {h (y x)})) ∂μ)+m := by
  exact reference_output_cell_bound_on_covered_scores μ ms my mj mh κ refines v mv positive ij ih
    intf (cover.mono (fun _ h => Or.inr h)) score

/-- If the data give m candidates for the coarse output cell, the
expected score of the realised fine cell given all the data costs at
most the unconditional entropy increment plus m nats. -/
theorem conditional_output_cell_bound {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {j h : Ω → ℤ}
    (ms : Measurable s) (mj : Measurable j) (mh : Measurable h)
    {parent : ℤ → ℤ} (refines : ∀ x, parent (j x)=h x) {m : ℕ}
    (v : Fin m → S → ℤ) (mv : ∀ i, Measurable (v i))
    (cover : ∀ᵐ x ∂μ, ∃ i, v i (s x)=h x)
    (ij : Integrable (fun x => -Real.log (μ.real (j ⁻¹' {j x}))) μ)
    (ih : Integrable (fun x => -Real.log (μ.real (h ⁻¹' {h x}))) μ)
    {f : Ω → ℝ} (intf : Integrable f μ)
    (score : ∀ᵐ x ∂μ, f x ≤ -Real.log ((condDistrib j s μ (s x)).real {j x})) :
    (∫ x, f x ∂μ) ≤ observationEntropy μ j-observationEntropy μ h+m := by
  exact reference_output_cell_bound μ ms measurable_id mj mh (Kernel.const S μ) refines v mv cover (output_atom_positive μ mj) ij ih intf score

/-- The normalized orthogonal projection of any dyadic square meets
at most five candidate cells of the output grid, uniformly over slopes. -/
theorem translated_output_candidates (a : ℝ) (u o : Fin 2 → ℝ) (k : ℕ) :
    let B := Real.sqrt (1+a^2)
    let cell := translatedCell o u k
    let j := ⌊(a*(cell 0:ℝ)+(cell 1:ℝ))/B+(2:ℝ)^k*((a*o 0+o 1)/B)⌋
    ∃ i : Fin 5, j+i.val-2=⌊(2:ℝ)^k*((a*u 0+u 1)/B)⌋ := by
  intro B cell j
  have bpos : 0<B := Real.sqrt_pos.2 (by positivity)
  have sq : B^2=1+a^2 := Real.sq_sqrt (by positivity)
  have aB : |a|≤B := by nlinarith [sq_abs a,abs_nonneg a]
  have oB : 1≤B := by nlinarith [sq_nonneg a]
  let r (i : Fin 2) := Int.fract ((2:ℝ)^k*(u i-o i))
  have decomp i : (2:ℝ)^k*(u i-o i)=r i+(cell i:ℝ) := by simpa [r,cell,translatedCell] using (Int.fract_add_floor ((2:ℝ)^k*(u i-o i))).symm
  let x := (a*(cell 0:ℝ)+(cell 1:ℝ))/B+(2:ℝ)^k*((a*o 0+o 1)/B)
  let y := (2:ℝ)^k*((a*u 0+u 1)/B)
  have eq : y-x=(a*r 0+r 1)/B := by
    dsimp [x,y]; field_simp [bpos.ne']; linear_combination a * decomp 0 + decomp 1
  have absr i : |r i|≤1 := by rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  have close : |y-x|≤2 := by
    rw [eq,abs_div,abs_of_pos bpos]; apply (div_le_iff₀ bpos).2
    have ar := abs_add_le (a*r 0) (r 1); rw [abs_mul] at ar
    nlinarith [mul_le_mul_of_nonneg_left (absr 0) (abs_nonneg a),absr 1]
  have lo : x≤y+2 := by linarith [(abs_le.mp close).1]
  have hi : y≤x+2 := by linarith [(abs_le.mp close).2]
  have lf := Int.floor_le_floor lo
  have uf := Int.floor_le_floor hi
  rw [Int.floor_add_ofNat] at lf uf
  let i := (⌊y⌋-⌊x⌋+2).toNat
  have lt : i<5 := by dsimp [i]; omega
  exact ⟨⟨i,lt⟩,by change ⌊x⌋+(i:ℤ)-2=⌊y⌋; dsimp [i]; omega⟩

theorem planar_output_candidates (a : ℝ) (u : Fin 2 → ℝ) (k : ℕ) :
    let B := Real.sqrt (1+a^2)
    let cell := translatedCell 0 u k
    let j := ⌊(a*(cell 0:ℝ)+(cell 1:ℝ))/B⌋
    ∃ i : Fin 5, j+i.val-2=⌊(2:ℝ)^k*((a*u 0+u 1)/B)⌋ := by simpa using translated_output_candidates a u 0 k

end Takagi
