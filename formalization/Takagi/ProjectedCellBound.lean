import Takagi.ConditionalLikelihood
import Takagi.PlanarProjection

/-! Conditional information of a fine output cell. The observed input
state may contain arbitrary additional prefix data. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem atom_positive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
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
    exact Eventually.of_forall fun a => atom_positive (P a) measurable_id
  rw [compProd_map_condDistrib mj.aemeasurable] at g
  exact (ae_map_iff (ms.prodMk mj).aemeasurable (mg (measurableSet_singleton 0)).compl).1 g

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
  classical
  let K := condDistrib j s μ
  let B := condDistrib j h μ
  let q (i : Fin m) := B.comap (v i) (mv i)
  let R (i : Fin m) (x : Ω) := ((q i (s x) {j x})/(K (s x) {j x})).toReal
  have rc (i : Fin m) : Integrable (R i) μ ∧ ∫ x, R i x ∂μ ≤ 1 :=
    conditional_likelihood_bound μ ms mj K (q i) (compProd_map_condDistrib mj.aemeasurable).symm
  let cost (g : Ω → ℤ) (x : Ω) := -Real.log (μ.real (g ⁻¹' {g x}))
  have d : ∀ᵐ x ∂μ, f x ≤ cost j x-cost h x+∑ i, R i x := by
    filter_upwards [score,cover,atom_positive μ mh,atom_positive μ mj,conditional_atom_positive μ ms mj] with x fx hx hc hf hp
    obtain ⟨i,hi⟩ := hx
    have hc' : μ.map h {h x}≠0 := by rwa [Measure.map_apply mh (measurableSet_singleton _)]
    have cut : (fun y => (h y,j y)) ⁻¹' ({h x} ×ˢ {j x})=j ⁻¹' {j x} := by
      ext y; change (h y=h x ∧ j y=j x) ↔ _
      exact ⟨And.right,fun e => ⟨(refines y).symm.trans ((congrArg parent e).trans (refines x)),e⟩⟩
    have weight : q i (s x) {j x} = (μ (h ⁻¹' {h x}))⁻¹*μ (j ⁻¹' {j x}) := by
      change B (v i (s x)) {j x}=_
      rw [hi,condDistrib_apply_of_ne_zero mj _ hc',Measure.map_apply mh (measurableSet_singleton _),
        Measure.map_apply (mh.prodMk mj) ((measurableSet_singleton _).prod (measurableSet_singleton _)),cut]
    have ppos := ENNReal.toReal_pos hp (measure_ne_top _ _)
    have hpos := ENNReal.toReal_pos hc (measure_ne_top _ _)
    have fpos := ENNReal.toReal_pos hf (measure_ne_top _ _)
    have qpos : 0<(q i (s x) {j x}).toReal := by rw [weight,ENNReal.toReal_mul,ENNReal.toReal_inv]; positivity
    have lr := Real.log_le_self (div_nonneg qpos.le ppos.le)
    rw [Real.log_div qpos.ne' ppos.ne'] at lr
    have c : Real.log (q i (s x) {j x}).toReal = -(cost j x-cost h x) := by
      rw [weight,ENNReal.toReal_mul,ENNReal.toReal_inv,Real.log_mul (inv_ne_zero hpos.ne') fpos.ne',Real.log_inv]
      dsimp [cost,Measure.real]; ring
    have same : R i x=(q i (s x) {j x}).toReal/(K (s x) {j x}).toReal := ENNReal.toReal_div ..
    have total : R i x ≤ ∑ a, R a x := Finset.single_le_sum (f := fun a => R a x) (fun a _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    rw [←same,c] at lr
    change f x ≤ -Real.log (K (s x) {j x}).toReal at fx
    linarith
  have ir := integrable_finset_sum Finset.univ (fun i _ => (rc i).1)
  have bd := integral_mono_ae intf ((ij.sub ih).add ir) d
  change (∫ x, f x ∂μ) ≤ ∫ x, (cost j x-cost h x)+(∑ i, R i x) ∂μ at bd
  have ip : Integrable (fun x => cost j x-cost h x) μ := ij.sub ih
  rw [integral_add ip ir,integral_sub ij ih,integral_finset_sum _ (fun i _ => (rc i).1)] at bd
  exact bd.trans (add_le_add_left (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (rc i).2)) _)

/-- The normalized orthogonal projection of any dyadic square meets
at most five candidate cells of the output grid, uniformly over slopes. -/
theorem planar_output_candidates (a : ℝ) (u : Fin 2 → ℝ) (k : ℕ) :
    let B := Real.sqrt (1+a^2)
    let cell := translatedCell 0 u k
    let j := ⌊(a*(cell 0:ℝ)+(cell 1:ℝ))/B⌋
    ∃ i : Fin 5, j+i.val-2=⌊(2:ℝ)^k*((a*u 0+u 1)/B)⌋ := by
  intro B cell j
  have bpos : 0<B := Real.sqrt_pos.2 (by positivity)
  have sq : B^2=1+a^2 := Real.sq_sqrt (by positivity)
  have aB : |a|≤B := by nlinarith [sq_abs a,abs_nonneg a]
  have oB : 1≤B := by nlinarith [sq_nonneg a]
  let r (i : Fin 2) := Int.fract ((2:ℝ)^k*u i)
  have decomp i : (2:ℝ)^k*u i=r i+(cell i:ℝ) := by simpa [r,cell,translatedCell] using (Int.fract_add_floor ((2:ℝ)^k*u i)).symm
  let x := (a*(cell 0:ℝ)+(cell 1:ℝ))/B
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

end Takagi
