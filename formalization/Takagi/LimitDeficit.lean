import Takagi.ComponentDeficit
import Takagi.PlanarProjection

/-! Continuity of the realised block deficit at adapted, boundary-free laws. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

def blockDeficit (t : ℝ) (l : ℕ) (p : PlanarPair) : ℝ :=
  max 0 (t-cellInformation (dyadicWord l) p/((l:ℝ)*Real.log 2))

theorem measurable_blockDeficit (t : ℝ) (l : ℕ) : Measurable (blockDeficit t l) := by
  let W := dyadicWord (d := 2) l
  have mw := measurable_dyadicWord 2 l
  have m : Measurable (fun p : PlanarLaw × (Fin l → Fin 2 → Fin 3) => p.1.val (W ⁻¹' {p.2})) :=
    measurable_from_prod_countable fun j => resampleLaw.measurable_coe (mw (measurableSet_singleton j))
  exact measurable_const.max (measurable_const.sub (((Real.measurable_log.comp
    (m.comp (measurable_fst.prodMk (mw.comp measurable_snd))).ennreal_toReal).neg).div_const _))

theorem blockDeficit_bounds {t : ℝ} (ht : 0≤t) (l : ℕ) (p : PlanarPair) : blockDeficit t l p ∈ Icc 0 t := by
  have mass : p.1.val.real (dyadicWord l ⁻¹' {dyadicWord l p.2}) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one
  exact ⟨le_max_left ..,max_le ht (sub_le_self _ (div_nonneg (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg mass))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))))⟩

private theorem address_locally_constant (l : ℕ) {x : ObservationCube 2} (hx : x ∉ rationalCubeFaces 2) :
    ∀ᶠ y in 𝓝 x, cubeAddress l y=cubeAddress l x := by
  have coord (i : Fin 2) : ∀ᶠ y in 𝓝 x, cubeAddress l y i=cubeAddress l x i := by
    let a : ℝ := 2^l
    have nonint : a*(x i:ℝ) ≠ (⌊a*(x i:ℝ)⌋:ℝ) := by
      intro eq; apply hx
      refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨(⌊a*(x i:ℝ)⌋:ℚ)/(2:ℚ)^l,?_⟩⟩
      change (x i:ℝ)=((_:ℚ):ℝ)
      push_cast; apply (eq_div_iff (by positivity)).2; simpa [a,mul_comm] using eq
    have c : Continuous (fun v : ObservationCube 2 => a*(v i:ℝ)) :=
      continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
    have low := (c.continuousAt (x := x)).eventually (lt_mem_nhds ((Int.floor_le _).lt_of_ne nonint.symm))
    have high := (c.continuousAt (x := x)).eventually (gt_mem_nhds (Int.lt_floor_add_one _))
    filter_upwards [low,high] with y lo hi; exact Int.floor_eq_iff.2 ⟨lo.le,hi⟩
  exact (eventually_all.mpr coord).mono fun _ h => funext h

private theorem address_frontier (l : ℕ) (j : Fin 2 → ℤ) :
    frontier ((cubeAddress l) ⁻¹' {j}) ⊆ rationalCubeFaces 2 := by
  intro x hx; by_contra nf
  have lc := address_locally_constant l nf
  by_cases h : cubeAddress l x=j
  · exact hx.2 (mem_interior_iff_mem_nhds.2 (lc.mono fun _ e => e.trans h))
  · obtain ⟨y,hy,hit⟩ := mem_closure_iff_nhds.1 hx.1 _ lc
    exact h (hy.symm.trans hit)

theorem blockDeficit_continuousAt (t : ℝ) {l : ℕ} (hl : 0<l) (p : PlanarPair)
    (point : p.2 ∉ rationalCubeFaces 2) (faces : p.1.val (rationalCubeFaces 2)=0)
    (pos : p.1.val (dyadicWord l ⁻¹' {dyadicWord l p.2})≠0) : ContinuousAt (blockDeficit t l) p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let j := cubeAddress (n+1) p.2
  let D := cubeAddress (n+1) ⁻¹' {j}
  have bd : p.1.val (frontier D)=0 := measure_mono_null (address_frontier _ _) faces
  have m := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (continuous_fst.tendsto p) bd
  have nz : p.1.val.real D ≠ 0 := (ENNReal.toReal_pos (by rwa [dyadicWord_cell_eq_grid] at pos) (measure_ne_top _ _)).ne'
  have lg := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp m).log nz
  have lim := (tendsto_const_nhds (x := (0:ℝ))).max
    ((tendsto_const_nhds (x := t)).sub (lg.neg.div_const (((n+1:ℕ):ℝ)*Real.log 2)))
  have lc := (continuous_snd.tendsto p).eventually (address_locally_constant (n+1) point)
  unfold blockDeficit cellInformation; simp_rw [dyadicWord_cell_eq_grid]
  apply lim.congr'; filter_upwards [lc] with y hy
  change max 0 (t-(-Real.log (y.1.val D).toReal)/_) = _
  rw [hy]

theorem MarkedSampleLimit.block_deficit {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → Z} (mz : Measurable z)
    {Y : ℕ → Ω → PlanarPair} (my : ∀ n, Measurable (Y n)) {k : ℕ → ℕ} {Q : Kernel Z PlanarPair} [IsMarkovKernel Q]
    (lim : MarkedSampleLimit μ z Y k Q)
    (prop : ∀ᵐ a ∂μ.map z, DyadicCP (Q a) ∧ ∀ᵐ p ∂Q a, p.2 ∉ rationalCubeFaces 2 ∧ p.1.val (rationalCubeFaces 2)=0)
    {t : ℝ} (ht : 0≤t) {l : ℕ} (hl : 0<l) :
    Tendsto (fun n => ∫ x, blockDeficit t l (Y (k n) x) ∂μ) atTop
      (𝓝 (∫ p, blockDeficit t l p.2 ∂(μ.map z ⊗ₘ Q))) := by
  let I := Icc (0:ℝ) t
  let T (p : PlanarPair) : I := ⟨_,blockDeficit_bounds ht l p⟩
  have mt : Measurable T := (measurable_blockDeficit t l).subtype_mk
  have reg : ∀ᵐ a ∂μ.map z, ∀ᵐ p ∂Q a, ContinuousAt T p := by
    filter_upwards [prop] with a ha
    filter_upwards [ha.2,observed_cell_ne_zero _ (measurable_dyadicWord 2 l) ha.1.2.1] with p f nz
    exact tendsto_subtype_rng.2 (blockDeficit_continuousAt t hl p f.1 f.2 nz)
  let f : I →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨Subtype.val,continuous_subtype_val⟩
  simpa only [preimage_univ,Measure.restrict_univ] using lim.map_event μ mz my mt reg MeasurableSet.univ f

end Takagi
