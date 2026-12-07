import Takagi.ConjugateWindowComparison
import Takagi.ProjectedWindow

/-! A finite list for the coarse scalar output address in a genuine
sampled grid cell. Its prediction uses only the phase, cell indices and
origin. On bounded derivative slices the list length is independent of
the output depth, of the prefix and of the choice of grid origin. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

/-- Predicted output address obtained from the lower left corner of the
observed planar cell by evaluating the external correction there. -/
def externalCornerAddress (F : ℝ → ℝ) (o : Fin 2 → ℝ) (k : ℕ) (i : Fin 2 → ℤ) : ℤ :=
  let q := (2:ℝ)^k
  ⌊q*(o 1+(i 1:ℝ)/q+F (o 0+(i 0:ℝ)/q))⌋

theorem differentiable_external_output_candidates {F : ℝ → ℝ} {a : ℝ}
    (u : Fin 2 → ℝ) (der : HasDerivAt F a (u 0)) {m : ℕ} (size : |a|≤m) :
    ∀ᶠ k : ℕ in atTop, ∀ o : Fin 2 → ℝ,
      let i := translatedCell o u k
      let j := externalCornerAddress F o k i
      ∃ s : Fin (2*(m+2)+1), j+(s:ℕ)-(m+2:ℕ)=⌊(2:ℝ)^k*(u 1+F (u 0))⌋ := by
  let x := u 0
  have H : Tendsto (fun h => h⁻¹*(F (x+h)-F x)) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    simpa only [smul_eq_mul] using der.tendsto_slope_zero
  obtain ⟨d,hd,near⟩ := Metric.tendsto_nhdsWithin_nhds.1 H 1 zero_lt_one
  have diff {h : ℝ} (hh : |h|<d) : |F (x+h)-F x| ≤ ((m:ℝ)+1)*|h| := by
    by_cases hz : h=0
    · simp [hz]
    have lt := near (show h ∈ ({0}ᶜ : Set ℝ) from hz) (by simpa [Real.dist_eq] using hh)
    rw [Real.dist_eq] at lt
    have bd : |h⁻¹*(F (x+h)-F x)| ≤ (m:ℝ)+1 := by
      have t := abs_add_le (h⁻¹*(F (x+h)-F x)-a) a
      rw [sub_add_cancel] at t
      linarith
    rwa [abs_mul,abs_inv,←div_eq_inv_mul,div_le_iff₀ (abs_pos.mpr hz)] at bd
  have ev := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹)
    (by norm_num : (2:ℝ)⁻¹<1)).eventually_lt_const hd
  filter_upwards [ev] with k hk
  intro o i j
  let q := (2:ℝ)^k
  have qp : 0<q := by dsimp [q]; positivity
  let corner (n : Fin 2) := o n+(i n:ℝ)/q
  have coord (n : Fin 2) : |corner n-u n| ≤ q⁻¹ := by
    have f1 := Int.floor_le (q*(u n-o n))
    have f2 := Int.lt_floor_add_one (q*(u n-o n))
    change (i n:ℝ)≤_ at f1
    change _ < (i n:ℝ)+1 at f2
    have eq : corner n-u n=((i n:ℝ)-q*(u n-o n))/q := by dsimp [corner]; field_simp; ring
    rw [eq,abs_div,abs_of_pos qp,←one_div,div_le_div_iff_of_pos_right qp]
    exact abs_le.2 ⟨by linarith,by linarith⟩
  have invsmall : q⁻¹<d := by simpa only [q,inv_pow] using hk
  have loc := diff ((coord 0).trans_lt invsmall)
  have ex : x+(corner 0-u 0)=corner 0 := by dsimp only [x]; ring
  rw [ex] at loc
  have osc : |F (corner 0)-F (u 0)| ≤ ((m:ℝ)+1)*q⁻¹ :=
    loc.trans (mul_le_mul_of_nonneg_left (coord 0) (by positivity))
  let p := q*(corner 1+F (corner 0))
  let y := q*(u 1+F (u 0))
  have delta : |p-y| ≤ (m:ℝ)+2 := calc
    _ = q*|(corner 1-u 1)+(F (corner 0)-F (u 0))| := by
      rw [←abs_of_pos qp,←abs_mul]; congr 1; dsimp [p,y]; ring
    _ ≤ q*(q⁻¹+((m:ℝ)+1)*q⁻¹) :=
      mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (coord 1) osc)) qp.le
    _ = _ := by field_simp; ring
  let M := (m+2:ℕ)
  have pm : (M:ℝ)=m+2 := by simp [M]
  have low : p ≤ y+(M:ℤ) := by push_cast; rw [pm]; linarith [(abs_le.1 delta).2]
  have high : y ≤ p+(M:ℤ) := by push_cast; rw [pm]; linarith [(abs_le.1 delta).1]
  have lo := Int.floor_le_floor low
  have hi := Int.floor_le_floor high
  rw [Int.floor_add_intCast] at lo hi
  let s := (⌊y⌋-⌊p⌋+(M:ℤ)).toNat
  have ok : s<2*(m+2)+1 := by dsimp [s,M] at *; omega
  exact ⟨⟨s,ok⟩,by change ⌊p⌋+(s:ℤ)-(M:ℤ)=⌊y⌋; dsimp [s]; omega⟩

/-- Physical derivative of the height difference at a sampled horizontal input. -/
theorem golden_sampled_derivative_for_law {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws goldenRatio) :
    let b := goldenRatio
    let c := goldenConj
    let μ := (η : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∀ᵐ p ∂μ.prod ν,
        let V := p.1
        let x := p.2
        let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
        let F t := torusHeight b lam (V+T) t-torusHeight b lam V t
        HasDerivAt F (A (V+translationOrbit b x,w)) x) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) := by
  intro b c μ
  obtain ⟨A,mA,der,support⟩ := golden_stationary_external_derivative hs h1 η stat
  refine ⟨A,mA,?_,support⟩
  intro w hw ν prob
  have tr := translated_phase_sampling b η stat ν
  filter_upwards [tr.quasiMeasurePreserving.ae (der w hw)] with p H
  rcases p with ⟨V,x⟩
  intro _ _ T F
  let W := V+translationOrbit b x
  let a := A (W,w)
  let f h := torusHeight b lam (W+T) h-torusHeight b lam W h
  change HasDerivAt f a 0 at H
  have inc (h : ℝ) : f h=F (x+h)-F x := by
    dsimp only [f,W,F]
    rw [add_right_comm V (translationOrbit b x) T,torus_recenter one_lt_gold hs h1,
      torus_recenter one_lt_gold hs h1]; ring
  apply hasDerivAt_iff_tendsto_slope_zero.2
  change Tendsto (fun h : ℝ => h⁻¹ • (F (x+h)-F x)) (𝓝[≠] 0) (𝓝 a)
  simpa only [zero_add,inc,add_zero,sub_self,sub_zero] using H.tendsto_slope_zero

theorem golden_sampled_external_derivative {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let c := goldenConj
    let μ := (physicalHaar b : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∀ᵐ p ∂μ.prod ν,
        let V := p.1
        let x := p.2
        let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
        let F t := torusHeight b lam (V+T) t-torusHeight b lam V t
        HasDerivAt F (A (V+translationOrbit b x,w)) x) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) :=
  golden_sampled_derivative_for_law hs h1 (physicalHaar goldenRatio) (physicalHaar_stationary one_lt_gold)

/-- The output being predicted is the actual perturbed height. At almost
every sampled graph point the candidate list covers its scalar address
at every sufficiently fine scale, simultaneously for all grid origins. -/
theorem golden_coarse_output_cover {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let c := goldenConj
    let μ := (physicalHaar b : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∀ᵐ p ∂μ.prod ν,
        let V := p.1
        let x := p.2
        let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
        let F t := torusHeight b lam (V+T) t-torusHeight b lam V t
        let u := planarCoordinates (x,torusHeight b lam V x)
        ∀ m : ℕ, |A (V+translationOrbit b x,w)|≤m →
          ∀ᶠ k : ℕ in atTop, ∀ o : Fin 2 → ℝ, ∃ s : Fin (2*(m+2)+1),
            externalCornerAddress F o k (translatedCell o u k)+(s:ℕ)-(m+2:ℕ)=
              ⌊(2:ℝ)^k*torusHeight b lam (V+T) x⌋) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) := by
  intro b c μ
  obtain ⟨A,mA,der,support⟩ := golden_sampled_external_derivative hs h1
  refine ⟨A,mA,?_,support⟩
  intro w hw ν prob
  filter_upwards [der w hw ν] with p H
  rcases p with ⟨V,x⟩
  intro _ _ T F u m hm
  have localDer : HasDerivAt F (A (V+translationOrbit b x,w)) (u 0) := H
  have add : u 1+F (u 0)=torusHeight b lam (V+T) x := by
    change torusHeight b lam V x+(torusHeight b lam (V+T) x-torusHeight b lam V x)=_; ring
  simpa only [add] using differentiable_external_output_candidates u localDer hm

/-- For any recorded prefix, a possibly imperfect predictor of the coarse
scalar address bounds the actual clipped conditional fine-cell information.
The only extra cost of a miss is the clipping level times its probability. -/
theorem conditional_fine_information_with_misses {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Ω → S} {Y : Ω → ℝ} (ms : Measurable s) (my : Measurable Y)
    (κ : Kernel S ℝ) [IsMarkovKernel κ] (k l m : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {predict : S → ℤ} (mp : Measurable predict)
    (nz : ∀ᵐ x ∂μ, κ (s x) (scalarAddress (k+l) ⁻¹' {scalarAddress (k+l) (Y x)}) ≠ 0)
    (it : ∀ n, Integrable (fun x => scalarCellInfo (κ (s x)) n (Y x)) μ) :
    let j x := scalarAddress (k+l) (Y x)
    let score x := min L (-Real.log ((condDistrib j s μ (s x)).real {j x}))
    let cover := {x | ∃ i : Fin (2*m+1), predict (s x)+(i:ℕ)-(m:ℤ)=scalarAddress k (Y x)}
    let J n := ∫ x, scalarCellInfo (κ (s x)) n (Y x) ∂μ
    (∫ x, score x ∂μ) ≤ J (k+l)-J k+(2*m+1:ℕ)+L*μ.real coverᶜ := by
  classical
  intro j score cover J
  let v (i : Fin (2*m+1)) (z : S) := predict z+(i:ℕ)-(m:ℤ)
  have mv i : Measurable (v i) := (mp.add_const _).sub_const _
  have mj : Measurable j := (measurable_scalarAddress _).comp my
  have mc : MeasurableSet cover := by
    change MeasurableSet {x | ∃ i, v i (s x)=scalarAddress k (Y x)}
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion (fun i => measurableSet_eq_fun ((mv i).comp ms) ((measurable_scalarAddress k).comp my))
  let C := condDistrib j s μ
  have meas : Measurable (fun z : S × ℤ => C z.1 {z.2}) :=
    measurable_from_prod_countable (fun i => C.measurable_coe (measurableSet_singleton i))
  have mscore : Measurable score := measurable_const.min
    (Real.measurable_log.comp (meas.ennreal_toReal.comp (ms.prodMk mj))).neg
  have nonneg x : 0 ≤ -Real.log ((C (s x)).real {j x}) := by
    apply neg_nonneg.mpr; apply Real.log_nonpos measureReal_nonneg
    exact (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one
  have iScore : Integrable score μ := (integrable_const L).mono' mscore.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hL (nonneg x) : 0≤score x)]
      exact min_le_left ..)
  have result := reference_output_cell_bound_on_covered_scores μ ms my (measurable_scalarAddress (k+l))
    (measurable_scalarAddress k) κ (parent := fun z => z/(2:ℤ)^l) (fun x => by
      have H := translatedCell_parent (Nat.le_add_right k l) (0 : Fin 1 → ℝ) (fun _ => x) (0:Fin 1)
      simpa only [translatedCell,Pi.zero_apply,sub_zero,Nat.add_sub_cancel_left] using H)
    v mv nz (it _) (it _) (iScore.indicator mc)
    (ae_of_all _ fun x => by by_cases h : x ∈ cover
                             · exact Or.inr h
                             · exact Or.inl (by simp [Set.indicator_of_not_mem h]))
    (ae_of_all _ fun x => by by_cases h : x ∈ cover
                             · rw [Set.indicator_of_mem h]; exact min_le_right ..
                             · rw [Set.indicator_of_not_mem h]; exact nonneg x)
  rw [integral_indicator mc] at result
  have rem : (∫ x in coverᶜ, score x ∂μ) ≤ L*μ.real coverᶜ := by
    have H := integral_mono (μ := μ.restrict coverᶜ) iScore.integrableOn (integrable_const L)
      (fun x => min_le_left L (-Real.log ((C (s x)).real {j x})))
    simpa [Measure.real,mul_comm] using H
  rw [←integral_add_compl mc iScore]
  exact add_le_add result rem

end Takagi
