import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Entropy of a translated grid in terms of clipped small-ball information.
The error is uniform in the grid translation and mesh for probabilities on
a fixed bounded interval. Entropy is measured with natural logarithms. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

/-- Address in the half-open grid with translation a and mesh r. -/
def scalarGridIndex (a r y : ℝ) : ℤ := ⌊(y-a)/r⌋

def scalarGridCell (a r : ℝ) (i : ℤ) := scalarGridIndex a r ⁻¹' {i}

def scalarGridEntropy (μ : Measure ℝ) (a r : ℝ) : ℝ :=
  ∫ y, -Real.log (μ.real (scalarGridCell a r (scalarGridIndex a r y))) ∂μ

def clippedBallInfo (μ : Measure ℝ) (r y : ℝ) : ℝ :=
  min (-Real.log r) (-Real.log (μ.real (ball y r)))

private theorem grid_meas (a r : ℝ) (i : ℤ) : MeasurableSet (scalarGridCell a r i) :=
  (Int.measurable_floor.comp ((measurable_id.sub_const a).div_const r)) (measurableSet_singleton i)

private theorem clipped_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable (clippedBallInfo μ r) := by
  let κ := Kernel.const ℝ μ
  have B : MeasurableSet {p : ℝ × ℝ | dist p.2 p.1 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have m : Measurable (fun y => μ (ball y r)) := Kernel.measurable_kernel_prodMk_left (κ := κ) B
  exact measurable_const.min (Real.measurable_log.comp m.ennreal_toReal).neg

theorem clippedBallInfo_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0<r) (h1 : r≤1) (y : ℝ) :
    0 ≤ clippedBallInfo μ r y ∧ clippedBallInfo μ r y ≤ -Real.log r := by
  refine ⟨le_min (neg_nonneg.2 (Real.log_nonpos hr.le h1)) (neg_nonneg.2 ?_),min_le_left _ _⟩
  apply Real.log_nonpos measureReal_nonneg
  exact (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one

theorem clippedBallInfo_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0<r) (h1 : r≤1) :
    Integrable (clippedBallInfo μ r) μ := by
  apply (integrable_const (-Real.log r)).mono' (clipped_meas μ r).aestronglyMeasurable
  exact Eventually.of_forall fun y => by simpa [Real.norm_eq_abs,abs_of_nonneg (clippedBallInfo_bounds μ hr h1 y).1]
    using (clippedBallInfo_bounds μ hr h1 y).2

private theorem scalar_grid_neighbors {a r : ℝ} (hr : 0<r) (y : ℝ) :
    let i := scalarGridIndex a r y
    scalarGridCell a r i ⊆ ball y r ∧
      ball y r ⊆ (scalarGridCell a r (i-1) ∪ scalarGridCell a r i) ∪ scalarGridCell a r (i+1) := by
  intro i
  have floor_bounds (z : ℝ) :
      a+r*(scalarGridIndex a r z:ℝ) ≤ z ∧ z < a+r*((scalarGridIndex a r z:ℝ)+1) := by
    have l := (le_div_iff₀ hr).1 (Int.floor_le ((z-a)/r))
    have u := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one ((z-a)/r))
    change _ ≤ _ ∧ _ < _
    dsimp [scalarGridIndex]; constructor <;> linarith
  constructor
  · intro z hz
    change scalarGridIndex a r z = i at hz
    have b := floor_bounds z
    rw [hz] at b
    change |z-y| < r
    have by' := floor_bounds y
    change a+r*(i:ℝ)≤y ∧ y<a+r*((i:ℝ)+1) at by'
    exact abs_lt.2 ⟨by linarith [b.1,by'.2],by linarith [b.2,by'.1]⟩
  · intro z hz
    change |z-y| < r at hz
    obtain ⟨lo,hi⟩ := abs_lt.1 hz
    have u : (z-a)/r ≤ (y-a)/r+1 := by rw [←div_self hr.ne',←add_div]; exact (div_le_div_iff_of_pos_right hr).2 (by linarith)
    have l : (y-a)/r ≤ (z-a)/r+1 := by rw [←div_self hr.ne',←add_div]; exact (div_le_div_iff_of_pos_right hr).2 (by linarith)
    have hu := Int.floor_le_floor u
    have hl := Int.floor_le_floor l
    rw [Int.floor_add_one] at hu hl
    change (⌊(z-a)/r⌋=⌊(y-a)/r⌋-1 ∨ ⌊(z-a)/r⌋=⌊(y-a)/r⌋) ∨ ⌊(z-a)/r⌋=⌊(y-a)/r⌋+1
    omega

private theorem grid_mass_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] (a r : ℝ) (S : Finset ℤ) (j : ℤ) :
    (∑ i ∈ S, μ.real (scalarGridCell a r (i+j))) ≤ 1 := by
  rw [←measureReal_univ_eq_one (μ := μ)]
  apply sum_measureReal_le_measureReal_univ (fun _ _ => grid_meas ..)
  intro x hx y hy hxy
  exact Set.disjoint_left.2 fun z hz₁ hz₂ => hxy (add_right_cancel
    ((show scalarGridIndex a r z=x+j from hz₁).symm.trans hz₂))

private theorem scalar_log_error {p m N r : ℝ} (hp : 0<p) (pm : p≤m) (mn : m≤N) (hr : 0<r) :
    0 ≤ -Real.log p - min (-Real.log r) (-Real.log m) ∧
    -Real.log p - min (-Real.log r) (-Real.log m) ≤ (N+r)/p := by
  have hm := hp.trans_le pm
  constructor
  · apply sub_nonneg.2; exact (min_le_right _ _).trans (neg_le_neg (Real.log_le_log hp pm))
  · rcases le_total (-Real.log r) (-Real.log m) with hcut | hcut
    · rw [min_eq_left hcut]
      have h := Real.log_le_self (div_nonneg hr.le hp.le)
      rw [Real.log_div hr.ne' hp.ne'] at h
      linarith [div_le_div_of_nonneg_right (show r≤N+r by linarith) hp.le]
    · rw [min_eq_right hcut]
      have h := Real.log_le_self (div_nonneg hm.le hp.le)
      rw [Real.log_div hm.ne' hp.ne'] at h
      linarith [div_le_div_of_nonneg_right (show m≤N+r by linarith) hp.le]

/-- The expected information of the actual grid cell differs from clipped
ball information by at most 2R+5 nats, independently of the grid origin.
The comparison includes atoms on all grid boundaries. -/
theorem translated_grid_entropy_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R r : ℝ} (hR : 0≤R) (support : ∀ᵐ y ∂μ, y∈Icc (-R) R) (a : ℝ) (hr : 0<r) (h1 : r≤1) :
    0 ≤ scalarGridEntropy μ a r - ∫ y, clippedBallInfo μ r y ∂μ ∧
    scalarGridEntropy μ a r - ∫ y, clippedBallInfo μ r y ∂μ ≤ 2*R+5 := by
  classical
  let f := scalarGridIndex a r
  let D := scalarGridCell a r
  let p (i : ℤ) := μ.real (D i)
  let N (i : ℤ) := p (i-1) + p i + p (i+1)
  let S := Finset.Icc (f (-R)) (f R)
  let info (y : ℝ) := -Real.log (p (f y))
  let diff (y : ℝ) := info y - clippedBallInfo μ r y
  let total (y : ℝ) := ∑ i ∈ S, (D i).indicator (fun _ => (N i+r)/p i) y
  have mono : Monotone f := fun _ _ h => Int.floor_le_floor (div_le_div_of_nonneg_right (sub_le_sub_right h a) hr.le)
  have size : (S.card:ℝ)*r ≤ 2*R+2 := by
    have c := Int.card_Icc_of_le _ _ (show f (-R) ≤ f R+1 by linarith [mono (show -R≤R by linarith)])
    have ce : (S.card:ℝ)=(f R:ℝ)+1-(f (-R):ℝ) := by exact_mod_cast c
    have lo := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one ((-R-a)/r))
    have hi := (le_div_iff₀ hr).1 (Int.floor_le ((R-a)/r))
    rw [ce]; dsimp [f,scalarGridIndex]; nlinarith
  have good : ∀ᵐ y ∂μ, f y∈S ∧ 0<p (f y) := by
    have nz : ∀ᵐ y ∂μ, ∀ i : ℤ, y∈D i → μ (D i) ≠ 0 := by
      rw [ae_all_iff]; intro i
      by_cases h : μ (D i)=0
      · exact (measure_zero_iff_ae_nmem.mp h).mono fun _ n h' => (n h').elim
      · exact Eventually.of_forall fun _ _ => h
    filter_upwards [support,nz] with y hy h
    exact ⟨Finset.mem_Icc.2 ⟨mono hy.1,mono hy.2⟩,ENNReal.toReal_pos (h (f y) rfl) (measure_ne_top _ _)⟩
  have bound : ∀ᵐ y ∂μ, 0≤diff y ∧ diff y ≤ total y := by
    filter_upwards [good] with y hy
    have covers := scalar_grid_neighbors (a := a) hr y
    have lo : p (f y) ≤ μ.real (ball y r) := measureReal_mono covers.1
    have hi : μ.real (ball y r) ≤ N (f y) := (measureReal_mono covers.2).trans
      ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _))
    have eq : total y = (N (f y)+r)/p (f y) := by
      simp [total,D,scalarGridCell,Set.indicator,hy.1,f,Finset.sum_ite_eq']
    rw [eq]; exact scalar_log_error hy.2 lo hi hr
  have mt (i : ℤ) := grid_meas a r i
  have it : Integrable total μ := integrable_finset_sum _ (fun i _ => (integrable_const _).indicator (mt i))
  have mi : Measurable info := Real.measurable_log.comp
    ((measurable_of_countable (f := p)).comp (Int.measurable_floor.comp ((measurable_id.sub_const a).div_const r))) |>.neg
  have idiff : Integrable diff μ := it.mono' ((mi.sub (clipped_meas μ r)).aestronglyMeasurable)
    (bound.mono (fun y h => by simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2))
  have ic := clippedBallInfo_integrable μ hr h1
  have ii : Integrable info μ := by
    have he : diff + clippedBallInfo μ r = info := funext (fun y => sub_add_cancel _ _)
    rw [←he]; exact idiff.add ic
  have each (i : ℤ) : (∫ y, (D i).indicator (fun _ => (N i+r)/p i) y ∂μ) ≤ N i+r := by
    rw [integral_indicator (mt i),setIntegral_const,smul_eq_mul]
    change p i * ((N i+r)/p i) ≤ _
    by_cases h : p i = 0
    · have nn (j : ℤ) : 0≤p j := ENNReal.toReal_nonneg
      simp only [h,zero_mul]; dsimp [N]; linarith [nn (i-1),nn i,nn (i+1)]
    · exact le_of_eq (by field_simp)
  have sumN : (∑ i ∈ S, (N i+r)) ≤ 2*R+5 := by
    simp only [N,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have left := grid_mass_sum μ a r S (-1)
    have mid := grid_mass_sum μ a r S 0
    have right := grid_mass_sum μ a r S 1
    simp only [add_zero] at mid
    change (∑ i ∈ S, p (i-1)) ≤ 1 at left
    change (∑ i ∈ S, p i) ≤ 1 at mid
    change (∑ i ∈ S, p (i+1)) ≤ 1 at right
    linarith
  change 0 ≤ (∫ y, info y ∂μ) - _ ∧ (∫ y, info y ∂μ) - _ ≤ _
  rw [←integral_sub ii ic]
  refine ⟨integral_nonneg_of_ae (bound.mono fun _ h => h.1),(integral_mono_ae idiff it (bound.mono fun _ h => h.2)).trans ?_⟩
  change (∫ y, ∑ i ∈ S, (D i).indicator (fun _ => (N i+r)/p i) y ∂μ) ≤ _
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (mt i))]
  exact (Finset.sum_le_sum (fun i _ => each i)).trans sumN

theorem scalarGridEntropy_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {R r : ℝ} (hR : 0≤R)
    (supp : ∀ᵐ y ∂μ, y∈Icc (-R) R) (a : ℝ) (hr : 0<r) (h1 : r≤1) :
    0 ≤ scalarGridEntropy μ a r ∧ scalarGridEntropy μ a r ≤ -Real.log r+(2*R+5) := by
  have e := translated_grid_entropy_error μ hR supp a hr h1
  have B y := clippedBallInfo_bounds μ hr h1 y
  have lo : 0 ≤ ∫ y, clippedBallInfo μ r y ∂μ := integral_nonneg (fun y => (B y).1)
  have hi : (∫ y, clippedBallInfo μ r y ∂μ) ≤ -Real.log r := by
    simpa using integral_mono (clippedBallInfo_integrable μ hr h1) (integrable_const _) (fun y => (B y).2)
  constructor <;> linarith [e.1,e.2]

/-- The entropy remains measurable when both the probability law and the
origin of the grid depend on the state. -/
theorem measurable_scalarGridEntropy {S : Type*} [MeasurableSpace S] (κ : Kernel S ℝ) [IsMarkovKernel κ]
    {a : S → ℝ} (ma : Measurable a) (r : ℝ) :
    Measurable (fun s => scalarGridEntropy (κ s) (a s) r) := by
  let K : Kernel (S × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  let index (p : S × ℝ) := scalarGridIndex (a p.1) r p.2
  have mi : Measurable index := Int.measurable_floor.comp ((measurable_snd.sub (ma.comp measurable_fst)).div_const r)
  have both : MeasurableSet {v : (S × ℝ) × ℝ | index (v.1.1,v.2)=index v.1} :=
    measurableSet_eq_fun (mi.comp (measurable_fst.fst.prodMk measurable_snd)) (mi.comp measurable_fst)
  have mass : Measurable (fun p : S × ℝ => κ p.1 (scalarGridCell (a p.1) r (index p))) :=
    Kernel.measurable_kernel_prodMk_left (κ := K) both
  exact (Real.measurable_log.comp mass.ennreal_toReal).neg.stronglyMeasurable.integral_kernel_prod_right'.measurable

end Takagi
