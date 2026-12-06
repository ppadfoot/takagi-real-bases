import Takagi.ScalarGridEntropy

/-! The entropy cost of retaining a horizontal grid coordinate with
bounded range, on top of the observed vertical grid coordinate. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Shannon entropy of the distribution of a countable observation. -/
def observationEntropy {X J : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → J) : ℝ :=
  ∫ x, -Real.log (μ.real (f ⁻¹' {f x})) ∂μ

theorem measurable_observationEntropy {X S J : Type*} [MeasurableSpace X] [MeasurableSpace S]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] (κ : Kernel S X) [IsMarkovKernel κ]
    {f : S × X → J} (mf : Measurable f) :
    Measurable (fun s => observationEntropy (κ s) (fun x => f (s,x))) := by
  let K : Kernel (S × X) X := κ.comap Prod.fst measurable_fst
  have B : MeasurableSet {v : (S × X) × X | f (v.1.1,v.2)=f v.1} :=
    measurableSet_eq_fun_of_countable (mf.comp (measurable_fst.fst.prodMk measurable_snd)) (mf.comp measurable_fst)
  have mass : Measurable (fun p : S × X => κ p.1 ((fun x => f (p.1,x)) ⁻¹' {f p})) :=
    Kernel.measurable_kernel_prodMk_left (κ := K) B
  exact (Real.measurable_log.comp mass.ennreal_toReal).neg.stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- Entropy of an observed pushforward, computed on the source. -/
theorem observationEntropy_map {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] (μ : Measure X)
    {F : X → Y} {g : Y → J} (mF : Measurable F) (mg : Measurable g) :
    observationEntropy (μ.map F) g = observationEntropy μ (g ∘ F) := by
  let info (j : J) := -Real.log ((μ.map F).real (g ⁻¹' {j}))
  have mi : Measurable info := measurable_of_countable info
  change (∫ y, info (g y) ∂μ.map F) = _
  have m : Measurable (fun y => info (g y)) := mi.comp mg
  rw [integral_map mF.aemeasurable m.aestronglyMeasurable]
  apply integral_congr_ae; apply Eventually.of_forall; intro x
  change -Real.log ((μ.map F) (g ⁻¹' {g (F x)})).toReal = _
  rw [Measure.map_apply mF (mg (measurableSet_singleton _))]; rfl

private theorem finite_observation_sum {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → J}
    (mf : Measurable f) (S : Finset J) (hs : ∀ᵐ x ∂μ, f x∈S) (v : J → ℝ) :
    (∫ x, v (f x) ∂μ) = ∑ j ∈ S, μ.real (f ⁻¹' {j}) * v j := by
  classical
  have eq : (fun x => v (f x)) =ᵐ[μ] fun x => ∑ j ∈ S, (f ⁻¹' {j}).indicator (fun _ => v j) x := by
    filter_upwards [hs] with x hx; simp [Set.indicator,hx,Finset.sum_ite_eq']
  rw [integral_congr_ae eq,integral_finset_sum _ (fun j _ => (integrable_const _).indicator (mf (measurableSet_singleton j)))]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_indicator (mf (measurableSet_singleton j)),setIntegral_const,smul_eq_mul]

/-- Retaining a coordinate taking at most |S| values increases entropy
by a nonnegative amount bounded by |S| nats. The bound is uniform in
the number and the weights of the vertical cells. -/
theorem finite_coordinate_entropy_cost {X I J : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → I} {g : X → J}
    (mf : Measurable f) (mg : Measurable g) (S : Finset I) (J₀ : Finset J)
    (hs : ∀ᵐ x ∂μ, f x ∈ S) (hj : ∀ᵐ x ∂μ, g x ∈ J₀) :
    0 ≤ observationEntropy μ (fun x => (f x,g x)) - observationEntropy μ g ∧
    observationEntropy μ (fun x => (f x,g x)) - observationEntropy μ g ≤ S.card := by
  classical
  let F (x : X) := (f x,g x)
  let A := S ×ˢ J₀
  let p (z : I × J) := μ.real (F ⁻¹' {z})
  let q (j : J) := μ.real (g ⁻¹' {j})
  have mF : Measurable F := mf.prodMk mg
  have rangeF : ∀ᵐ x ∂μ, F x ∈ A := hs.and hj |>.mono (fun x hx => Finset.mem_product.2 hx)
  let d (z : I × J) := p z * (-Real.log (p z) + Real.log (q z.2))
  have gap : observationEntropy μ F-observationEntropy μ g = ∑ z ∈ A, d z := by
    rw [observationEntropy,observationEntropy]
    rw [finite_observation_sum μ mF A rangeF (fun z => -Real.log (p z))]
    rw [show (∫ x, -Real.log (μ.real (g ⁻¹' {g x})) ∂μ) = ∑ z ∈ A, p z * (-Real.log (q z.2))
      from finite_observation_sum μ mF A rangeF (fun z => -Real.log (q z.2))]
    rw [←Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro z hz; dsimp [d,p]; ring
  have cmp (z : I × J) : 0≤d z ∧ d z≤q z.2 := by
    have pq : p z ≤ q z.2 := measureReal_mono (fun x (h : F x=z) => congrArg Prod.snd h)
    have nn : 0≤p z := measureReal_nonneg
    rcases eq_or_lt_of_le nn with zero | hp
    · simp [d,←zero,show 0≤q z.2 from measureReal_nonneg]
    · have hq := hp.trans_le pq
      have estimate := mul_le_mul_of_nonneg_left (Real.log_le_self (div_nonneg hq.le hp.le)) hp.le
      rw [Real.log_div hq.ne' hp.ne',show p z * (q z.2/p z) = q z.2 by field_simp [hp.ne']] at estimate
      exact ⟨mul_nonneg hp.le (by linarith [Real.log_le_log hp pq]),by dsimp [d]; nlinarith only [estimate]⟩
  rw [gap]
  refine ⟨Finset.sum_nonneg (fun z _ => (cmp z).1),(Finset.sum_le_sum (fun z (_ : z∈A) => (cmp z).2)).trans ?_⟩
  have sumq : (∑ j ∈ J₀, q j) ≤ 1 := by
    rw [show (∑ j ∈ J₀, q j)=μ.real (g ⁻¹' (J₀ : Set J)) from sum_measureReal_preimage_singleton _ (fun j _ => mg (measurableSet_singleton j))]
    exact (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one
  change (∑ z ∈ S ×ˢ J₀, q z.2) ≤ _
  rw [Finset.sum_product]
  simpa using Finset.sum_le_sum (s := S) (fun _ _ => sumq)

/-- The entropy of a pair of translated grid addresses on a scalar graph. -/
def graphGridEntropy (μ : Measure ℝ) (F : ℝ → ℝ) (a c r h : ℝ) : ℝ :=
  observationEntropy μ (fun x => (scalarGridIndex a r x,scalarGridIndex c h (F x)))

theorem graph_grid_entropy_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {F : ℝ → ℝ} (mF : Measurable F)
    (unit : ∀ᵐ x ∂μ, x∈Icc (0:ℝ) 1) {R : ℝ} (bound : ∀ᵐ x ∂μ, F x∈Icc (-R) R)
    (a c : ℝ) {r h : ℝ} (hr : 0<r) (hh : 0<h) :
    let V := scalarGridEntropy (μ.map F) c h
    (0 ≤ graphGridEntropy μ F a c r h - V ∧ graphGridEntropy μ F a c r h - V ≤ r⁻¹+2) ∧
      scalarGridEntropy μ a r ≤ graphGridEntropy μ F a c r h := by
  intro V
  let f := scalarGridIndex a r
  let g (x : ℝ) := scalarGridIndex c h (F x)
  let S := Finset.Icc (f 0) (f 1)
  let J := Finset.Icc (scalarGridIndex c h (-R)) (scalarGridIndex c h R)
  have mf : Measurable f := Int.measurable_floor.comp ((measurable_id.sub_const a).div_const r)
  have mv : Measurable (scalarGridIndex c h) := Int.measurable_floor.comp ((measurable_id.sub_const c).div_const h)
  have mono {u w : ℝ} (hp : 0<w) : Monotone (scalarGridIndex u w) := fun _ _ e =>
    Int.floor_le_floor (div_le_div_of_nonneg_right (sub_le_sub_right e u) hp.le)
  have hs : ∀ᵐ x ∂μ, f x ∈ S := unit.mono fun _ hx => Finset.mem_Icc.2 ⟨mono hr hx.1,mono hr hx.2⟩
  have hj : ∀ᵐ x ∂μ, g x ∈ J := bound.mono fun _ hx => Finset.mem_Icc.2 ⟨mono hh hx.1,mono hh hx.2⟩
  have sz : (S.card:ℝ) ≤ r⁻¹+2 := by
    have c := Int.card_Icc_of_le _ _ (show f 0 ≤ f 1+1 by linarith [show f 0≤f 1 from mono hr zero_le_one])
    have e : (S.card:ℝ)=(f 1:ℝ)+1-(f 0:ℝ) := by exact_mod_cast c
    have hi := Int.floor_le ((1-a)/r); have lo := Int.lt_floor_add_one ((0-a)/r)
    rw [e]; dsimp [f,scalarGridIndex]; linarith [show (1-a)/r-(0-a)/r=r⁻¹ by ring]
  have same : V = observationEntropy μ g := observationEntropy_map μ mF mv
  have e := finite_coordinate_entropy_cost μ mf (mv.comp mF) S J hs hj
  have swap : observationEntropy μ (fun x => (g x,f x)) = graphGridEntropy μ F a c r h := by
    apply integral_congr_ae; apply Eventually.of_forall; intro x
    have cells : ((fun y => (g y,f y)) ⁻¹' {(g x,f x)}) = ((fun y => (f y,g y)) ⁻¹' {(f x,g x)}) := by
      ext y; change (g y,f y)=(g x,f x) ↔ (f y,g y)=(f x,g x); simp [and_comm]
    change -Real.log (μ.real _) = -Real.log (μ.real _); rw [cells]
  have xcost := (finite_coordinate_entropy_cost μ (mv.comp mF) mf J S hj hs).1
  change 0 ≤ observationEntropy μ (fun x => (g x,f x)) - observationEntropy μ f at xcost
  rw [swap] at xcost
  rw [same]; exact ⟨⟨e.1,e.2.trans sz⟩,sub_nonneg.1 xcost⟩

theorem graph_grid_entropy_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] {F : ℝ → ℝ} (mF : Measurable F)
    (unit : ∀ᵐ x ∂μ, x∈Icc (0:ℝ) 1) {R : ℝ} (bound : ∀ᵐ x ∂μ, F x∈Icc (-R) R)
    (a c : ℝ) {r h : ℝ} (hr : 0<r) (hh : 0<h) :
    let V := scalarGridEntropy (μ.map F) c h
    0 ≤ graphGridEntropy μ F a c r h - V ∧ graphGridEntropy μ F a c r h - V ≤ r⁻¹+2 :=
  (graph_grid_entropy_bounds μ mF unit bound a c hr hh).1

end Takagi
