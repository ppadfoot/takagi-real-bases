import Takagi.ExponentialHeightOne

/-! A stationary mark can be reattached to an ordinary ergodic
decomposition. Orbit averages of each rectangle test identify the joint
law, so no measurable selection of decompositions indexed by the mark is needed. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb weakLawNonempty

private theorem lift_kernel_joint {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (μ : Measure A) [IsProbabilityMeasure μ] {f : A → B} (mf : Measurable f)
    (K : Kernel B D) [IsMarkovKernel K] :
    (μ ⊗ₘ K.comap f mf).map (fun p => (f p.1,p.2)) = μ.map f ⊗ₘ K := by
  letI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map mf.aemeasurable
  have mg : Measurable (fun p : A × D => (f p.1,p.2)) := (mf.comp measurable_fst).prodMk measurable_snd
  letI : IsProbabilityMeasure ((μ ⊗ₘ K.comap f mf).map (fun p => (f p.1,p.2))) := isProbabilityMeasure_map mg.aemeasurable
  apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod _ (by simp)
  rintro _ ⟨B,mB,D,mD,rfl⟩
  change MeasurableSet B at mB
  change MeasurableSet D at mD
  rw [Measure.map_apply mg (mB.prod mD)]
  change (μ ⊗ₘ K.comap f mf) ((f ⁻¹' B) ×ˢ D) = _
  rw [Measure.compProd_apply_prod (mf mB) mD,Measure.compProd_apply_prod mB mD,
    setLIntegral_map mB (K.measurable_coe mD) mf]
  rfl

private theorem integral_of_projection {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (m : Measure A) [IsProbabilityMeasure m] (Q : Kernel A X) [IsMarkovKernel Q]
    {f : X → ℝ} (mf : Measurable f) {B : ℝ} (bd : ∀ x, ‖f x‖≤B) :
    (∫ x, f x ∂(m ⊗ₘ Q).snd) = ∫ z, (∫ x, f x ∂Q z) ∂m := by
  change (∫ x, f x ∂(m ⊗ₘ Q).map Prod.snd) = _
  rw [integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable]
  exact Measure.integral_compProd ((integrable_const B).mono' (mf.comp measurable_snd).aestronglyMeasurable
    (Eventually.of_forall fun p => bd p.2))

private theorem cp_marginal {Z : Type*} [MeasurableSpace Z] (m : Measure Z) [IsProbabilityMeasure m]
    (Q : Kernel Z PlanarPair) [IsMarkovKernel Q] (good : ∀ᵐ z ∂m, DyadicCP (Q z)) :
    DyadicCP (m ⊗ₘ Q).snd := by
  let P := (m ⊗ₘ Q).snd
  refine ⟨inferInstance,?_,dyadicMagnify_measurable 2,?_⟩
  · intro f
    let F (p : PlanarPair) := ∫ y, f (p.1,y) ∂p.1.val
    let B := ‖f‖
    have cap (p : PlanarPair) : ‖f p‖≤B := f.norm_coe_le_norm p
    have mF : Measurable F := by
      have mf : Measurable (fun p : PlanarPair × ObservationCube 2 => f (p.1.1,p.2)) :=
        f.continuous.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
      exact (mf.stronglyMeasurable.integral_kernel_prod_right' (κ := resampleLaw.comap (Prod.fst : PlanarPair → PlanarLaw) measurable_fst)).measurable
    have bF p : ‖F p‖≤B := (norm_integral_le_of_norm_le_const (C := B) (Eventually.of_forall fun y => cap (p.1,y))).trans_eq (by simp)
    exact (integral_of_projection m Q f.continuous.measurable cap).trans
      ((integral_congr_ae (good.mono fun z h => h.2.1 f)).trans (integral_of_projection m Q mF bF).symm)
  · apply Measure.ext; intro D mD
    rw [Measure.map_apply (dyadicMagnify_measurable 2) mD,Measure.snd_apply ((dyadicMagnify_measurable 2) mD),Measure.snd_apply mD,
      Measure.compProd_apply (measurable_snd ((dyadicMagnify_measurable 2) mD)),Measure.compProd_apply (measurable_snd mD)]
    apply lintegral_congr_ae
    filter_upwards [good] with z h
    exact h.2.2.measure_preimage mD.nullMeasurableSet

private theorem timeMean_test {X : Type*} [MeasurableSpace X] {T : X → X} (mT : Measurable T)
    {f : X → ℝ} (mf : Measurable f) (bd : ∀ x, ‖f x‖≤1) (n : ℕ) :
    Measurable (timeMean T f (n+1)) ∧ (∀ x, ‖timeMean T f (n+1) x‖ ≤ 1) ∧
      ∀ (P : Measure X) [IsProbabilityMeasure P], MeasurePreserving T P P →
        (∫ x, timeMean T f (n+1) x ∂P) = ∫ x, f x ∂P := by
  classical
  have mt (k : ℕ) : Measurable (fun x => f (T^[k] x)) := mf.comp (mT.iterate k)
  have ni : 0<((n+1:ℕ):ℝ) := by positivity
  refine ⟨(Finset.measurable_sum _ fun k _ => mt k).div_const _,?_,?_⟩
  · intro x
    unfold timeMean birkhoffSum
    rw [norm_div,Real.norm_of_nonneg ni.le]
    apply (div_le_iff₀ ni).2
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => bd (T^[k] x))).trans_eq (by simp))
  · intro P _ inv
    have it : Integrable f P := (integrable_const 1).mono' mf.aestronglyMeasurable (Eventually.of_forall bd)
    unfold timeMean birkhoffSum
    rw [integral_div,integral_finset_sum]
    · have eq (k : ℕ) : (∫ x, f (T^[k] x) ∂P) = ∫ x, f x ∂P := by
        rw [←integral_map (mT.iterate k).aemeasurable mf.aestronglyMeasurable,(inv.iterate k).map_eq]
      simp_rw [eq]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      field_simp
    · intro k _
      exact (integrable_const 1).mono' (mt k).aestronglyMeasurable (Eventually.of_forall fun x => bd _)


private theorem marked_test_integral {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (m : Measure Z) [IsProbabilityMeasure m] (Q : Kernel Z X) [IsMarkovKernel Q]
    {B : Set Z} (mB : MeasurableSet B) {f : X → ℝ} (mf : Measurable f) (bd : ∀ x, ‖f x‖≤1) :
    (∫ p, B.indicator (fun _ => f p.2) p.1 ∂m ⊗ₘ Q) =
       ∫ z, B.indicator (fun _ => ∫ x, f x ∂Q z) z ∂m := by
  classical
  let F (p : Z × X) := if p.1 ∈ B then f p.2 else 0
  have mg : Measurable F := (mf.comp measurable_snd).ite (measurable_fst mB) measurable_const
  have cap (p : Z × X) : ‖F p‖≤1 := by
    by_cases h : p.1∈B
    · simpa only [F,if_pos h] using bd p.2
    · simp [F,h]
  have ig := (integrable_const (μ := m ⊗ₘ Q) 1).mono' mg.aestronglyMeasurable (Eventually.of_forall cap)
  change (∫ p, F p ∂m ⊗ₘ Q) = _
  rw [Measure.integral_compProd ig]
  apply integral_congr_ae; apply Eventually.of_forall; intro z
  by_cases hz : z∈B <;> simp [F,Set.indicator,hz]

/-- Ordinary ergodic decomposition for a single dyadic CP distribution.
The component index can be the sampled pair. No original mark occurs. -/
def PlanarCPErgodicDecomposition : Prop :=
  ∀ (P : Measure PlanarPair), DyadicCP P →
    ∃ (ν : ProbabilityMeasure PlanarPair) (C : Kernel PlanarPair PlanarPair) (_ : IsMarkovKernel C),
      ((ν : Measure PlanarPair) ⊗ₘ C).snd = P ∧
        ∀ᵐ e ∂(ν : Measure PlanarPair), DyadicCP (C e) ∧ Ergodic dyadicMagnify (C e)

set_option maxHeartbeats 850000 in
/-- For a stationary marked family, a single unmarked ergodic
decomposition suffices. The common sampled pair couples the two laws.
Time averages inside each ergodic component preserve all rectangle
tests on the original marks. -/
theorem lift_ordinary_cp_decomposition {Z : Type*} [MeasurableSpace Z]
    (dec : PlanarCPErgodicDecomposition) : MarkedPlanarCPDecomposition Z := by
  classical
  intro m _ Q _ good
  let X := PlanarPair
  let P := m ⊗ₘ Q
  letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  obtain ⟨ν,C,mC,same,erg⟩ := dec P.snd (cp_marginal m Q good)
  letI := mC
  letI : PolishSpace PlanarLaw := by
    letI : MetricSpace PlanarLaw := weakLawMetric
    letI : CompleteSpace PlanarLaw := inferInstance
    letI : SecondCountableTopology PlanarLaw := inferInstance
    exact {}
  letI : StandardBorelSpace PlanarLaw := standardBorel_of_polish
  letI : StandardBorelSpace (ObservationCube 2) := inferInstance
  letI : StandardBorelSpace X := StandardBorelSpace.prod
  let H := (ν : Measure X) ⊗ₘ C
  let K := condDistrib (Prod.fst : X × X → X) Prod.snd H
  let J := P ⊗ₘ K.comap (Prod.snd : Z × X → X) measurable_snd
  let obs (j : (Z × X) × X) := (j.2,j.1.2)
  let mark (j : (Z × X) × X) := (j.1.1,j.2)
  have mob : Measurable obs := measurable_snd.prodMk measurable_fst.snd
  have mm : Measurable mark := measurable_fst.fst.prodMk measurable_snd
  have joint : J.map obs = H := by
    have swap := compProd_map_condDistrib (mβ := (inferInstance : MeasurableSpace X)) (μ := H) (X := (Prod.snd : X × X → X)) (Y := (Prod.fst : X × X → X)) measurable_fst.aemeasurable
    have moved := lift_kernel_joint P (f := (Prod.snd : Z × X → X)) measurable_snd K
    change J.map (fun j => (j.1.2,j.2)) = P.snd ⊗ₘ K at moved
    change H.snd ⊗ₘ K = H.map Prod.swap at swap
    rw [←same,swap] at moved
    change J.map (Prod.swap ∘ (fun j => (j.1.2,j.2))) = H
    rw [←Measure.map_map measurable_swap (measurable_fst.snd.prodMk measurable_snd),moved,
      Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  have fstJ : J.map Prod.fst = P := Measure.fst_compProd ..
  let N := J.map mark
  letI : IsProbabilityMeasure N := isProbabilityMeasure_map mm.aemeasurable
  let C' : Kernel (Z × X) X := C.comap (Prod.snd : Z × X → X) measurable_snd
  have eLaw : N.map Prod.snd = (ν : Measure X) := by
    change (J.map mark).map Prod.snd = _
    rw [Measure.map_map measurable_snd mm,←Measure.fst_compProd (ν : Measure X) C]
    change J.map (Prod.snd ∘ mark) = H.map Prod.fst
    rw [←joint,Measure.map_map measurable_fst mob]; rfl
  refine ⟨⟨N,inferInstance⟩,C',inferInstance,?_,?_⟩
  swap
  · exact ae_of_ae_map (μ := N) measurable_snd.aemeasurable (eLaw ▸ erg)
  let lift (q : (Z × X) × X) := (q.1.1,q.2)
  have ml : Measurable lift := measurable_fst.fst.prodMk measurable_snd
  let G := (N ⊗ₘ C').map lift
  letI : IsProbabilityMeasure G := isProbabilityMeasure_map ml.aemeasurable
  change G = P
  apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod _ ((measure_univ (μ := G)).trans (measure_univ (μ := P)).symm)
  rintro _ ⟨A,mA,D,mD,rfl⟩
  change MeasurableSet A at mA
  change MeasurableSet D at mD
  let f := D.indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator mD
  have bf x : ‖f x‖≤1 := by dsimp [f,Set.indicator]; split <;> norm_num
  let g (e : X) := ∫ x, f x ∂C e
  have mg : Measurable g := mf.stronglyMeasurable.integral_kernel.measurable
  let F (p : Z × X) := if p.1∈A then f p.2 else 0
  have mF : Measurable F := (mf.comp measurable_snd).ite (measurable_fst mA) measurable_const
  let V (p : Z × X) := if p.1∈A then g p.2 else 0
  have mV : Measurable V := (mg.comp measurable_snd).ite (measurable_fst mA) measurable_const
  have rect (S : Measure (Z × X)) [IsProbabilityMeasure S] : (∫ p, F p ∂S) = S.real (A ×ˢ D) := by
    rw [←integral_indicator_one (mA.prod mD)]
    apply integral_congr_ae; apply Eventually.of_forall; intro p
    by_cases h : p.1 ∈ A <;> by_cases k : p.2 ∈ D <;> simp [F,f,Set.indicator,h,k,Set.mem_prod]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top G _) (measure_ne_top P _)).1
  change G.real _ = P.real _
  rw [←rect,←rect]
  have left : (∫ p, F p ∂G) = ∫ j, V (mark j) ∂J := by
    rw [show G = (N ⊗ₘ C').map lift from rfl,integral_map ml.aemeasurable mF.aestronglyMeasurable]
    have eq := marked_test_integral N C' (measurable_fst mA) mf bf
    change (∫ p, F (lift p) ∂N ⊗ₘ C') = _
    exact eq.trans (integral_map mm.aemeasurable mV.aestronglyMeasurable)
  let T := @dyadicMagnify 2
  let avg (n : ℕ) := timeMean T f (n+1)
  have prop n := timeMean_test (dyadicMagnify_measurable 2) mf bf n
  let Hn (n : ℕ) (p : Z × X) := if p.1∈A then avg n p.2 else 0
  have mH n : Measurable (Hn n) := ((prop n).1.comp measurable_snd).ite (measurable_fst mA) measurable_const
  have initial (n : ℕ) : (∫ j, Hn n j.1 ∂J) = ∫ p, F p ∂P := by
    rw [←integral_map measurable_fst.aemeasurable (mH n).aestronglyMeasurable,fstJ]
    have h := marked_test_integral m Q mA (prop n).1 (prop n).2.1
    refine h.trans ((integral_congr_ae ?_).trans (marked_test_integral m Q mA mf bf).symm)
    filter_upwards [good] with z hz
    by_cases ha : z∈A <;> simp [ha,(prop n).2.2 (Q z) hz.2.2]
  have generic : ∀ᵐ j ∂J, Tendsto (fun n => avg n j.1.2) atTop (𝓝 (g j.2)) := by
    have lim : ∀ᵐ ep ∂H, Tendsto (fun n => avg n ep.2 - g ep.1) atTop (𝓝 0) := by
      apply Measure.ae_compProd_of_ae_ae (measurableSet_tendsto _ fun n => ((prop n).1.comp measurable_snd).sub (mg.comp measurable_fst))
      filter_upwards [erg] with e he
      have it := (integrable_const (μ := C e) 1).mono' mf.aestronglyMeasurable (Eventually.of_forall bf)
      filter_upwards [ergodic_timeMean he.2 mf it] with x hx
      change Tendsto (fun n => timeMean T f n x) atTop (𝓝 (g e)) at hx
      change Tendsto (fun n => avg n x - g e) atTop (𝓝 0)
      rw [←sub_self (g e)]
      exact (hx.comp (tendsto_add_atTop_nat 1)).sub_const (g e)
    have liftLim := ae_of_ae_map (μ := J) mob.aemeasurable (joint ▸ lim)
    filter_upwards [liftLim] with j hj
    simpa [obs] using hj.add_const (g j.2)
  have lim : Tendsto (fun n => ∫ j, Hn n j.1 ∂J) atTop (𝓝 (∫ j, V (mark j) ∂J)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => ((mH n).comp measurable_fst).aestronglyMeasurable) (integrable_const _)
    · intro n; apply Eventually.of_forall; intro j
      change ‖Hn n j.1‖ ≤ 1
      by_cases ha : j.1.1∈A
      · simpa only [Hn,if_pos ha] using (prop n).2.1 j.1.2
      · simp [Hn,ha]
    · filter_upwards [generic] with j hj
      change Tendsto (fun n => Hn n j.1) atTop (𝓝 (V (mark j)))
      change Tendsto (fun n => avg n j.1.2) atTop (𝓝 (g j.2)) at hj
      by_cases ha : j.1.1∈A
      · simpa only [Hn,V,mark,if_pos ha] using hj
      · simp [Hn,V,mark,ha]
  exact left.trans (tendsto_nhds_unique lim (by simpa only [initial] using (tendsto_const_nhds (x := ∫ p, F p ∂P) (f := atTop))))

/-- The exponential height rate with the two ordinary external inputs:
Wu on an ergodic planar CP law and the existence of the unmarked
ergodic decomposition. All uses of the mark are proved above. -/
theorem exp_four_height_of_wu_and_ordinary_decomposition (wu : MengWuPlanarProjection)
    (dec : PlanarCPErgodicDecomposition) :
    let b := Real.exp 4
    let lam := Real.exp (-2)
    let hb : 1 < b := Real.one_lt_exp_iff.2 (by norm_num)
    let hs : b⁻¹ < lam := by dsimp [b,lam]; rw [←Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)
    let hl : lam < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    HeightOneForLaw b lam (physicalHaar b) ∧
      ∀ᵐ V ∂(physicalHaar b : Measure PhaseSpace), localProjectionRate (unitHeightKernel hb hs hl V) 1 :=
  exp_four_stationary_height_one wu (lift_ordinary_cp_decomposition dec)

/-- At the exponential pair the corresponding conditional graph result
holds for every phase and every interval with nonempty interior. -/
theorem exp_four_graph_of_wu_and_ordinary_decomposition (wu : MengWuPlanarProjection)
    (dec : PlanarCPErgodicDecomposition) (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph (Real.exp 4) (Real.exp (-2)) p I)=ENNReal.ofReal (3/2) ∧
    (Bornology.IsBounded I → ExactDimensional (graphMeasure (Real.exp 4) (Real.exp (-2)) p I) (3/2)) :=
  exp_four_all_phases_of_wu_and_decomposition wu (lift_ordinary_cp_decomposition dec) p hi

end Takagi
