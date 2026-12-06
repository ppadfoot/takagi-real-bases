import Takagi.TwoProjections
import Takagi.ResampledHeight

/-! Two ordinary height measures sampled at the same input. A perturbation
of the first past coordinate preserves physical Haar on the full torus and
recovers the horizontal coordinate on an interval of positive length. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

private abbrev ScalarTypical (ν : Measure ℝ) (t y : ℝ) : Prop :=
  (∀ r>0, 0<ν (ball y r)) ∧
  Tendsto (fun r : ℝ => Real.log (ν (ball y r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t)

theorem full_torus_lower_local {b lam t : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (top : orbitGroup b=⊤) (tp : 0≤t) (heightLower : HeightLowerForLaw b lam (physicalHaar b) t)
    (p : ℕ → ℝ) {I : Set ℝ} (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    ∀ᵐ z ∂graphMeasure b lam p I, ∀ s : ℝ, s<1+(1+Real.log lam/Real.log b)*t →
      ∀ᶠ r : ℝ in 𝓝[>] 0, s≤Real.log (graphMeasure b lam p I (ball z r)).toReal/Real.log r := by
  let V (j : ℤ) := p j.toNat
  have law (μ : ProbabilityMeasure PhaseSpace) (hμ : μ∈stationaryLawsOn b univ) : HeightLowerForLaw b lam μ t := by
    have supp : ∀ᵐ z ∂(μ : Measure PhaseSpace), z ∈ orbitGroup b :=
      Eventually.of_forall (fun z => by rw [top]; trivial)
    rwa [physicalHaar_unique b μ supp hμ.1.2]
  simpa only [V,Int.toNat_natCast] using prescribed_phase_lower_local_dimension hb hs h1 tp
    isClosed_univ (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _) law (V := V) (mem_univ _) hi hI

set_option maxHeartbeats 600000 in
private theorem reconstruct_two_heights {c : ℝ} {e : ℝ → ℝ} {L : ℝ≥0}
    (lip : LipschitzWith L e) :
    ∃ K : ℝ≥0, LipschitzWith K (fun p : ℝ × ℝ =>
      let x := c⁻¹*(p.2-p.1)
      (⟨x,p.1+e x⟩ : ℂ)) := by
  let X (p : ℝ × ℝ) := c⁻¹*(p.2-p.1)
  have lx : LipschitzWith _ X := (lipschitzWith_smul (β := ℝ) c⁻¹).comp
    ((LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).sub LipschitzWith.prod_fst)
  have ly := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).add (lip.comp lx)
  have H := Complex.equivRealProdCLM.symm.toContinuousLinearMap.lipschitz.comp (lx.prodMk ly)
  have idF : ((Complex.equivRealProdCLM.symm.toContinuousLinearMap : (ℝ × ℝ) → ℂ) ∘
      (fun p : ℝ × ℝ => (X p,p.1+(e ∘ X) p))) =
        (fun p : ℝ × ℝ => (⟨X p,p.1+e (X p)⟩ : ℂ)) := by
    funext p; apply Complex.ext <;> rfl
  rw [idF] at H
  exact ⟨_,H⟩

private theorem two_good_phases {b lam t : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (top : orbitGroup b=⊤)
    (heightExact : ∀ᵐ V ∂(physicalHaar b : Measure PhaseSpace), ∀ᵐ y ∂unitHeightKernel hb hs h1 V,
      Tendsto (fun r : ℝ => Real.log (unitHeightKernel hb hs h1 V (ball y r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t)) :
    ∃ (V W : PhaseSpace) (d c : ℝ), 0<d ∧ c≠0 ∧
      (∀ x, |x|<d → torusHeight b lam W x-torusHeight b lam V x=c*x) ∧
      (∀ᵐ y ∂unitHeightKernel hb hs h1 V, ScalarTypical (unitHeightKernel hb hs h1 V) t y) ∧
      (∀ᵐ y ∂unitHeightKernel hb hs h1 W, ScalarTypical (unitHeightKernel hb hs h1 W) t y) := by
  let q := (b*lam)⁻¹
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  have q0 : 0<q := inv_pos.2 (mul_pos b0 l0)
  have q1 : q<1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  obtain ⟨L,lt,pos⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).eventually_lt_const
    (by norm_num : (0:ℝ)<1/2)).and (eventually_gt_atTop 0)).exists
  obtain ⟨group,_,directions⟩ := atomless_past_resampling_at_spacing top q0 q1 pos lt
  let v : FlipAddress := fun n => if n=0 then 1 else 0
  let w (j : ℤ) : PhaseCircle := pastFlip L v j
  have pres := (physicalHaar_stationary hb).2 ⟨w,group v⟩
  have good := heightExact.mono (fun V h => (ae_positive_balls (unitHeightKernel hb hs h1 V)).and h)
  obtain ⟨V,hV,hW,d,dp,knots⟩ := (good.and ((pres.quasiMeasurePreserving.ae good).and
    (stationary_past_avoids_knots hb (physicalHaar b) (physicalHaar_stationary hb).2))).exists
  let U (j : ℤ) := phaseLift (V j)
  let W (j : ℤ) := U j+pastFlip L v j
  let slope (z : FlipAddress) := pastSlopeValue q (fun j => U j+pastFlip L z j)-pastSlopeValue q U
  have nz : slope v≠0 := by
    intro eq
    have zf (j : ℤ) : pastFlip L (fun _ => 0) j=0 := by cases j <;> simp [pastFlip]
    have zero : slope (fun _ => 0)=0 := by simp [slope,zf]
    have same := (directions U).2.1 (eq.trans zero.symm)
    have h := congrFun same 0
    norm_num [v] at h
  have liftU : (fun j => (U j : PhaseCircle))=V := funext (fun j => (phaseLift_spec _).2)
  have liftW : (fun j => (W j : PhaseCircle))=V+w := by
    funext j
    simp [W,U,w,AddCircle.coe_add,(phaseLift_spec _).2]
  refine ⟨V,V+w,d,slope v,dp,nz,?_,hV,hW⟩
  intro x hx
  rw [←liftW,←liftU,torusHeight_of_real,torusHeight_of_real]
  exact pastFlip_height_on_piece hb hs h1 U L v x (knots x hx)

private theorem sampled_unit_height {b lam t : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (V : PhaseSpace)
    (h : ∀ᵐ y ∂unitHeightKernel hb hs h1 V, ScalarTypical (unitHeightKernel hb hs h1 V) t y) :
    ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), ScalarTypical (unitHeightKernel hb hs h1 V) t (torusHeight b lam V x) :=
  ae_of_ae_map ((measurable_torusHeight hb hs h1).comp (measurable_prodMk_left (x := V))).aemeasurable h

/-- On the full phase torus, recovering a graph point from two typical
heights bounds the dimension of that graph measure by twice the common
height dimension. The one-sided transfer supplies the other side. -/
theorem full_torus_two_height_bound {b lam t : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (top : orbitGroup b=⊤) (tp : 0≤t) (lower : HeightLowerForLaw b lam (physicalHaar b) t)
    (heightExact : ∀ᵐ V ∂(physicalHaar b : Measure PhaseSpace), ∀ᵐ y ∂unitHeightKernel hb hs h1 V,
      Tendsto (fun r : ℝ => Real.log (unitHeightKernel hb hs h1 V (ball y r)).toReal/Real.log r) (𝓝[>] 0) (𝓝 t)) :
    1+(1+Real.log lam/Real.log b)*t≤2*t := by
  obtain ⟨V,W,d,c,dp,nz,rel,hV,hW⟩ := two_good_phases hb hs h1 top heightExact
  let U (j : ℤ) := phaseLift (V j)
  let p (n : ℕ) := U n
  let f := torusHeight b lam V
  let g := torusHeight b lam W
  let e (x : ℝ) := series b lam p x-f x
  have liftU : (fun j => (U j : PhaseCircle))=V := funext (fun j => (phaseLift_spec _).2)
  obtain ⟨L,hL⟩ := uniform_profile_minus_height_lipschitz tent_lipschitz tent_norm_le hb hs h1
  have lerr : LipschitzWith L e := by
    have prof (x : ℝ) : profileSeries tent b lam U x=series b lam p x := by
      apply tsum_congr; intro n; simp only [p,term,add_comm]
    have ht (x : ℝ) : height tent b lam U x=f x := by rw [←torusHeight_of_real, liftU]
    simpa only [e,prof,ht] using hL U
  let F (z : ℝ × ℝ) : ℂ := ⟨c⁻¹*(z.2-z.1),z.1+e (c⁻¹*(z.2-z.1))⟩
  obtain ⟨K,lip⟩ := reconstruct_two_heights (c := c) lerr
  let I := Icc (0:ℝ) 1
  have hi : (interior I).Nonempty := by rw [interior_Icc]; exact nonempty_Ioo.2 zero_lt_one
  have hl := (inv_pos.2 (zero_lt_one.trans hb)).trans hs
  let μ := graphMeasure b lam p I
  letI : IsProbabilityMeasure μ := graphMeasure_probability hl.le h1 p hi (isBounded_Icc _ _)
  have gr := (two_projection_bound μ (unitHeightKernel hb hs h1 V) (unitHeightKernel hb hs h1 W) lip).and
    (full_torus_lower_local hb hs h1 top tp lower p hi (isBounded_Icc _ _))
  have law : μ=(volume.restrict I).map (graphMap b lam p) := by simp [μ,I,graphMeasure]
  rw [law] at gr
  have onGraph := ae_of_ae_map (graphMap_continuous hl.le h1 b p).measurable.aemeasurable gr
  let J := Ioo (0:ℝ) (min d 1)
  have sub : J⊆I := fun _ h => ⟨h.1.le,h.2.le.trans (min_le_right ..)⟩
  have hj : volume J≠0 := by
    rw [show J=Ioo (0:ℝ) (min d 1) from rfl,Real.volume_Ioo,sub_zero]
    exact (ENNReal.ofReal_pos.2 (lt_min dp zero_lt_one)).ne'
  have all := ((sampled_unit_height hb hs h1 V hV).and ((sampled_unit_height hb hs h1 W hW).and onGraph))
  obtain ⟨x,hx,hf,hg,bd,dim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hj
    ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume sub)).ae_le all)
  have dx : |x|<d := by rw [abs_of_pos hx.1]; exact hx.2.trans_le (min_le_left ..)
  have back : c⁻¹*(g x-f x)=x := by rw [show g x-f x=c*x from rel x dx,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have val : F (f x,g x)=graphMap b lam p x := by
    dsimp only [F]; rw [back]; simp [graphMap,e]
  apply bd _ _ t _ val hf.1 hg.1 hf.2 hg.2
  rwa [←law]

end Takagi
