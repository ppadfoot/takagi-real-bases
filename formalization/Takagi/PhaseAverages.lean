import Takagi.OrbitHarmonic
import Takagi.Lacunary
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.UrysohnsLemma

/-! Adapted from the author’s companion Weierstrass formalization (PhaseAverages.lean).
Physical-scale orbit averages of finite characters and their uniform
closure on the bilateral phase torus. -/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Polynomial Complex
open scoped BigOperators Topology ComplexConjugate
namespace Takagi

def phaseCharacter (h : ℤ →₀ ℤ) : C(PhaseSpace,ℂ) where
  toFun z := (AddCircle.toCircle (Finsupp.linearCombination ℤ z h) : ℂ)
  continuous_toFun := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum]
    exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_finset_sum _ (fun j _ ↦ (continuous_zsmul (h j)).comp (continuous_apply j))))

private theorem character_add_index (h k : ℤ →₀ ℤ) :
    phaseCharacter (h+k) = phaseCharacter h * phaseCharacter k := by
  ext z
  simp [phaseCharacter,AddCircle.toCircle_add]

private theorem character_neg_index (h : ℤ →₀ ℤ) :
    phaseCharacter (-h) = star (phaseCharacter h) := by
  ext z
  change (↑(AddCircle.toCircle ((Finsupp.linearCombination ℤ z) (-h))) : ℂ) =
    star (↑(AddCircle.toCircle ((Finsupp.linearCombination ℤ z) h)) : ℂ)
  rw [map_neg]
  have inv (t : PhaseCircle) : AddCircle.toCircle (-t) = (AddCircle.toCircle t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← AddCircle.toCircle_add,neg_add_cancel,AddCircle.toCircle_zero]
  rw [inv]
  exact Circle.coe_inv_eq_conj _

private theorem character_zero_index :
    phaseCharacter 0 = 1 := by
  ext z
  simp [phaseCharacter]

private def phaseCharacterAlgebra : StarSubalgebra ℂ C(PhaseSpace,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range phaseCharacter)
  star_mem' := by
    change Algebra.adjoin ℂ (range phaseCharacter) ≤ star (Algebra.adjoin ℂ (range phaseCharacter))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨h,rfl⟩
    exact Algebra.subset_adjoin ⟨-h,character_neg_index h⟩

theorem phaseCharacters_dense :
    (Submodule.span ℂ (range phaseCharacter)).topologicalClosure = ⊤ := by
  have span : phaseCharacterAlgebra.toSubalgebra.toSubmodule = Submodule.span ℂ (range phaseCharacter) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0,character_zero_index⟩ ?_) Submodule.subset_span
    rintro _ _ _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    exact ⟨m+n,character_add_index m n⟩
  have sep : phaseCharacterAlgebra.SeparatesPoints := by
    intro z w h
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ w i := by simpa [funext_iff] using h
    let v := Finsupp.single i (1:ℤ)
    refine ⟨_,⟨phaseCharacter v,Algebra.subset_adjoin ⟨_,rfl⟩,rfl⟩,?_⟩
    simp only [v,phaseCharacter,ContinuousMap.coe_mk,Finsupp.linearCombination_single,one_smul]
    exact fun he ↦ hi (AddCircle.injective_toCircle one_ne_zero (Subtype.ext he))
  rw [←span]
  exact congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints phaseCharacterAlgebra sep)

private theorem phaseCharacter_add (h : ℤ →₀ ℤ) (z w : PhaseSpace) :
    phaseCharacter h (z+w) = phaseCharacter h z * phaseCharacter h w := by
  simp [phaseCharacter,Finsupp.linearCombination_apply,Finsupp.sum,smul_add,
    Finset.sum_add_distrib,AddCircle.toCircle_add]

def phaseFrequency (b : ℝ) (h : ℤ →₀ ℤ) := ∑ i ∈ h.support, (h i : ℝ)*b^i

theorem phaseCharacter_orbit (b : ℝ) (h : ℤ →₀ ℤ) (x : ℝ) :
    phaseCharacter h (translationOrbit b x) = Lacunary.wave (2*Real.pi*phaseFrequency b h) x := by
  have he : Finsupp.linearCombination ℤ (translationOrbit b x) h = (↑(phaseFrequency b h*x) : PhaseCircle) := by
    let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
    change (∑ j ∈ h.support, h j • q (b^j*x)) = q ((∑ j ∈ h.support, (h j:ℝ)*b^j)*x)
    rw [Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_zsmul,zsmul_eq_mul,mul_assoc]
  change (AddCircle.toCircle (Finsupp.linearCombination ℤ (translationOrbit b x) h) : ℂ) = _
  rw [he]
  have hh := fourier_coe_apply (T := (1:ℝ)) (n:=1) (x:=phaseFrequency b h * x)
  simp only [fourier_apply,one_zsmul] at hh
  change (AddCircle.toCircle (↑(phaseFrequency b h*x) : AddCircle (1:ℝ)) : ℂ) = _
  rw [hh,Lacunary.wave]
  congr 1
  push_cast
  ring

local instance averagesPhaseBorel (b : ℝ) : MeasurableSpace (orbitGroup b) := borel _
local instance (b : ℝ) : BorelSpace (orbitGroup b) := ⟨rfl⟩
local instance (b : ℝ) : (orbitHaar b).IsAddHaarMeasure := by unfold orbitHaar; infer_instance
local instance (b : ℝ) : IsProbabilityMeasure (orbitHaar b) := ⟨MeasureTheory.Measure.addHaarMeasure_self⟩

private theorem phaseCharacter_trivial {b : ℝ} {h : ℤ →₀ ℤ} (hd : phaseFrequency b h = 0)
    (z : orbitGroup b) : phaseCharacter h z.val = 1 := by
  have hclosed : IsClosed {w | phaseCharacter h w = 1} := isClosed_eq (phaseCharacter h).continuous continuous_const
  have hmem : z.val ∈ closure (Set.range (translationOrbit b)) := z.property
  apply closure_minimal (t := {w | phaseCharacter h w = 1}) _ hclosed hmem
  rintro _ ⟨x,rfl⟩
  simp [phaseCharacter_orbit,hd,Lacunary.wave]

private theorem phaseCharacter_mean_zero {b : ℝ} {h : ℤ →₀ ℤ} (hd : phaseFrequency b h ≠ 0) :
    (∫ z : orbitGroup b, phaseCharacter h z.val ∂orbitHaar b) = 0 := by
  let x := (2 * phaseFrequency b h)⁻¹
  let v : orbitGroup b := ⟨translationOrbit b x, (translationOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩
  have nontriv : phaseCharacter h v.val ≠ 1 := by
    rw [show v.val=translationOrbit b x from rfl,phaseCharacter_orbit,Lacunary.wave]
    have hx : (2*Real.pi*phaseFrequency b h:ℝ)*x = Real.pi := by dsimp [x]; field_simp; ring
    rw [show ((↑(2*Real.pi*phaseFrequency b h):ℂ)*I*↑x) = (↑Real.pi : ℂ)*I by
      rw [mul_right_comm,←Complex.ofReal_mul,hx],Complex.exp_pi_mul_I]
    norm_num
  let J := ∫ z : orbitGroup b, phaseCharacter h z.val ∂orbitHaar b
  have inv : phaseCharacter h v.val * J = J := by
    have hinv := integral_add_left_eq_self (μ:=orbitHaar b)
      (fun z : orbitGroup b ↦ phaseCharacter h z.val) v
    change (∫ z : orbitGroup b, phaseCharacter h (v.val+z.val) ∂orbitHaar b) = J at hinv
    simp only [phaseCharacter_add,integral_const_mul] at hinv
    exact hinv
  by_cases hz : J = 0
  · exact hz
  · exact (nontriv (mul_right_cancel₀ hz (inv.trans (one_mul J).symm))).elim

private def haarEvaluation (b : ℝ) (v : PhaseSpace) : C(PhaseSpace,ℂ) →L[ℂ] ℂ := by
  have hi (f : C(PhaseSpace,ℂ)) : Integrable (fun z : orbitGroup b => f (v+z.val)) (orbitHaar b) :=
    (f.continuous.comp (continuous_const.add continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let A : C(PhaseSpace,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ z : orbitGroup b, f (v+z.val) ∂orbitHaar b
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun c f => integral_const_mul c _ }
  apply A.mkContinuous 1
  intro f
  simpa only [one_mul, measureReal_univ_eq_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ:=orbitHaar b) (f:=fun z : orbitGroup b => f (v+z.val))
      (Eventually.of_forall fun z => f.norm_coe_le_norm _)

private theorem haarEvaluation_apply (b : ℝ) (v : PhaseSpace) (f : C(PhaseSpace,ℂ)) :
    haarEvaluation b v f = ∫ z : orbitGroup b, f (v+z.val) ∂orbitHaar b := rfl

/-- The orbit closure on the bilateral torus is determined exactly by the
integer characters with vanishing physical frequency. -/
theorem mem_orbitGroup_iff {b : ℝ} (y : PhaseSpace) :
    y ∈ orbitGroup b ↔ ∀ h : ℤ →₀ ℤ, phaseFrequency b h = 0 → phaseCharacter h y = 1 := by
  classical
  refine ⟨fun hy _ he => phaseCharacter_trivial he ⟨y,hy⟩,?_⟩
  intro trivialAt
  let D := haarEvaluation b y - haarEvaluation b 0
  have annihilates (h : ℤ →₀ ℤ) : D (phaseCharacter h) = 0 := by
    change haarEvaluation b y _ - haarEvaluation b 0 _ = 0
    rw [haarEvaluation_apply,haarEvaluation_apply]
    simp only [zero_add,phaseCharacter_add,integral_const_mul]
    by_cases hz : phaseFrequency b h = 0
    · simp [trivialAt h hz]
    · simp [phaseCharacter_mean_zero hz]
  have span : Submodule.span ℂ (range phaseCharacter) ≤ LinearMap.ker D :=
    Submodule.span_le.mpr (by rintro _ ⟨h,rfl⟩; exact annihilates h)
  have ker := Submodule.topologicalClosure_minimal _ span (isClosed_eq D.continuous continuous_const)
  rw [phaseCharacters_dense] at ker
  apply Classical.byContradiction
  intro hy
  let T := range (fun z : orbitGroup b => y+z.val)
  have ht : IsClosed T := (isCompact_range (continuous_const.add continuous_subtype_val)).isClosed
  have disj : Disjoint (orbitGroup b : Set PhaseSpace) T := by
    apply disjoint_left.mpr
    rintro _ hx ⟨z,rfl⟩
    exact hy (by simpa using (orbitGroup b).sub_mem hx z.property)
  obtain ⟨f,hzero,hone,_⟩ := exists_continuous_zero_one_of_isClosed
    (translationOrbit b).range.isClosed_topologicalClosure ht disj
  let F : C(PhaseSpace,ℂ) := ⟨fun z => f z,Complex.continuous_ofReal.comp f.continuous⟩
  have zero (z : orbitGroup b) : F z.val = 0 := by
    change ((f z.val : ℝ):ℂ) = 0; rw [hzero z.property]; norm_num
  have one (z : orbitGroup b) : F (y+z.val) = 1 := by
    change ((f (y+z.val) : ℝ):ℂ) = 1; rw [hone (mem_range_self z)]; norm_num
  have hF : D F = 0 := ker (show F ∈ (⊤ : Submodule ℂ _) from trivial)
  change haarEvaluation b y F - haarEvaluation b 0 F = 0 at hF
  simp [haarEvaluation_apply,one,zero] at hF

/-- Difference of empirical integration and its Haar coset mean at the same indices. -/
private def discrepancy (b : ℝ) (S : Finset ℕ) (θ ψ : ℕ → PhaseSpace) :
    C(PhaseSpace,ℂ) →L[ℂ] ℂ :=
  (S.card : ℂ)⁻¹ • ∑ i ∈ S, (ContinuousMap.evalCLM ℂ (θ i) - haarEvaluation b (ψ i))

private theorem discrepancy_apply (b : ℝ) (S : Finset ℕ) (θ ψ : ℕ → PhaseSpace)
    (f : C(PhaseSpace,ℂ)) :
    discrepancy b S θ ψ f = (S.card:ℂ)⁻¹ * ∑ i ∈ S,
      (f (θ i) - ∫ z : orbitGroup b, f (ψ i+z.val) ∂orbitHaar b) := by
  simp [discrepancy,haarEvaluation_apply,ContinuousMap.evalCLM]

private theorem discrepancy_bound (b : ℝ) (S : Finset ℕ) (θ ψ : ℕ → PhaseSpace)
    (f : C(PhaseSpace,ℂ)) : ‖discrepancy b S θ ψ f‖ ≤ 2*‖f‖ := by
  by_cases hS : S.card = 0
  · simp [discrepancy,hS]
  rw [discrepancy_apply,norm_mul,norm_inv,Complex.norm_natCast]
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS
  apply (inv_mul_le_iff₀ hs).mpr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, (2*‖f‖) := by
      apply Finset.sum_le_sum
      intro i _
      have hI := norm_integral_le_of_norm_le_const (μ:=orbitHaar b)
        (f:=fun z : orbitGroup b ↦ f (ψ i+z.val)) (.of_forall fun z ↦ f.norm_coe_le_norm _)
      simp only [measureReal_univ_eq_one,mul_one] at hI
      exact (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (θ i),hI])
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform boundedness for finite windows allows a single full-measure set of
inputs to work for every continuous test function. -/
private theorem discrepancy_dense_extension (b : ℝ) (S : ℕ → Finset ℕ) (θ ψ : ℕ → PhaseSpace)
    (onChars : ∀ h : ℤ →₀ ℤ, Tendsto (fun n ↦ discrepancy b (S n) θ ψ (phaseCharacter h))
      atTop (𝓝 0)) (f : C(PhaseSpace,ℂ)) :
    Tendsto (fun n ↦ discrepancy b (S n) θ ψ f) atTop (𝓝 0) := by
  have hon (v : C(PhaseSpace,ℂ)) (hv : v ∈ Submodule.span ℂ (range phaseCharacter)) :
      Tendsto (fun n ↦ discrepancy b (S n) θ ψ v) atTop (𝓝 0) := by
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨k,rfl⟩ := hx; exact onChars k
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add,add_zero] using hx.add hy
    | smul c x _ hx => simpa only [map_smul,smul_zero] using hx.const_smul c
  have hclosure : f ∈ closure ((Submodule.span ℂ (range phaseCharacter) : Submodule ℂ _) : Set _) := by
    change f ∈ (Submodule.span ℂ (range phaseCharacter)).topologicalClosure
    rw [phaseCharacters_dense]; trivial
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hclosure (ε/4) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp (hon v hv)) (ε/2) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  have split := (discrepancy b (S n) θ ψ).map_sub f v
  have hb := discrepancy_bound b (S n) θ ψ (f-v)
  rw [split] at hb
  rw [dist_eq_norm] at hd
  have tri : ‖discrepancy b (S n) θ ψ f‖ ≤
      ‖discrepancy b (S n) θ ψ f-discrepancy b (S n) θ ψ v‖+‖discrepancy b (S n) θ ψ v‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (discrepancy b (S n) θ ψ f-discrepancy b (S n) θ ψ v) (discrepancy b (S n) θ ψ v)
  linarith

/-- Along windows whose endpoints have limiting ratios to their length, the
empirical means of every continuous phase observable agree asymptotically
with the corresponding means of the translated Haar integrals. Each prescribed
sequence is fixed before the Lebesgue-null exceptional set is chosen. -/
theorem phase_window_haar_comparison (b g : ℝ) (hg : 1 < g) (ψ : ℕ → PhaseSpace)
    (l r : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (order : ∀ᶠ n in atTop, l n ≤ r n) {a d : ℝ}
    (ha : Tendsto (fun n ↦ (l n:ℝ)/((r n-l n:ℕ):ℝ)) atTop (𝓝 a))
    (hd : Tendsto (fun n ↦ (r n:ℝ)/((r n-l n:ℕ):ℝ)) atTop (𝓝 d)) (v : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ f : C(PhaseSpace,ℂ),
      Tendsto (fun n ↦ ((r n-l n:ℕ):ℂ)⁻¹ * ∑ j ∈ Finset.Ico (l n) (r n),
        (f (ψ j+translationOrbit b (g^j*x)) -
          ∫ z : orbitGroup b, f (ψ j+z.val) ∂orbitHaar b)) atTop (𝓝 0) := by
  classical
  let θ (x : ℝ) (j : ℕ) := ψ j + translationOrbit b (g^j*x)
  let S (n : ℕ) := Finset.Ico (l n) (r n)
  have each (h : ℤ →₀ ℤ) : ∀ᵐ x ∂volume.restrict (Ioc v (v+1)),
      Tendsto (fun n ↦ discrepancy b (S n) (θ x) ψ (phaseCharacter h)) atTop (𝓝 0) := by
    by_cases hz : phaseFrequency b h = 0
    · apply Eventually.of_forall
      intro x
      have hsame (i : ℕ) : phaseCharacter h (θ x i) -
          (∫ z : orbitGroup b, phaseCharacter h (ψ i+z.val) ∂orbitHaar b) = 0 := by
        have h₁ (z : orbitGroup b) := phaseCharacter_trivial hz z
        simp [θ,phaseCharacter_add,phaseCharacter_orbit,hz,Lacunary.wave,h₁]
      simpa only [discrepancy_apply,hsame,Finset.sum_const_zero,mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℂ)) atTop (𝓝 0))
    · let D := 2*Real.pi*phaseFrequency b h
      let w (j : ℕ) := phaseCharacter h (ψ j)
      have hD : D ≠ 0 := mul_ne_zero (by positivity) hz
      have hw (j : ℕ) : ‖w j‖ = 1 := Circle.norm_coe _
      filter_upwards [Lacunary.average_tendsto_zero_ae hD hg w hw v] with x hx
      apply (Lacunary.window_of_prefix_limit D g w x hx l r hl hr order ha hd).congr'
      apply Eventually.of_forall
      intro n
      dsimp only
      rw [discrepancy_apply]
      simp only [S,Nat.card_Ico]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [θ,phaseCharacter_add,phaseCharacter_orbit,integral_const_mul,
        phaseCharacter_mean_zero hz,mul_zero,sub_zero,Lacunary.term,Lacunary.wave,w,D]
      congr 2
      push_cast
      ring
  let _ : Countable (ℤ →₀ ℤ) := (Finsupp.graph_injective ℤ ℤ).countable
  filter_upwards [ae_all_iff.mpr each] with x hx
  intro f
  exact (discrepancy_dense_extension b S (θ x) ψ hx f).congr
    (by intro n; simp only [discrepancy_apply,S,θ,Nat.card_Ico])

/-- Physical windows of a single, prescribed two-sided phase. For almost every
horizontal input, every continuous observable has asymptotically the same
average after any translation in the orbit group. This includes the zero phase. -/
theorem prescribed_phase_window_invariance {b : ℝ} (hb : 1 < b) (V : PhaseSpace)
    (l r : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (order : ∀ᶠ n in atTop, l n ≤ r n) {a d : ℝ}
    (ha : Tendsto (fun n ↦ (l n:ℝ)/((r n-l n:ℕ):ℝ)) atTop (𝓝 a))
    (hd : Tendsto (fun n ↦ (r n:ℝ)/((r n-l n:ℕ):ℝ)) atTop (𝓝 d)) (v : ℝ) :
    let θ (x : ℝ) (j : ℕ) : PhaseSpace := (fun k : ℤ => V (k+j)) + translationOrbit b (b^j*x)
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ (f : C(PhaseSpace,ℂ)) (w : orbitGroup b),
      Tendsto (fun n ↦ ((r n-l n:ℕ):ℂ)⁻¹ * ∑ j ∈ Finset.Ico (l n) (r n),
        (f (θ x j + w.val) - f (θ x j))) atTop (𝓝 0) := by
  let ψ (j : ℕ) (k : ℤ) := V (k+j)
  filter_upwards [phase_window_haar_comparison b b hb ψ l r hl hr order ha hd v] with x hx
  intro f w
  let F : C(PhaseSpace,ℂ) := ⟨fun z => f (z+w.val) - f z,
    (f.continuous.comp (continuous_id.add continuous_const)).sub f.continuous⟩
  have H (s : PhaseSpace) : (∫ z : orbitGroup b, F (s+z.val) ∂orbitHaar b) = 0 := by
    let g (z : orbitGroup b) := f (s+z.val)
    have hg : Continuous g := f.continuous.comp (continuous_const.add continuous_subtype_val)
    have h₁ := (hg.comp (continuous_id.add (continuous_const (y:=w)))).integrable_of_hasCompactSupport
      (μ:=orbitHaar b) (HasCompactSupport.of_compactSpace _)
    have h₂ := hg.integrable_of_hasCompactSupport (μ:=orbitHaar b) (HasCompactSupport.of_compactSpace _)
    have eq (z : orbitGroup b) : F (s+z.val) = g (z+w) - g z := by
      change f ((s + z.val) + w.val) - _ = f (s + (z.val+w.val)) - _
      rw [add_assoc]
    simp_rw [eq]
    change Integrable (fun z : orbitGroup b => g (z+w)) (orbitHaar b) at h₁
    rw [integral_sub h₁ h₂,integral_add_right_eq_self,sub_self]
  have hh := hx F
  simp only [H,sub_zero] at hh
  exact hh

end Takagi
