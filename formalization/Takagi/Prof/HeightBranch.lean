import Takagi.Prof.PLBasic
import Takagi.HeightBranch
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.EmpiricalPhase
import Takagi.Returns
import Takagi.ObservableKernel

/-! The two-sided Takagi height has precisely the branch similarities used
in the entropy theorem. The phase changes by the actual physical translation. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal ProbabilityTheory Topology

/-- Equation (B), including the exact state and branch translation, for
every real offset and every possible child input. -/
theorem torusHeight_branch {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (V : PhaseSpace) (d t : ℝ) :
    torusHeight b lam V ((t+d)/b) = lam*torusHeight b lam (phaseShift V) d+
      lam*torusHeight b lam (phaseShift V+translationOrbit b d) t := by
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  have lifts (j : ℤ) := QuotientAddGroup.mk_surjective (V j)
  choose W lift using lifts
  have e : (fun j => (W j : PhaseCircle))=V := funext lift
  have sh : (fun j => (shift W 1 j:PhaseCircle)) = phaseShift V := by rw [←e]; rfl
  have phys : (fun j => (physical (shift W 1) b d j:PhaseCircle))=phaseShift V+translationOrbit b d := by
    rw [←sh]; funext k; exact AddCircle.coe_add ..
  rw [←phys,←sh,←e,torusHeight_of_real,torusHeight_of_real,torusHeight_of_real]
  rw [height_scale b0.ne' l0.ne' W 1 ((t+d)/b),pow_one,pow_one,
    show b*((t+d)/b)=d+t by field_simp; ring,
    height_translate tent_lipschitz tent_norm_le hb hs h1]
  ring

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]

set_option maxHeartbeats 850000 in
theorem measurable_height_state (V : S → PhaseSpace) (mV : Measurable V) {b lam : ℝ}
    (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    Measurable (fun z : S × ℝ => torusHeight b lam (V z.1) z.2) := by
  let G (z : S × ℝ) : PhaseSpace × ℝ := (V z.1,z.2)
  have mv' : Measurable (fun z : S × ℝ => V z.1) := mV.comp measurable_fst
  have mg : Measurable G := mv'.prodMk (measurable_snd : Measurable (Prod.snd : S × ℝ → ℝ))
  have mh := (measurable_torusHeight hb hs h1).comp mg
  exact mh

set_option maxHeartbeats 850000 in
/-- Passing from the conditional input to the height preserves the actual
weighted branch law with contraction λ. Only the horizontal branch law and
the geometric update are hypotheses. -/
theorem takagi_height_similarity_branch {μ : Measure X} (T : X → X) (s : X → S) (y : X → ℝ)
    (V : S → PhaseSpace) (mV : Measurable V) (d : S → ℝ)
    (ρ ν : Kernel S ℝ) [IsFiniteKernel ρ] [IsMarkovKernel ν]
    {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (next : ∀ᵐ x ∂μ, V (s (T x))=phaseShift (V (s x))+translationOrbit b (d (s x)) ∧ y (T x)=b*y x-d (s x))
    (input : ∀ᵐ x ∂μ, ρ (s x)=ρ (s x) univ • (ν (s (T x))).map (fun t => (t+d (s x))/b)) :
    let F (z : S × ℝ) := torusHeight b lam (V z.1) z.2
    let H : Measurable F := measurable_height_state V mV hb hs h1
    SimilarityBranch (μ := μ) T s (fun x => F (s x,y x)) (observableKernel ρ F H) (observableKernel ν F H) lam := by
  intro F H
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  filter_upwards [next,input] with x nx law
  let c := lam*torusHeight b lam (phaseShift (V (s x))) (d (s x))
  let f (z : ℝ) := c+lam*z
  let h (z : ℝ) := (z+d (s x))/b
  have id (z : ℝ) : F (s x,h z)=f (F (s (T x),z)) := by
    simpa [F,h,f,c,nx.1] using torusHeight_branch hb hs h1 (V (s x)) (d (s x)) z
  refine ⟨f,fun a b' => ?_,?_,?_⟩
  · simp only [Real.dist_eq,f,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos l0]
  · have eq : h (y (T x))=y x := by dsimp [h]; rw [nx.2]; field_simp [b0.ne']
    exact (id (y (T x))).symm.trans (congrArg (fun z => F (s x,z)) eq)
  · rw [observableKernel_univ]
    change (ρ (s x)).map (fun z => F (s x,z)) =
      ρ (s x) univ • ((ν (s (T x))).map (fun z => F (s (T x),z))).map f
    have mf : Measurable f := measurable_const.add (measurable_const.mul measurable_id)
    have mh : Measurable h := (measurable_id.add_const _).div_const _
    conv_lhs => rw [law]
    have mp (a : S) : Measurable (fun z => F (a,z)) := H.comp measurable_prodMk_left
    rw [Measure.map_smul,Measure.map_map (mp (s x)) mh,Measure.map_map mf (mp (s (T x)))]
    exact congrArg (fun g : ℝ → ℝ => ρ (s x) univ • (ν (s (T x))).map g) (funext id)

end Takagi.Prof