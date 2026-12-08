import Takagi.SharpTransfer
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.StripMass
import Takagi.Prof.WitnessGrid
import Takagi.Prof.GoodScales
import Takagi.Prof.DyadicTransfer
import Takagi.Prof.WindowSquare
import Takagi.Prof.ZeroPhaseLaw
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.BranchInformation
import Takagi.Prof.TransferDensity

/-! The transfer implication of Theorem A for all real bases. Its stationary
hypothesis is stated solely in terms of sublevel masses of the original
two-sided height. It is an input to the sharp conclusion. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped ENNReal Topology

/-- At almost every center the height image of length on [-1,2] satisfies
every exponent strictly below t. -/
def HeightLowerForLaw (b lam : ℝ) (μ : ProbabilityMeasure PhaseSpace) (t : ℝ) : Prop :=
    ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) 1)).prod (μ : Measure PhaseSpace),
    ∀ a : ℝ, 0<a → a<t → ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam z.2 y-torusHeight b lam z.2 z.1|≤r}
        ≤ ENNReal.ofReal (r^a)

/-- The full stationary height bound for a single law. -/
abbrev HeightOneForLaw (b lam : ℝ) (μ : ProbabilityMeasure PhaseSpace) := HeightLowerForLaw b lam μ 1

/-- Height dimension one at every jointly stationary law in the family. -/
def StationaryHeightOne (b lam : ℝ) (Y : Set PhaseSpace) : Prop :=
  ∀ μ ∈ stationaryLawsOn b Y, HeightOneForLaw b lam μ

private lemma geometric_height_test {lam a C T : ℝ} (hl : 0<lam) (h1 : lam<1) (ha : 0<a)
    (ha1 : a<T) (hC : 0<C) {mass : ℝ → ℝ≥0∞}
    (H : ∀ t : ℝ, 0<t → t<T → ∀ᶠ r : ℝ in 𝓝[>] 0, mass r ≤ ENNReal.ofReal (r^t)) :
    ∀ᶠ n : ℕ in atTop, mass (C*lam^n) < ENNReal.ofReal ((lam^a)^n/2) := by
  let t := (a+T)/2
  have above : a<t := by dsimp [t]; linarith
  have below : t<T := by dsimp [t]; linarith
  have lim : Tendsto (fun n : ℕ => C*lam^n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl.le h1).const_mul C,
      Eventually.of_forall (fun n => mul_pos hC (pow_pos hl n))⟩
  have P := Real.rpow_pos_of_pos hl (t-a)
  have Q := Real.rpow_lt_one hl.le h1 (sub_pos.mpr above)
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one P.le Q).const_mul (C^t)
  filter_upwards [lim.eventually (H t (ha.trans above) below),
    decay.eventually (gt_mem_nhds (show (C^t)*0<1/2 by norm_num))] with n small cutoff
  apply small.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
  have eq : lam^t=(lam^(t-a))*lam^a := by rw [←Real.rpow_add hl,sub_add_cancel]
  rw [Real.mul_rpow hC.le (pow_nonneg hl.le _),←Real.rpow_pow_comm hl.le t n,eq,mul_pow,←mul_assoc]
  linarith [mul_lt_mul_of_pos_right cutoff (pow_pos (Real.rpow_pos_of_pos hl a) n)]

private lemma subcritical_test_exponent {b lam : ℝ} (hb : 1<b) (hl : 0<lam) (h1 : lam<1)
    (a t : ℝ) : 1-a*Real.log (lam^(t*a))/Real.log 2*(1/Real.logb 2 lam⁻¹-1/Real.logb 2 b) =
      1+(1+Real.log lam/Real.log b)*t*a^2 := by
  rw [Real.log_rpow hl]
  simp only [Real.logb,Real.log_inv]
  field_simp [(Real.log_pos hb).ne',(Real.log_neg hl h1).ne,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  ring

/-- Transfer of a stationary lower height dimension t to the full one-sided
graph measure of each prescribed phase. The exponent is 1+(1−α)t,
where α=−log(λ)/log(b). The hypotheses concern every jointly stationary law. -/
theorem prescribed_phase_lower_local_dimension {b lam t : ℝ} (hb : 1<b) (hs : b⁻¹<lam)
    (h1 : lam<1) [NoCancel b lam] (ht : 0≤t)
    {Y : Set PhaseSpace} (hc : IsClosed Y) (sh : MapsTo phaseShift Y Y)
    (tr : ∀ w : orbitGroup b, MapsTo (fun z : PhaseSpace => z+w.val) Y Y)
    (heightLower : ∀ μ ∈ stationaryLawsOn b Y, HeightLowerForLaw b lam μ t)
    {V : ℤ → ℝ} (hV : (fun i => (V i:PhaseCircle)) ∈ Y)
    {I : Set ℝ} (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    let d := 1+(1+Real.log lam/Real.log b)*t
    let μ := graphMeasure b lam (fun n => V n) I
    ∀ᵐ z ∂μ, ∀ s : ℝ, s<d → ∀ᶠ r : ℝ in 𝓝[>] 0,
      s ≤ Real.log (μ (ball z r)).toReal / Real.log r := by
  intro d μ
  let θ (n : ℕ) := V n
  let ρ := volume.restrict (Ioc (0:ℝ) 1)
  letI : IsProbabilityMeasure ρ := ⟨by simp [ρ,Real.volume_Ioc]⟩
  have unit : ∀ᵐ x ∂ρ, x ∈ Icc 0 1 :=
    Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioc) (fun _ hx => ⟨hx.1.le,hx.2⟩)
  have bl := zero_lt_one.trans hb
  have hl := (inv_pos.mpr bl).trans hs
  have lb := Real.log_pos hb
  have ll := Real.log_lt_log (inv_pos.mpr bl) hs
  rw [Real.log_inv] at ll
  have ratio : -1 < Real.log lam/Real.log b := (lt_div_iff₀ lb).2 (by linarith)
  have dp : 0<d := by dsimp [d]; nlinarith [mul_nonneg (by linarith : 0≤1+Real.log lam/Real.log b) ht]
  letI : IsProbabilityMeasure μ := graphMeasure_probability hl.le h1 θ hi hI
  obtain ⟨B,hB,transfer⟩ := tent_stationary_graph_ball_transfer hb hs h1
  have test (q : ℚ) (hq : 0<(q:ℝ)) (qd : (q:ℝ)<d) :
      ∀ᵐ z ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, μ (ball z r) ≤ ENNReal.ofReal (r^(q:ℝ)) := by
    by_cases zero : t=0
    · have low : (q:ℝ)<1 := by simpa [d,zero] using qd
      obtain ⟨e,he,bound⟩ := tent_graphMeasure_power_gain hb hs h1
      apply Eventually.of_forall
      intro z
      filter_upwards [bound θ I hi hI,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with r small hr
      rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal ((small z).trans (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le (low.trans he).le))
    have tp := ht.lt_of_ne' zero
    have tend : Tendsto (fun a : ℝ => 1+(1+Real.log lam/Real.log b)*t*a^2) (𝓝[<] 1) (𝓝 d) := by
      have cont : Continuous (fun a : ℝ => 1+(1+Real.log lam/Real.log b)*t*a^2) := by fun_prop
      simpa [d] using (cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    have close : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨a,near,good⟩ := (close.and (tend.eventually (lt_mem_nhds qd))).exists
    have scale := fun (ν : ProbabilityMeasure PhaseSpace) (hν : ν ∈ stationaryLawsOn b Y) =>
      (show ∀ᵐ z ∂ρ.prod (ν : Measure PhaseSpace), _ from heightLower ν hν).mono (fun z H =>
        geometric_height_test hl h1 (mul_pos tp near.1) (mul_lt_of_lt_one_right tp near.2) (by linarith : 0<B+1) H)
    apply transfer (lam^(t*a)) a (Real.rpow_pos_of_pos hl _) (Real.rpow_le_one hl.le h1.le (mul_nonneg ht near.1.le))
      near.1.le near.2 Y hc sh tr ρ unit scale V hV I hi hI q hq.le
    rwa [subcritical_test_exponent hb hl h1]
  have tests (q : ℚ) : ∀ᵐ z ∂μ, 0<(q:ℝ) → (q:ℝ)<d →
      ∀ᶠ r : ℝ in 𝓝[>] 0, μ (ball z r) ≤ ENNReal.ofReal (r^(q:ℝ)) := by
    by_cases H : 0<(q:ℝ) ∧ (q:ℝ)<d
    · exact (test q H.1 H.2).mono (fun _ h _ _ => h)
    · exact Eventually.of_forall (fun _ h₁ h₂ => (H ⟨h₁,h₂⟩).elim)
  filter_upwards [ae_all_iff.2 tests,ae_positive_balls μ] with z all pos
  intro s hsd
  obtain ⟨q,hq,qd⟩ := exists_rat_btwn (max_lt hsd dp)
  filter_upwards [all q ((le_max_right s 0).trans_lt hq) qd,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)]
    with r mass r01
  have mr := ENNReal.toReal_mono ENNReal.ofReal_ne_top mass
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg r01.1.le _)] at mr
  have logBound := Real.log_le_log ((ENNReal.toReal_pos (pos r r01.1).ne' (measure_ne_top μ _))) mr
  rw [Real.log_rpow r01.1] at logBound
  exact ((le_max_left s 0).trans_lt hq).le.trans ((le_div_iff_of_neg (Real.log_neg r01.1 r01.2)).2 logBound)

/-- Both sharp conclusions for the original one-sided graph at each phase
in the closed family follow from stationary height dimension one. In
particular, the passage from stationary estimates to a fixed zero phase is
fully included in this implication. -/
theorem sharp_graph_of_stationary_height {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    {Y : Set PhaseSpace} (hc : IsClosed Y) (sh : MapsTo phaseShift Y Y)
    (tr : ∀ w : orbitGroup b, MapsTo (fun z : PhaseSpace => z+w.val) Y Y)
    (heightOne : StationaryHeightOne b lam Y) {V : ℤ → ℝ} (hV : (fun i => (V i:PhaseCircle)) ∈ Y)
    {I : Set ℝ} (hi : (interior I).Nonempty) (hI : Bornology.IsBounded I) :
    let d := 2+Real.log lam/Real.log b
    dimH (graph b lam (fun n => V n) I)=ENNReal.ofReal d ∧
      ExactDimensional (graphMeasure b lam (fun n => V n) I) d := by
  apply (supercritical_conclusions_iff_lower hb hs h1 (fun n => V n) hi hI).2
  have H := prescribed_phase_lower_local_dimension (t := 1) hb hs h1 zero_le_one hc sh tr heightOne hV hi hI
  simpa only [mul_one,←add_assoc,one_add_one_eq_two] using H

/-- The conditional Hausdorff dimension formula also holds on unbounded
intervals. A ball in the interior supplies the lower bound. -/
theorem prescribed_phase_graph_dimension {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    {Y : Set PhaseSpace} (hc : IsClosed Y) (sh : MapsTo phaseShift Y Y)
    (tr : ∀ w : orbitGroup b, MapsTo (fun z : PhaseSpace => z+w.val) Y Y)
    (heightOne : StationaryHeightOne b lam Y) {V : ℤ → ℝ} (hV : (fun i => (V i:PhaseCircle)) ∈ Y)
    {I : Set ℝ} (hi : (interior I).Nonempty) :
    dimH (graph b lam (fun n => V n) I)=ENNReal.ofReal (2+Real.log lam/Real.log b) := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have nonempty : (interior (ball x r)).Nonempty := by
    rw [isOpen_ball.interior_eq]
    exact ⟨x,mem_ball_self hr⟩
  have lower := (sharp_graph_of_stationary_height hb hs h1 hc sh tr heightOne hV nonempty isBounded_ball).1
  apply le_antisymm (graph_dim_supercritical_upper hb hs h1 _ I)
  rw [←lower]
  exact dimH_mono (image_mono sub)

end Takagi.Prof