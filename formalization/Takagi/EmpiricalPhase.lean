import Takagi.PhysicalWindow
import Takagi.RemoteFuture
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Empirical probability laws of the prescribed physical phase. Weak
cluster points preserve the shift and every translation in the orbit group. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

/-- Uniform sampling of a phase over a finite set of times. Empty initial
windows use the time-zero point. The physical windows are eventually nonempty. -/
def samplePhase (S : Finset ℕ) (θ : ℕ → PhaseSpace) : ProbabilityMeasure PhaseSpace :=
  if h : S.Nonempty then
    ⟨(PMF.uniformOfFinset S h).toMeasure.map θ,
      isProbabilityMeasure_map (measurable_of_countable (f := θ)).aemeasurable⟩
  else ⟨Measure.dirac (θ 0),inferInstance⟩

theorem integral_samplePhase (S : Finset ℕ) (h : S.Nonempty) (θ : ℕ → PhaseSpace)
    (f : PhaseSpace →ᵇ ℝ) :
    ∫ z, f z ∂(samplePhase S θ : Measure PhaseSpace) =
      (S.card:ℝ)⁻¹*∑ j ∈ S, f (θ j) := by
  let m := (PMF.uniformOfFinset S h).toMeasure
  have meas := (measurable_of_countable (f := θ)).aemeasurable (μ := m)
  have ok : Integrable (fun j => f (θ j)) m := (f.integrable (m.map θ)).comp_aemeasurable meas
  simp only [samplePhase,dif_pos h]
  change ∫ z, f z ∂m.map θ = _
  rw [integral_map meas f.continuous.measurable.aestronglyMeasurable,
    PMF.integral_eq_tsum _ _ ok, tsum_eq_sum (s := S), Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [PMF.uniformOfFinset_apply_of_mem _ hj,smul_eq_mul]
  · intro j hj
    simp [PMF.uniformOfFinset_apply_of_not_mem _ hj]

def physicalPhase (b : ℝ) (V : PhaseSpace) (x : ℝ) (j : ℕ) : PhaseSpace :=
  (fun k : ℤ => V (k+j))+translationOrbit b (b^j*x)

noncomputable def phaseShift : C(PhaseSpace,PhaseSpace) :=
  ⟨fun z j => z (j+1),continuous_pi (fun j => continuous_apply (j+1))⟩

private lemma physicalPhase_succ {b : ℝ} (hb : b≠0) (V : PhaseSpace) (x : ℝ) (j : ℕ) :
    phaseShift (physicalPhase b V x j) = physicalPhase b V x (j+1) := by
  funext k
  change V (k+1+j)+((b^(k+1)*(b^j*x):ℝ):PhaseCircle) =
    V (k+((j+1:ℕ):ℤ))+((b^k*(b^(j+1)*x):ℝ):PhaseCircle)
  rw [zpow_add_one₀ hb,pow_succ]
  push_cast
  ring_nf

/-- Weak limits turn asymptotic invariance of all test integrals into an
equality of Borel measures. -/
private lemma limit_preserves (seq : ℕ → ProbabilityMeasure PhaseSpace) (T : C(PhaseSpace,PhaseSpace))
    (asym : ∀ f : PhaseSpace →ᵇ ℝ, Tendsto (fun k =>
      (∫ z, f (T z) ∂(seq k : Measure PhaseSpace)) - ∫ z, f z ∂(seq k : Measure PhaseSpace))
      atTop (𝓝 0)) {μ : ProbabilityMeasure PhaseSpace} (cluster : MapClusterPt μ atTop seq) :
    MeasurePreserving T (μ : Measure PhaseSpace) μ := by
  obtain ⟨L,below,lim⟩ := mapClusterPt_iff_ultrafilter.1 cluster
  refine ⟨T.continuous.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map T.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have F := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lim
  have full := (F (f.compContinuous T)).sub (F f)
  exact sub_eq_zero.mp (tendsto_nhds_unique full ((asym f).mono_left below))

/-- The probability sampled on the dyadic window K=k+1. -/
def physicalWindowLaw (b A B : ℝ) (V : PhaseSpace) (x : ℝ) (k : ℕ) : ProbabilityMeasure PhaseSpace :=
  samplePhase (Finset.Ico (windowStart A k) (windowStop B k)) (physicalPhase b V x)

/-- Every weak accumulation point of the true phase-window laws is jointly
invariant under the shift and all physical orbit translations. This includes
an arbitrary prescribed phase and the deterministic zero phase. -/
theorem physical_window_stationarity {b A B : ℝ} (hb : 1<b) (hB : 0<B) (hBA : B<A)
    (V : PhaseSpace) (v : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ μ : ProbabilityMeasure PhaseSpace,
    MapClusterPt μ atTop (physicalWindowLaw b A B V x) →
      MeasurePreserving phaseShift (μ : Measure PhaseSpace) μ ∧
        ∀ w : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+w.val) (μ : Measure PhaseSpace) μ := by
  let l := windowStart A
  let r := windowStop B
  obtain ⟨hl,hr,order,len,_,left,right⟩ := physical_window_rates hB hBA
  have ae := prescribed_phase_window_invariance hb V l r hl hr (order.mono (fun _ h => h.le)) left right v
  filter_upwards [ae] with x invariance
  intro μ cl
  let θ := physicalPhase b V x
  let seq := physicalWindowLaw b A B V x
  let S (k : ℕ) := Finset.Ico (l k) (r k)
  have calcInt (f : PhaseSpace →ᵇ ℝ) (k : ℕ) (hk : l k<r k) :
      ∫ z, f z ∂(seq k : Measure PhaseSpace) = ((r k-l k:ℕ):ℝ)⁻¹*∑ j ∈ S k, f (θ j) := by
    simpa [S,Nat.card_Ico] using integral_samplePhase (S k) (Finset.nonempty_Ico.mpr hk) θ f
  have diffInt (T : C(PhaseSpace,PhaseSpace)) (f : PhaseSpace →ᵇ ℝ) (k : ℕ) (hk : l k<r k) :
      (∫ z, f (T z) ∂(seq k : Measure PhaseSpace)) - (∫ z, f z ∂(seq k : Measure PhaseSpace)) =
        ((r k-l k:ℕ):ℝ)⁻¹*∑ j ∈ S k, (f (T (θ j))-f (θ j)) := by
    rw [Finset.sum_sub_distrib,mul_sub,←calcInt f k hk]
    exact congrArg (fun u => u-∫ z, f z ∂(seq k : Measure PhaseSpace)) (calcInt (f.compContinuous T) k hk)
  constructor
  · apply limit_preserves seq phaseShift _ cl
    intro f
    have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp len
    have lim := grow.const_div_atTop (2*‖f‖)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ lim
    filter_upwards [order] with k hk
    rw [diffInt phaseShift f k hk]
    have shift (j : ℕ) : phaseShift (θ j)=θ (j+1) := physicalPhase_succ (zero_lt_one.trans hb).ne' V x j
    simp_rw [shift]
    rw [show ∑ j ∈ S k, (f (θ (j+1))-f (θ j))=f (θ (r k))-f (θ (l k)) from
      Finset.sum_Ico_sub (fun j => f (θ j)) hk.le]
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤((r k-l k:ℕ):ℝ)⁻¹),div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [norm_sub_le (f (θ (r k))) (f (θ (l k))), f.norm_coe_le_norm (θ (r k)), f.norm_coe_le_norm (θ (l k))]
  · intro w
    let T : C(PhaseSpace,PhaseSpace) := ⟨fun z => z+w.val,continuous_id.add continuous_const⟩
    apply limit_preserves seq T _ cl
    intro f
    let fC : C(PhaseSpace,ℂ) := ⟨fun z => (f z:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
    have h := (Complex.continuous_re.tendsto 0).comp (invariance fC w)
    apply h.congr'
    filter_upwards [order] with k hk
    rw [diffInt T f k hk]
    dsimp only [Function.comp_def]
    change ((((r k-l k:ℕ):ℂ)⁻¹)*(∑ j ∈ S k, ((f (θ j+w.val):ℂ)-(f (θ j):ℂ)))).re=_
    rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]
    simp [T]

end Takagi
