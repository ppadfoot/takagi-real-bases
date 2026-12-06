import Takagi.WeakProjectionTest

/-! Fixed-direction projection estimate on the actual marked limit of
the original prefix windows. Grid translations are part of the record. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- If the scalar output of the original source has entropy rate v,
the pair marginal of every marked limit of these quadratic windows
has mean projected information at depth m at most ((m+1)v+5)/(m log 2).
The source, direction and original prefix windows are shared throughout. -/
private theorem marked_window_of_increments {Ω S0 W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace S0]
    [MeasurableSpace W] [MeasurableSpace Z] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Ω → S0} {a u : Ω → Fin 2 → ℝ} {w : ℕ → Ω → W} (ms : Measurable s)
    (ma : Measurable a) (mu : Measurable u) (mw : ∀ n, Measurable (w n)) (θ : ℝ)
    (J : ℕ → ℝ) {v : ℝ} (rate : Tendsto (fun n : ℕ => J n/n) atTop (𝓝 v))
    (step : ∀ n i l : ℕ, (∫ x, projectedInformation l θ (cellWindowPair μ (fun x => ((s x,a x),w n x)) a u (n+i) x).1 ∂μ)*
      (-Real.log (((2:ℝ)⁻¹)^(l+1)))≤J (n+i+(l+1))-J (n+i)+5) :
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod μ
    let Y n := sampledWindowPair μ len s a u (w n) n
    ∀ {z : (ℕ → ℕ) × Ω → Z}, Measurable z → ∀ {k : ℕ → ℕ} {Q : Kernel Z PlanarPair} [IsMarkovKernel Q],
      StrictMono k → MarkedSampleLimit M z Y k Q → ∀ l : ℕ,
      (∫ p, projectedInformation l θ p.2.1 ∂(M.map z ⊗ₘ Q)) * (((l+1:ℕ):ℝ)*Real.log 2) ≤ ((l+2:ℕ):ℝ)*v+5 := by
  intro len M Y z mz k Q _ mk lim l
  let data n (x : Ω) := ((s x,a x),w n x)
  have md n : Measurable (data n) := (ms.prodMk ma).prodMk (mw n)
  have my n : Measurable (Y n) := (selected_cell_pair μ len ms ma mu (mw n) n).1
  let S n i := cellWindowPair μ (data n) a u (n+i)
  let L := ((l+2:ℕ):ℝ)*Real.log 2
  have lp : 0<L := mul_pos (by positivity) (Real.log_pos (by norm_num))
  let T (p : PlanarPair) := projectedInformation (l+1) θ p.1
  have mt : Measurable T := (measurable_projectedInformation _).comp (measurable_const.prodMk measurable_fst)
  have bt p : ‖T p‖≤1 := by
    have h := projectedInformation_bounds (l+1) θ p.1
    simpa only [T,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have avg (n : ℕ) (np : 0<n) : (∫ x, T (Y n x) ∂M)=(∑ j ∈ Finset.range (n*n), ∫ x, T (S n j x) ∂μ)/(n:ℝ)^2 := by
    have e := sampled_window_mean_test μ len ms ma mu (mw n) n T mt 1 bt
    have size : len n+1=n*n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero np.ne' np.ne'))
    change (∫ x, T (Y n x) ∂M)=((len n+1:ℕ):ℝ)⁻¹*∑ i ∈ Finset.range (len n+1), ∫ x, T (S n i x) ∂μ at e
    simpa only [size,←div_eq_inv_mul,Nat.cast_mul,pow_two] using e
  have cost (m : ℕ) : -Real.log (((2:ℝ)⁻¹)^m)=(m:ℝ)*Real.log 2 := by simp [Real.log_pow,Real.log_inv]
  have final := lim.projected_upper M mz my (E := Set.univ) MeasurableSet.univ θ l (B := ((l+2:ℕ):ℝ)*v+5)
  simp only [preimage_univ,Measure.restrict_univ,integral_mul_const,cost] at final
  apply final; intro ε ep
  have small := projected_window_of_increments J _ rate step (l+1) (ε/L) (div_pos ep lp)
  filter_upwards [mk.tendsto_atTop.eventually small,mk.tendsto_atTop.eventually (eventually_gt_atTop (0:ℕ))] with i h hi
  change (∫ x, T (Y (k i) x) ∂M)*L ≤ _
  rw [avg _ hi]
  have H := mul_le_mul_of_nonneg_right h lp.le
  change _ ≤ (v/Real.log 2+5/L+ε/L)*L at H
  refine H.trans_eq ?_
  have eq : v/Real.log 2*L=((l+2:ℕ):ℝ)*v := by
    dsimp [L]; field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']; ring
  rw [add_mul,add_mul,eq,div_mul_cancel₀ _ lp.ne',div_mul_cancel₀ _ lp.ne']

/-- If the scalar output of the original source has entropy rate v,
the pair marginal of every marked limit of these quadratic windows
has mean projected information at depth m at most ((m+1)v+5)/(m log 2).
The source, direction and original prefix windows are shared throughout. -/
theorem marked_window_fixed_projection {Ω S0 W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace S0]
    [MeasurableSpace W] [MeasurableSpace Z] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Ω → S0} {a u : Ω → Fin 2 → ℝ} {w : ℕ → Ω → W} (ms : Measurable s)
    (ma : Measurable a) (mu : Measurable u) (mw : ∀ n, Measurable (w n)) (θ : ℝ)
    (it : ∀ i, Integrable (fun x => -Real.log (μ.real ((outputIndex θ i ∘ u) ⁻¹' {outputIndex θ i (u x)}))) μ)
    {v : ℝ} (rate : Tendsto (fun n : ℕ => observationEntropy μ (outputIndex θ n ∘ u)/n) atTop (𝓝 v)) :
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod μ
    let Y n := sampledWindowPair μ len s a u (w n) n
    ∀ {z : (ℕ → ℕ) × Ω → Z}, Measurable z → ∀ {k : ℕ → ℕ} {Q : Kernel Z PlanarPair} [IsMarkovKernel Q],
      StrictMono k → MarkedSampleLimit M z Y k Q → ∀ l : ℕ,
      (∫ p, projectedInformation l θ p.2.1 ∂(M.map z ⊗ₘ Q)) * (((l+1:ℕ):ℝ)*Real.log 2) ≤ ((l+2:ℕ):ℝ)*v+5 := by
  apply marked_window_of_increments μ ms ma mu mw θ _ rate
  intro n i l
  let data x := ((s x,a x),w n x)
  have md : Measurable data := (ms.prodMk ma).prodMk (mw n)
  let origin (p : (S0 × (Fin 2 → ℝ)) × W) := p.1.2
  simpa only [integral_mul_const] using shifted_projected_cell_entropy_increment μ md mu origin measurable_fst.snd θ (n+i) l it

/-- If the scalar output of the original source has entropy rate v,
the pair marginal of every marked limit of these quadratic windows
has mean projected information at depth m at most ((m+1)v+5)/(m log 2).
The source, direction and original prefix windows are shared throughout. -/
theorem marked_window_reference_projection {Ω S0 W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace S0]
    [MeasurableSpace W] [MeasurableSpace Z] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Ω → S0} {a u : Ω → Fin 2 → ℝ} {w : ℕ → Ω → W} (ms : Measurable s)
    (ma : Measurable a) (mu : Measurable u) (mw : ∀ n, Measurable (w n)) (θ : ℝ)
    (κ : Kernel S0 ℝ) [IsMarkovKernel κ]
    (nz : ∀ i, ∀ᵐ x ∂μ, κ (s x) (scalarAddress i ⁻¹' {outputIndex θ i (u x)})≠0)
    (it : ∀ i, Integrable (fun x => scalarCellInfo (κ (s x)) i (planarForm θ (u x))) μ)
    {v : ℝ} (rate : Tendsto (fun n : ℕ => (∫ x, scalarCellInfo (κ (s x)) n (planarForm θ (u x)) ∂μ)/n) atTop (𝓝 v)) :
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod μ
    let Y n := sampledWindowPair μ len s a u (w n) n
    ∀ {z : (ℕ → ℕ) × Ω → Z}, Measurable z → ∀ {k : ℕ → ℕ} {Q : Kernel Z PlanarPair} [IsMarkovKernel Q],
      StrictMono k → MarkedSampleLimit M z Y k Q → ∀ l : ℕ,
      (∫ p, projectedInformation l θ p.2.1 ∂(M.map z ⊗ₘ Q)) * (((l+1:ℕ):ℝ)*Real.log 2) ≤ ((l+2:ℕ):ℝ)*v+5 := by
  apply marked_window_of_increments μ ms ma mu mw θ _ rate
  intro n i l
  let data x := ((s x,a x),w n x)
  have md : Measurable data := (ms.prodMk ma).prodMk (mw n)
  let origin (p : (S0 × (Fin 2 → ℝ)) × W) := p.1.2
  let prior : Kernel ((S0 × (Fin 2 → ℝ)) × W) ℝ := κ.comap (fun p : (S0 × (Fin 2 → ℝ)) × W => p.1.1) measurable_fst.fst
  simpa only [integral_mul_const] using reference_projected_cell_increment μ md mu origin measurable_fst.snd θ (n+i) l prior nz it

end Takagi
