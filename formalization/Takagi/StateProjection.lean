import Takagi.ScalarReferenceRate

/-! The finite-window bound for a slope recorded in the state. On an
affine piece the state can contain both the resampling parameter and
the piece label. The scalar hypothesis concerns the original source. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- An exact-dimensional scalar image at a recorded slope bounds the
projected information of the actual prefix-conditioned cells at that
slope throughout the quadratic windows. No regularity of the slope as
a function of the state beyond measurability is required. -/
theorem recorded_direction_window_upper {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {a u : Ω → Fin 2 → ℝ} {w : ℕ → Ω → W}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u) (mw : ∀ n, Measurable (w n))
    {θ : S → ℝ} (mθ : Measurable θ) (κ : Kernel S ℝ) [IsMarkovKernel κ]
    (joint : μ.map (fun x => (s x,planarForm (θ (s x)) (u x))) = μ.map s ⊗ₘ κ)
    {R : ℝ} (hR : 0 ≤ R) (supp : ∀ v, ∀ᵐ y ∂κ v, y ∈ Icc (-R) R)
    {t : ℝ} (t1 : t ≤ 1) (rate : ∀ᵐ x ∂μ, Tendsto (fun r : ℝ =>
      Real.log ((κ (s x)).real (ball (planarForm (θ (s x)) (u x)) r)) / Real.log r) (𝓝[>] 0) (𝓝 t)) :
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod μ
    let Y n := sampledWindowPair μ len s a u (w n) n
    ∀ l : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ p, projectedInformation l (θ (s p.2)) (Y n p).1 ∂M) ≤ t + 5/(((l+1:ℕ):ℝ)*Real.log 2) + ε := by
  intro len M Y
  let y x := planarForm (θ (s x)) (u x)
  have my : Measurable y := by unfold y planarForm; fun_prop
  obtain ⟨nz,it,rates⟩ := scalar_address_information_rate μ κ ms my joint hR supp t1 rate
  let data n (x : Ω) := ((s x,a x),w n x)
  have md n : Measurable (data n) := (ms.prodMk ma).prodMk (mw n)
  let cell n j := cellWindowPair μ (data n) a u (n+j)
  let score n j l := ∫ x, projectedInformation l (θ (s x)) (cell n j x).1 ∂μ
  let J (i : ℕ) := ∫ x, scalarCellInfo (κ (s x)) i (y x) ∂μ
  have indexed := projected_window_of_increments J score rates (by
    intro n j l
    let source : Kernel ((S × (Fin 2 → ℝ)) × W) ℝ := κ.comap (fun z : (S × (Fin 2 → ℝ)) × W => z.1.1) measurable_fst.fst
    simpa only [integral_mul_const] using state_projected_cell_increment μ (md n) mu
      (fun z => z.1.2) measurable_fst.snd (fun z => θ z.1.1) (mθ.comp measurable_fst.fst)
      (n+j) l source nz it)
  intro l ε hε
  filter_upwards [indexed l ε hε,eventually_gt_atTop (0:ℕ)] with n hn hp
  let g (j : ℕ) (x : Ω) := projectedInformation l (θ (s x)) (cell n j x).1
  have mg j : Measurable (g j) := (measurable_projectedInformation l).comp
    ((mθ.comp ms).prodMk (measurable_cell_pair μ (md n) ma mu (n+j)).fst)
  have cap j x : ‖g j x‖ ≤ 1 := by
    have H := projectedInformation_bounds l (θ (s x)) (cell n j x).1
    simpa only [g,Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  have size : len n+1=n*n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne' hp.ne'))
  have avg := integral_uniform_window_depth μ len n g mg 1 cap
  have eq : (∫ p, projectedInformation l (θ (s p.2)) (Y n p).1 ∂M) = ∫ p, g (p.1 n) p.2 ∂M := by
    apply integral_congr_ae
    filter_upwards [(selected_cell_pair μ len ms ma mu (mw n) n).2] with p e
    exact congrArg (fun q : PlanarPair => projectedInformation l (θ (s p.2)) q.1) e
  rw [eq,avg]
  simpa only [size,←div_eq_inv_mul,Nat.cast_mul,pow_two,div_eq_mul_inv,mul_assoc,
    mul_inv_cancel₀ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',mul_one] using hn

end Takagi
