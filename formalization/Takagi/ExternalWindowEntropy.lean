import Takagi.ConjugateEntropyCover
import Takagi.ScalarReferenceRate

/-! Quadratic-window entropy of an actual differentiable external
observation. The prefix changes from window to window and the grid
origin may be random. Bounded derivative slices have a coarse-address
cost independent of the window and of the output depth. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

set_option maxHeartbeats 850000 in
/-- On any probability source where the external derivative has modulus at
most m almost surely, the actual clipped fine-address information given
the prefix and planar cell costs at most l times the scalar entropy rate
plus 2m+5 in the quadratic-window limit. A restricted and normalized
source can be used directly. -/
theorem differentiable_external_window_entropy {Ω S W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {u o : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (mu : Measurable u) (mo : Measurable o)
    (w : ℕ → Ω → W) (mw : ∀ n, Measurable (w n)) {F : S × ℝ → ℝ} (mF : Measurable F)
    (m : ℕ) (der : ∀ᵐ x ∂μ, ∃ a : ℝ, |a|≤m ∧ HasDerivAt (fun h => F (s x,h)) a (u x 0))
    (κ : Kernel S ℝ) [IsMarkovKernel κ] {R t : ℝ} (R0 : 0≤R) (t1 : t≤1)
    (supp : ∀ z, ∀ᵐ y ∂κ z, y ∈ Icc (-R) R) :
    let Y x := u x 1+F (s x,u x 0)
    μ.map (fun x => (s x,Y x))=μ.map s ⊗ₘ κ →
    (∀ᵐ x ∂μ, Tendsto (fun r : ℝ => Real.log ((κ (s x)).real (ball (Y x) r))/Real.log r)
      (𝓝[>] 0) (𝓝 t)) →
    let data n k x := (((s x,o x),translatedCell (o x) (u x) k),w n x)
    let j k x := scalarAddress k (Y x)
    let score n k l (L : ℝ) x := min L
      (-Real.log ((condDistrib (j (k+l)) (data n k) μ (data n k x)).real {j (k+l) x}))
    ∀ (l : ℕ) (L ε : ℝ), 0≤L → 0<ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range (n*n), ∫ x, score n (n+i) l L x ∂μ)/(n:ℝ)^2
        ≤ l*(t*Real.log 2)+(2*(m+2)+1:ℕ)+ε := by
  intro Y joint rate data j score l L ε hL ep
  have my : Measurable Y := ((measurable_pi_apply 1).comp mu).add
    (mF.comp (ms.prodMk ((measurable_pi_apply 0).comp mu)))
  obtain ⟨nz,it,rates⟩ := scalar_address_information_rate μ κ ms my joint R0 supp t1 rate
  let J k := ∫ x, scalarCellInfo (κ (s x)) k (Y x) ∂μ
  let D := ((S × (Fin 2 → ℝ)) × (Fin 2 → ℤ)) × W
  let predict (k : ℕ) (z : D) := externalCornerAddress (fun h => F (z.1.1.1,h)) z.1.1.2 k z.1.2
  have mp (k : ℕ) : Measurable (predict k) := by
    let corner (n : Fin 2) (z : D) := z.1.1.2 n+(z.1.2 n:ℝ)/(2:ℝ)^k
    have mc n : Measurable (corner n) := ((measurable_pi_apply n).comp measurable_fst.fst.snd).add
      (((measurable_of_countable (f := (Int.cast : ℤ → ℝ))).comp
        ((measurable_pi_apply n).comp measurable_fst.snd)).div_const _)
    exact Int.measurable_floor.comp (measurable_const.mul
      ((mc 1).add (mF.comp (measurable_fst.fst.fst.prodMk (mc 0)))))
  have md n k : Measurable (data n k) :=
    (((ms.prodMk mo).prodMk (translated_cell_measurable mo mu k).1).prodMk (mw n))
  let M := m+2
  let C k := {x | ∃ i : Fin (2*M+1), predict k (data 0 k x)+(i:ℕ)-(M:ℤ)=scalarAddress k (Y x)}
  have mc k : MeasurableSet (C k) := by
    dsimp only [C]; rw [Set.setOf_exists]
    exact MeasurableSet.iUnion (fun i => measurableSet_eq_fun
      ((((mp k).comp (md 0 k)).add_const _).sub_const _) ((measurable_scalarAddress k).comp my))
  have almost : ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, x ∈ C k := by
    filter_upwards [der] with x hx
    obtain ⟨a,ha,df⟩ := hx
    filter_upwards [differentiable_external_output_candidates (u x) df ha] with k hk
    exact hk (o x)
  have miss : Tendsto (fun k => μ.real (C k)ᶜ) atTop (𝓝 0) := by
    have H := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      (μ := μ) (As := fun k => (C k)ᶜ) atTop MeasurableSet.empty (fun k => (mc k).compl)
      (by simpa only [mem_compl_iff,not_mem_empty,iff_false,not_not] using almost)
    simpa [Measure.real] using (ENNReal.continuousAt_toReal (by simp : μ (∅ : Set Ω) ≠ ⊤)).tendsto.comp H
  have step n k : (∫ x, score n k l L x ∂μ) ≤
      J (k+l)-J k+(2*M+1:ℕ)+L*μ.real (C k)ᶜ := by
    let π (z : D) := z.1.1.1
    have mπ : Measurable π := measurable_fst.fst.fst
    let prior := κ.comap π mπ
    have eq (x : Ω) : prior (data n k x)=κ (s x) := rfl
    have pos : ∀ᵐ x ∂μ, prior (data n k x) (scalarAddress (k+l) ⁻¹' {scalarAddress (k+l) (Y x)}) ≠ 0 := by
      simpa only [eq] using nz (k+l)
    have integ (z : ℕ) : Integrable (fun x => scalarCellInfo (prior (data n k x)) z (Y x)) μ := by
      simpa only [eq] using it z
    have B := conditional_fine_information_with_misses (Ω := Ω) (S := D) (s := data n k) (Y := Y)
      μ (md n k) my prior k l M (L := L) hL (predict := predict k) (mp k) pos integ
    have pred (x : Ω) : predict k (data n k x)=predict k (data 0 k x) := rfl
    dsimp only at B
    simp only [eq,pred] at B
    exact B
  have small := ((tendsto_const_nhds (x := L)).mul miss)
  rw [mul_zero] at small
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small.eventually_lt_const (half_pos ep))
  have edge := quadratic_endpoints J rates l
  have endBound := edge.eventually_lt_const (show (l:ℝ)*(t*Real.log 2)<l*(t*Real.log 2)+ε/2 by linarith)
  filter_upwards [eventually_ge_atTop N,endBound,eventually_gt_atTop (0:ℕ)] with n hn edge' pos
  have np : 0<(n:ℝ)^2 := by positivity
  let cost : ℝ := (2*M+1:ℕ)
  have each i : (∫ x, score n (n+i) l L x ∂μ) ≤ J (n+i+l)-J (n+i)+(cost+ε/2) := by
    have b := hN (n+i) (by omega)
    linarith only [step n (n+i),b]
  have sum := Finset.sum_le_sum (s := Finset.range (n*n)) (fun i _ => each i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul] at sum
  apply (div_le_iff₀ np).2
  have lim := (div_lt_iff₀ np).1 edge'
  change _ ≤ ((l:ℝ)*(t*Real.log 2)+cost+ε)*(n:ℝ)^2
  nlinarith only [sum,lim]

end Takagi
