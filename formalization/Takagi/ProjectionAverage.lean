import Takagi.ProjectedWindow

/-! Telescoping the upper estimate through the actual quadratic planar window. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem sum_block_endpoints (J : ℕ → ℝ) (K m l : ℕ) :
    (∑ i ∈ Finset.range m, (J (K+i+l)-J (K+i))) =
    ∑ i ∈ Finset.range l, (J (K+m+i)-J (K+i)) := by
  let g (i : ℕ) := J (K+i)
  have a := Finset.sum_range_add g m l
  have b := Finset.sum_range_add g l m
  rw [Nat.add_comm l m] at b
  simp only [Finset.sum_sub_distrib]
  have eq := a.symm.trans b
  dsimp only [g] at eq
  simp only [Nat.add_assoc,Nat.add_comm l] at eq ⊢
  linarith

private theorem quadratic_endpoints (J : ℕ → ℝ) {v : ℝ} (rate : Tendsto (fun n : ℕ => J n/n) atTop (𝓝 v)) (l : ℕ) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n*n), (J (n+i+l)-J (n+i)))/(n:ℝ)^2) atTop (𝓝 (l*v)) := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have den := cast.atTop_mul_atTop₀ cast
  have shift (c : ℕ) : Tendsto (fun n : ℕ => ((n+c:ℕ):ℝ)/(n:ℝ)^2) atTop (𝓝 0) := by
    have H := (cast.const_div_atTop (1:ℝ)).add (den.const_div_atTop (c:ℝ))
    rw [add_zero] at H; apply H.congr'; filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [Nat.cast_add]; field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne'] <;> ring <;> simp
  have last (c : ℕ) : Tendsto (fun n : ℕ => ((n+n*n+c:ℕ):ℝ)/(n:ℝ)^2) atTop (𝓝 1) := by
    have H := (shift c).add_const 1
    rw [zero_add] at H; apply H.congr'; filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [Nat.cast_add,Nat.cast_mul]; field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne'] <;> ring <;> simp
  have rescale (f : ℕ → ℕ) {x : ℝ} (b : Tendsto f atTop atTop) (r : Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^2) atTop (𝓝 x)) :
      Tendsto (fun n : ℕ => J (f n)/(n:ℝ)^2) atTop (𝓝 (v*x)) := by
    apply ((rate.comp b).mul r).congr'; filter_upwards [b.eventually (eventually_gt_atTop (0:ℕ))] with n hn
    change J (f n)/(f n:ℝ)*((f n:ℝ)/(n:ℝ)^2)=_
    field_simp [show (f n:ℝ)≠0 by exact_mod_cast hn.ne']
  have each c : Tendsto (fun n : ℕ => (J (n+n*n+c)-J (n+c))/(n:ℝ)^2) atTop (𝓝 v) := by
    have H := (rescale (fun n => n+n*n+c) (tendsto_atTop_mono (fun n : ℕ => show n≤n+n*n+c by omega) tendsto_id) (last c)).sub
      (rescale (fun n => n+c) (tendsto_add_atTop_nat c) (shift c))
    simpa only [sub_div,mul_one,mul_zero,sub_zero] using H
  simp_rw [sum_block_endpoints,Finset.sum_div]
  simpa using tendsto_finset_sum (Finset.range l) (fun i _ => each i)

theorem projected_window_of_increments (J : ℕ → ℝ) (score : ℕ → ℕ → ℕ → ℝ) {v : ℝ}
    (rate : Tendsto (fun n : ℕ => J n/n) atTop (𝓝 v))
    (step : ∀ n i l, score n i l*(-Real.log (((2:ℝ)⁻¹)^(l+1)))≤J (n+i+(l+1))-J (n+i)+5) :
    ∀ l : ℕ, ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range (n*n), score n i l)/(n:ℝ)^2≤v/Real.log 2+5/(((l+1:ℕ):ℝ)*Real.log 2)+ε := by
  intro l ε hp
  let L := ((l+1:ℕ):ℝ)*Real.log 2
  have Lp : 0<L := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have Lval : -Real.log (((2:ℝ)⁻¹)^(l+1))=L := by simp [L,Real.log_pow,Real.log_inv]
  let T (n i : ℕ) := score n i l
  have each n i : T n i*L≤J (n+i+(l+1))-J (n+i)+5 := by simpa only [Lval] using step n i l
  have lim := quadratic_endpoints J rate (l+1)
  have cut := lim.eventually_lt_const (show ((l+1:ℕ):ℝ)*v<((l+1:ℕ):ℝ)*v+ε*L by linarith [mul_pos hp Lp])
  filter_upwards [cut,eventually_gt_atTop (0:ℕ)] with n H hn
  have npos : 0<(n:ℝ)^2 := by positivity
  have sum := Finset.sum_le_sum (s := Finset.range (n*n)) (fun i _ => each n i)
  rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul] at sum
  have H' := (div_lt_iff₀ npos).mp H
  change (∑ i ∈ Finset.range (n*n), T n i)/(n:ℝ)^2 ≤ v/Real.log 2+5/L+ε
  apply (div_le_iff₀ npos).2; apply (mul_le_mul_right Lp).1
  have E : ((v/Real.log 2+5/L+ε)*(n:ℝ)^2)*L = (((l+1:ℕ):ℝ)*v+ε*L)*(n:ℝ)^2+(n:ℝ)^2*5 := by
    have nz := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    dsimp [L]; field_simp [nz]; ring
  rw [E]; simpa only [pow_two] using sum.trans (add_le_add_right H'.le ((n:ℝ)*(n:ℝ)*5))

/-- For a fixed projection of the original source with scalar entropy
rate v nats per depth, the same actual magnifications have projected
information at most v / log 2 in the iterated limit. The prefix record
can vary with K. -/
theorem shifted_projected_window_upper {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : ℕ → Ω → S} {u : Ω → Fin 2 → ℝ}
    (ms : ∀ n, Measurable (s n)) (mu : Measurable u) (o : ℕ → S → Fin 2 → ℝ) (mo : ∀ n, Measurable (o n)) (a : ℝ)
    (it : ∀ i, Integrable (fun x => -Real.log (μ.real ((outputIndex a i ∘ u) ⁻¹' {outputIndex a i (u x)}))) μ)
    {v : ℝ} (rate : Tendsto (fun n : ℕ => observationEntropy μ (outputIndex a n ∘ u)/n) atTop (𝓝 v)) :
    let Y n k := cellWindowPair μ (s n) (o n ∘ s n) u k
    ∀ l : ℕ, ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range (n*n), ∫ x, projectedInformation l a ((Y n (n+i)) x).1 ∂μ)/(n:ℝ)^2
      ≤ v/Real.log 2+5/(((l+1:ℕ):ℝ)*Real.log 2)+ε := by
  intro Y
  apply projected_window_of_increments _ _ rate
  intro n i l
  simpa only [integral_mul_const] using shifted_projected_cell_entropy_increment μ (ms n) mu (o n) (mo n) a (n+i) l it

theorem projected_window_upper {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : ℕ → Ω → S} {u : Ω → Fin 2 → ℝ}
    (ms : ∀ n, Measurable (s n)) (mu : Measurable u) (a : ℝ)
    (it : ∀ i, Integrable (fun x => -Real.log (μ.real ((outputIndex a i ∘ u) ⁻¹' {outputIndex a i (u x)}))) μ)
    {v : ℝ} (rate : Tendsto (fun n : ℕ => observationEntropy μ (outputIndex a n ∘ u)/n) atTop (𝓝 v)) :
    let Y n k := cellWindowPair μ (s n) (fun _ => 0) u k
    ∀ l : ℕ, ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range (n*n), ∫ x, projectedInformation l a ((Y n (n+i)) x).1 ∂μ)/(n:ℝ)^2
      ≤ v/Real.log 2+5/(((l+1:ℕ):ℝ)*Real.log 2)+ε := by
  exact shifted_projected_window_upper μ ms mu (fun _ _ => 0) (fun _ => measurable_const) a it rate

end Takagi
