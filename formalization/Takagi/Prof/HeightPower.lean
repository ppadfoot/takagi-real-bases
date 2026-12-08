import Takagi.HeightPower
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
import Takagi.Prof.TransferDensity
import Takagi.Prof.SharpTransfer

/-! A positive unconditional stationary height exponent for the tent.
Every center and every phase satisfy the same power estimate, even when
the physical phase law is singular. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Uniform power decay of two-sided height strips on the full observation
window. The exponent and radius threshold depend only on b and λ. -/
theorem torusHeight_strip_power {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam] :
    ∃ t : ℝ, 0<t ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (V : PhaseSpace) (v : ℝ),
      volume {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam V y-v|≤r} ≤ ENNReal.ofReal (r^t) := by
  let a := -Real.log lam/Real.log b
  have hl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  have ha : 0<a := div_pos (neg_pos.mpr (Real.log_neg hl h1)) (Real.log_pos hb)
  obtain ⟨c,C,hc,_,osc⟩ := torusHeight_oscillation hb hs h1
  obtain ⟨A,κ,hA,hk,hole⟩ := oscillation_strip_hole (a := a) ha hc osc
  have A1 : 1<(A:ℝ) := by exact_mod_cast (show 1<A by omega)
  have A0 := zero_lt_one.trans A1
  let q := ((A:ℝ)-1)/A
  have hq : 0<q := div_pos (sub_pos.mpr A1) A0
  have hq1 : q<1 := (div_lt_one A0).2 (by linarith)
  let p := ((A:ℝ)⁻¹)^a
  have hp : 0<p := Real.rpow_pos_of_pos (inv_pos.mpr A0) _
  have hp1 : p<1 := Real.rpow_lt_one (inv_nonneg.mpr A0.le) ((inv_lt_one₀ A0).2 A1) ha
  have small : Tendsto (fun t : ℝ => p^t) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((Real.continuous_const_rpow hp.ne').tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,good⟩ := (positive.and
    (small.eventually (lt_mem_nhds hq1))).exists
  have hpt := Real.rpow_pos_of_pos hp t
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq.le hpt.le)
    ((div_lt_one hpt).2 good)).const_mul 4
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds
    (by simpa only [mul_zero] using Real.rpow_pos_of_pos (mul_pos hk hp) t : 4*0<(κ*p)^t)))
  refine ⟨t,ht,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hk (pow_pos hp N))] with r hr
  have hrκ : r/κ≤1 := (div_le_one hk).2 (hr.2.le.trans (mul_le_of_le_one_right hk.le (pow_le_one₀ hp.le hp1.le)))
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near_of_lt_one (div_pos hr.1 hk) hrκ hp hp1
  have hn : N≤n := by
    by_contra! h
    have H := pow_le_pow_of_le_one hp.le hp1.le (show n+1≤N by omega)
    linarith [hr.2,(lt_div_iff₀ hk).1 (H.trans_lt lo)]
  have scale : r≤κ*p^n := by linarith [(div_le_iff₀ hk).1 hi]
  have lower : κ*p^(n+1)<r := by linarith [(lt_div_iff₀ hk).1 lo]
  have cost : 4*q^n≤r^t := by
    have H := hN n hn
    rw [div_pow] at H
    have H' : 4*q^n / (p^t)^n < (κ*p)^t := by simpa only [mul_div_assoc] using H
    have H'' := (div_lt_iff₀ (pow_pos hpt n)).1 H'
    have eq : (κ*p)^t * (p^t)^n = (κ*p^(n+1))^t := by
      rw [Real.rpow_pow_comm hp.le,←Real.mul_rpow (mul_nonneg hk.le hp.le) (pow_nonneg hp.le n),pow_succ]; ring_nf
    exact (H''.trans_le (eq.le.trans (Real.rpow_le_rpow (mul_nonneg hk.le (pow_nonneg hp.le _)) lower.le ht.le))).le
  intro V v
  let E := {y : ℝ | |torusHeight b lam V y-v|≤r}
  have holes (j : ℕ) (hj : j<n) (l : ℝ) := by
    have powid : p^j = (1/(A:ℝ)^j)^a := by
      dsimp [p]; rw [Real.rpow_pow_comm (inv_nonneg.mpr A0.le),inv_pow,one_div]
    have width := scale.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp1.le hj.le) hk.le)
    rw [powid] at width
    exact hole V v l _ _ (by positivity : 0<1/(A:ℝ)^j)
      ((div_le_one (pow_pos A0 j)).2 (one_le_pow₀ A1.le)) width
  have rec (l : ℝ) : volume (E ∩ Ico l (l+1)) ≤ ENNReal.ofReal (q^n) := by
    have bound := recursive_strip_bound hA E n (zero_lt_one : (0:ℝ)<1) (by
      intro j hj l
      simpa only [pow_succ,←div_div,E] using holes j hj l) l
    simpa only [q,one_mul] using bound
  let Z (i : Fin 4) := E ∩ Ico ((i.val:ℝ)-1) (((i.val:ℝ)-1)+1)
  have cover : {y : ℝ | y ∈ Icc (-1) 2 ∧ |torusHeight b lam V y-v|≤r} ⊆ ⋃ i, Z i := by
    rintro y ⟨⟨yl,yu⟩,hy⟩
    apply mem_iUnion.2
    by_cases h : y<0
    · exact ⟨0,hy,by norm_num; linarith,by norm_num; linarith⟩
    by_cases h' : y<1
    · exact ⟨1,hy,by norm_num; linarith,by norm_num; linarith⟩
    by_cases h'' : y<2
    · exact ⟨2,hy,by norm_num; linarith,by norm_num; linarith⟩
    · exact ⟨(⟨3,by decide⟩ : Fin 4),hy,by norm_num; linarith,by norm_num; linarith⟩
  calc
    _ ≤ ∑ i : Fin 4, volume (Z i) := (measure_mono cover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin 4, ENNReal.ofReal (q^n) := Finset.sum_le_sum (fun i _ => rec _)
    _ = ENNReal.ofReal (4*q^n) := by simp [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal cost

end Takagi.Prof