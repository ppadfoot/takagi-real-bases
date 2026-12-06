import Takagi.UniformSimplex
import Takagi.ZeroPhaseLaw
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.PiNat

/-! On the full phase torus one can flip the tent slope by half a period
at selected negative coordinates while fixing the entire future. A
sparse sequence of independent flips gives an atomless direction law
at every fixed centre, with the same perturbation law for all centres. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

abbrev FlipAddress := ℕ → Fin 2

def flipLaw : Measure FlipAddress := Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Fin 2)).toMeasure)

instance : IsProbabilityMeasure flipLaw := by unfold flipLaw; infer_instance

instance : NoAtoms flipLaw := by
  constructor
  intro v
  have H (k : ℕ) : flipLaw {v} ≤ ENNReal.ofReal ((1/2:ℝ)^k) := by
    apply (measure_mono (singleton_subset_iff.2 (PiNat.self_mem_cylinder v k))).trans
    rw [PiNat.cylinder_eq_pi,flipLaw,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    have one (j : Fin 2) : (PMF.uniformOfFintype (Fin 2)).toMeasure {j}=ENNReal.ofReal (1/2:ℝ) := by
      rw [PMF.toMeasure_apply_singleton _ j (measurableSet_singleton _),PMF.uniformOfFintype_apply]
      norm_num [ENNReal.ofReal_div_of_pos]
    simp only [one,Finset.prod_const,Finset.card_range,ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2),le_refl]
  have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))
  exact le_bot_iff.1 (by simpa only [ENNReal.ofReal_zero] using ge_of_tendsto lim (Eventually.of_forall H))

private def flipSign (i : Fin 2) : ℝ := if i=0 then 1 else -1

private theorem abs_flipSign (i : Fin 2) : |flipSign i|=1 := by fin_cases i <;> norm_num [flipSign]

private def signedCode (p : ℝ) (s : ℕ → ℝ) (v : FlipAddress) :=
  ∑' n, p^n*s n*flipSign (v n)

private theorem signedCode_continuous {p : ℝ} (hp : 0≤p) (h1 : p<1)
    (s : ℕ → ℝ) (norm : ∀ n, |s n|=1) : Continuous (signedCode p s) := by
  apply continuous_tsum (u := fun n : ℕ => p^n)
  · intro n
    exact continuous_const.mul ((continuous_of_discreteTopology (f := flipSign)).comp (continuous_apply n))
  · exact summable_geometric_of_lt_one hp h1
  · intro n v
    simp [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hp,norm,abs_flipSign]

private theorem signedCode_injective {p : ℝ} (hp : 0<p) (hsmall : p<1/2)
    (s : ℕ → ℝ) (unit : ∀ n, |s n|=1) : Function.Injective (signedCode p s) := by
  have h1 : p<1 := by linarith
  let f (v : FlipAddress) (i : ℕ) := p^i*s i*flipSign (v i)
  have size (v : FlipAddress) (i : ℕ) : |f v i|=p^i := by
    simp [f,abs_mul,abs_pow,abs_of_pos hp,unit,abs_flipSign]
  have sum (v : FlipAddress) : Summable (f v) := (summable_geometric_of_lt_one hp.le h1).of_norm_bounded _
    (fun i => (size v i).le)
  intro w v eq
  by_contra ne
  let k := PiNat.firstDiff w v
  have agree : ∑ i ∈ Finset.range k, f w i = ∑ i ∈ Finset.range k, f v i :=
    Finset.sum_congr rfl fun i hi => by simp [f,PiNat.apply_eq_of_lt_firstDiff (x := w) (y := v) (Finset.mem_range.1 hi)]
  have digit : |f w k-f v k|=2*p^k := by
    have diff : w k≠v k := PiNat.apply_firstDiff_ne ne
    have D : |flipSign (w k)-flipSign (v k)|=2 := by
      generalize w k = a at *
      generalize v k = b at *
      fin_cases a <;> fin_cases b <;> norm_num [flipSign] at *
    rw [show f w k-f v k=p^k*s k*(flipSign (w k)-flipSign (v k)) by ring,abs_mul,D,abs_mul,
      abs_pow,abs_of_pos hp,unit]; ring
  let tail (u : FlipAddress) := ∑' j, f u (j+(k+1))
  have cap (u : FlipAddress) : |tail u|≤p^(k+1)*(1-p)⁻¹ := by
    have B : Summable (fun j : ℕ => p^(j+(k+1))) := (summable_nat_add_iff (k+1)).2 (summable_geometric_of_lt_one hp.le h1)
    calc
      _ ≤ ∑' j : ℕ, ‖f u (j+(k+1))‖ := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs,size] using B)
      _ = ∑' j : ℕ, p^(j+(k+1)) := by simp only [Real.norm_eq_abs,size]
      _ = _ := by simp_rw [pow_add]; rw [tsum_mul_right,tsum_geometric_of_lt_one hp.le h1,mul_comm]
  change (∑' i, f w i) = (∑' i, f v i) at eq
  rw [←(sum w).sum_add_tsum_nat_add (k+1),←(sum v).sum_add_tsum_nat_add (k+1),
    Finset.sum_range_succ,Finset.sum_range_succ,agree] at eq
  have bal : f w k-f v k=tail v-tail w := by dsimp [tail]; linarith
  rw [bal] at digit
  have bound := (abs_sub (tail v) (tail w)).trans (add_le_add (cap v) (cap w))
  rw [digit] at bound
  have small : p*(1-p)⁻¹<1 := by rw [←div_eq_mul_inv,div_lt_one (by linarith)]; linarith
  have contra := mul_lt_mul_of_pos_left small (pow_pos hp k)
  rw [pow_succ] at bound; linarith only [bound,contra,show p^k*(p*(1-p)⁻¹)=p^k*p*(1-p)⁻¹ by ring]

private theorem tentSlope_half (x : ℝ) : tentSlope (x+1/2) = -tentSlope x := by
  simp only [tentSlope,show 2*(x+1/2)=2*x+(1:ℤ) by push_cast; ring,Int.floor_add_intCast,
    zpow_add₀ (by norm_num : (-1:ℝ)≠0),zpow_one,mul_neg_one]

/-- At past index -(k+1), flip the phase by half a period if k is a
multiple of the spacing and the corresponding address digit equals one. -/
def pastFlip (L : ℕ) (v : FlipAddress) : ℤ → ℝ
  | .ofNat _ => 0
  | .negSucc k => if L ∣ k ∧ v (k/L)≠0 then 1/2 else 0

theorem pastFlip_future (L : ℕ) (v : FlipAddress) (n : ℕ) : pastFlip L v (n:ℤ)=0 := rfl

theorem pastFlip_zero_or_half (L : ℕ) (v : FlipAddress) (j : ℤ) :
    pastFlip L v j=0 ∨ pastFlip L v j=1/2 := by
  cases j with
  | ofNat n => exact Or.inl rfl
  | negSucc n => dsimp [pastFlip]; split <;> simp

def pastSlopeValue (q : ℝ) (V : ℤ → ℝ) :=
  ∑' k : ℕ, q^(k+1)*tentSlope (V (Int.negSucc k))

private theorem pastFlip_slope {q : ℝ} (hq : 0<q) (h1 : q<1) {L : ℕ} (hL : 0<L)
    (V : ℤ → ℝ) (v : FlipAddress) :
    let s (n : ℕ) := tentSlope (V (Int.negSucc (n*L)))
    pastSlopeValue q (fun j => V j+pastFlip L v j)-pastSlopeValue q V =
      q*(signedCode (q^L) s v-signedCode (q^L) s (fun _ => 0)) := by
  intro s
  let f (W : ℤ → ℝ) (i : ℕ) := q^(i+1)*tentSlope (W (Int.negSucc i))
  have sum (W : ℤ → ℝ) : Summable (f W) := ((summable_geometric_of_lt_one hq.le h1).mul_right q).of_norm_bounded _
    (fun n => by simp [f,tentSlope,norm_mul,norm_zpow,pow_succ,Real.norm_of_nonneg (pow_nonneg hq.le _),Real.norm_of_nonneg hq.le])
  let D (i : ℕ) := f (fun j => V j+pastFlip L v j) i-f V i
  have subset : Function.support D ⊆ range (fun n : ℕ => n*L) := by
    intro k hk
    by_contra miss
    have no : ¬L∣k := fun ⟨j,h⟩ => miss ⟨j,by simpa only [Nat.mul_comm] using h.symm⟩
    exact hk (by simp [D,f,pastFlip,no])
  have inj : Function.Injective (fun n : ℕ => n*L) := fun _ _ h => Nat.eq_of_mul_eq_mul_right hL h
  have id (n : ℕ) : D (n*L)=q*((q^L)^n*s n*flipSign (v n)-(q^L)^n*s n*flipSign 0) := by
    have div : n*L/L=n := Nat.mul_div_cancel _ hL
    have mul : q^(n*L+1)=q*(q^L)^n := by rw [pow_succ,←pow_mul,Nat.mul_comm]; ring
    simp only [D,f,pastFlip,Nat.dvd_mul_left,div,true_and,mul]
    by_cases zero : v n=0
    · simp [zero,flipSign,s]
    · simp only [if_pos zero,flipSign,if_neg zero,if_pos rfl,if_true,tentSlope_half,s]
      ring
  have sp := pow_lt_one₀ hq.le h1 hL.ne'
  have ss (w : FlipAddress) : Summable (fun n : ℕ => (q^L)^n*s n*flipSign (w n)) :=
    (summable_geometric_of_lt_one (pow_nonneg hq.le _) sp).of_norm_bounded _
      (fun n => by simp [s,tentSlope,norm_mul,norm_zpow,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq.le _),abs_of_pos hq,abs_flipSign])
  change (∑' n, f (fun j => V j+pastFlip L v j) n)-(∑' n, f V n)=_
  rw [←(sum (fun j => V j+pastFlip L v j)).tsum_sub (sum V)]
  change (∑' n, D n)=_
  rw [←inj.tsum_eq subset]
  change (∑' n, D (n*L))=_
  simp_rw [id]
  rw [tsum_mul_left,(ss v).tsum_sub (ss (fun _ => 0))]; rfl

/-- A single law of perturbations leaves every future coordinate fixed
and gives atomless slope differences at every fixed bilateral phase.
When the physical group is the full torus all of these perturbations
belong to it. -/
theorem atomless_past_resampling_at_spacing {b q : ℝ} (top : orbitGroup b=⊤) (hq : 0<q) (h1 : q<1)
    {L : ℕ} (pos : 0<L) (lt : q^L<1/2) :
    (∀ v : FlipAddress, (fun j => (pastFlip L v j : PhaseCircle)) ∈ orbitGroup b) ∧
      (∀ (v : FlipAddress) (n : ℕ), pastFlip L v (n:ℤ)=0) ∧
      ∀ V : ℤ → ℝ, let f := fun v => pastSlopeValue q (fun j => V j+pastFlip L v j)-pastSlopeValue q V
        Continuous f ∧ Function.Injective f ∧ NoAtoms (flipLaw.map f) := by
  refine ⟨fun v => by rw [top]; trivial,fun _ _ => rfl,?_⟩
  intro V f
  let s (n : ℕ) := tentSlope (V (Int.negSucc (n*L)))
  have unit (n : ℕ) : |s n|=1 := by simp [s,tentSlope,←Real.norm_eq_abs,norm_zpow]
  have eq : f=fun v => q*(signedCode (q^L) s v-signedCode (q^L) s (fun _ => 0)) :=
    funext (pastFlip_slope hq h1 pos V)
  have cont : Continuous f := by rw [eq]; exact continuous_const.mul ((signedCode_continuous (pow_nonneg hq.le _) (by linarith) s unit).sub continuous_const)
  have inj : Function.Injective f := by
    intro u v h; rw [eq] at h
    exact signedCode_injective (pow_pos hq _) lt s unit (sub_left_inj.1 (mul_left_cancel₀ hq.ne' h))
  refine ⟨cont,inj,⟨fun z => ?_⟩⟩
  rw [Measure.map_apply cont.measurable (measurableSet_singleton z)]
  exact (subsingleton_singleton.preimage inj).measure_zero _

/-- The probability of hitting any prescribed countable set of directions
is zero. Spacing can be chosen once for all centres and exceptional sets. -/
theorem atomless_past_resampling {b q : ℝ} (top : orbitGroup b=⊤) (hq : 0<q) (h1 : q<1) :
    ∃ L : ℕ, 0<L ∧ (∀ v : FlipAddress, (fun j => (pastFlip L v j : PhaseCircle)) ∈ orbitGroup b) ∧
      (∀ (v : FlipAddress) (n : ℕ), pastFlip L v (n:ℤ)=0) ∧ ∀ (V : ℤ → ℝ) (A : Set ℝ), A.Countable →
        ∀ᵐ v ∂flipLaw, pastSlopeValue q (fun j => V j+pastFlip L v j)-pastSlopeValue q V ∉ A := by
  have ev := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨L,lt,pos⟩ := (ev.and (eventually_gt_atTop 0)).exists
  obtain ⟨phys,future,law⟩ := atomless_past_resampling_at_spacing top hq h1 pos lt
  refine ⟨L,pos,phys,future,?_⟩
  intro V A hA
  let f := fun v => pastSlopeValue q (fun j => V j+pastFlip L v j)-pastSlopeValue q V
  have inst : NoAtoms (flipLaw.map f) := (law V).2.2
  have H := hA.ae_not_mem (flipLaw.map f)
  rwa [ae_map_iff (law V).1.measurable.aemeasurable hA.measurableSet.compl] at H

/-- The perturbations constitute a continuous family in the physical
phase topology, including at the endpoints under the half-open slope convention. -/
theorem continuous_pastFlip (L : ℕ) :
    Continuous (fun v : FlipAddress => fun j => (pastFlip L v j : PhaseCircle)) := by
  apply continuous_pi
  intro j
  cases j with
  | ofNat n => exact (continuous_const : Continuous (fun _ : FlipAddress => ((0:ℝ):PhaseCircle)))
  | negSucc k =>
    let f (z : Fin 2) : PhaseCircle := ((if L ∣ k ∧ z≠0 then (1/2:ℝ) else 0 : ℝ) : PhaseCircle)
    exact (continuous_of_discreteTopology (f := f)).comp (continuous_apply (k/L))

end Takagi
