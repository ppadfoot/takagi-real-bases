import Takagi.ConjugateTangent
import Takagi.AffinePieces

/-! A common measurable choice of physical slope for the two quantifier
orders: sample a perturbation at the source, or fix a center and change
the direction law there. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

theorem crossing_cutoff (b c : ℝ) :
    ∃ cut : PhaseSpace → ℕ, Measurable cut ∧ ∀ V : PhaseSpace,
    let U (n : ℕ) := phaseLift (V n)
    (∀ᶠ n : ℕ in atTop, ∀ w : ℝ, |w|≤1 →
      ⌊2*(U n+c^n*w)⌋=⌊2*U n⌋) →
    ∀ j ≥ cut V, ∀ w : ℝ, |w|≤1 → conjugateCrossingCode b c w U 0 j=Sum.inl () := by
  let B (N : ℕ) := {V : PhaseSpace | ∀ j ≥ N,
    ⌊2*(phaseLift (V (j:ℤ))-|c^j|)⌋=⌊2*phaseLift (V (j:ℤ))⌋ ∧
    ⌊2*(phaseLift (V (j:ℤ))+|c^j|)⌋=⌊2*phaseLift (V (j:ℤ))⌋}
  have mB (N : ℕ) : MeasurableSet (B N) := by
    simp only [B,Set.setOf_forall]
    apply MeasurableSet.iInter; intro j
    apply MeasurableSet.iInter; intro _
    have m : Measurable (fun V : PhaseSpace => phaseLift (V (j:ℤ))) := measurePreserving_phaseLift.measurable.comp (measurable_pi_apply (j:ℤ))
    have me : Measurable (fun V : PhaseSpace => ⌊2*phaseLift (V (j:ℤ))⌋) := Int.measurable_floor.comp (measurable_const.mul m)
    exact (measurableSet_eq_fun (Int.measurable_floor.comp (measurable_const.mul (m.sub_const _))) me).inter
      (measurableSet_eq_fun (Int.measurable_floor.comp (measurable_const.mul (m.add_const _))) me)
  obtain ⟨cut,mc,ok⟩ := first_measurable_witness B mB
  refine ⟨cut,mc,?_⟩
  intro V U finite
  obtain ⟨N,H⟩ := eventually_atTop.1 finite
  have good : V ∈ B (cut V) := by
    apply ok; refine ⟨N,?_⟩
    intro j hj
    have pos := H j hj 1 (by norm_num)
    have neg := H j hj (-1) (by norm_num)
    rcases le_total 0 (c^j) with hp | hn
    · simpa [U,abs_of_nonneg hp,sub_eq_add_neg] using And.intro neg pos
    · simpa [U,abs_of_nonpos hn,sub_eq_add_neg] using And.intro pos neg
  intro j hj w hw
  obtain ⟨low,high⟩ := good j hj
  have width : |c^j*w|≤|c^j| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hw
  have lb : 2*(U j-|c^j|) ≤ 2*(U j+c^j*w) := by linarith [(abs_le.1 width).1]
  have ub : 2*(U j+c^j*w) ≤ 2*(U j+|c^j|) := by linarith [(abs_le.1 width).2]
  have eq : ⌊2*(U j+c^j*w)⌋=⌊2*U j⌋ := le_antisymm ((Int.floor_le_floor ub).trans_eq high)
    (low.symm.trans_le (Int.floor_le_floor lb))
  simp [conjugateCrossingCode,eq]

private theorem same_slope_at_cutoffs (b lam c : ℝ) (V : PhaseSpace) (w : ℝ)
    {N M : ℕ} (a : ∀ j ≥ N, conjugateCrossingCode b c w (fun n => phaseLift (V n)) 0 j=Sum.inl ())
    (d : ∀ j ≥ M, conjugateCrossingCode b c w (fun n => phaseLift (V n)) 0 j=Sum.inl ()) :
    realConjugateSlope b lam c V N w=realConjugateSlope b lam c V M w := by
  let f (j : ℕ) := (b*lam)^j*(tentSlope (phaseLift (V j)+c^j*w)-tentSlope (phaseLift (V j)))
  have eq (K : ℕ) (H : ∀ j ≥ K, conjugateCrossingCode b c w (fun n => phaseLift (V n)) 0 j=Sum.inl ()) :
      (∑ j ∈ Finset.range K, f j)=∑' j, f j := by
    apply (tsum_eq_sum _).symm
    intro j hj
    have id := H j (by simpa using hj)
    simp only [conjugateCrossingCode,mul_zero,add_zero] at id
    split_ifs at id with same
    simp [f,tentSlope,same]
  unfold realConjugateSlope
  exact congrArg (_+·) ((eq N a).trans (eq M d).symm)

private theorem measurable_tent_slope : Measurable tentSlope :=
  (measurable_of_countable (f := fun k : ℤ => (-1:ℝ)^k)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))

private theorem measurable_past_slope_param (c : ℝ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    Measurable (fun p : (ℕ → ℝ) × ℝ => realPastSlope c q p.1 p.2) := by
  let g (i : ℕ) (p : (ℕ → ℝ) × ℝ) := q^(i+1)*tentSlope (p.1 (i+1)+p.2/c^(i+1))
  have mg (i : ℕ) : Measurable (g i) := measurable_const.mul
    (measurable_tent_slope.comp (((measurable_pi_apply (i+1)).comp measurable_fst).add (measurable_snd.div_const _)))
  apply measurable_of_tendsto_metrizable (f := fun n p => ∑ i ∈ Finset.range n, g i p)
    (fun n => Finset.measurable_sum _ fun i _ => mg i)
  apply tendsto_pi_nhds.2; intro p
  have sm : Summable (fun i => g i p) := ((summable_geometric_of_lt_one q0 q1).mul_right q).of_norm_bounded _
    (fun i => by simp [g,tentSlope,norm_mul,norm_zpow,pow_succ,Real.norm_eq_abs,abs_of_nonneg q0])
  exact sm.hasSum.tendsto_sum_nat

private theorem measurable_indexed_sum {X : Type*} [MeasurableSpace X] (f : ℕ → X → ℝ)
    (mf : ∀ n, Measurable (f n)) (k : X → ℕ) (mk : Measurable k) :
    Measurable (fun x => f (k x) x) := by
  let g (p : X × ℕ) := f p.2 p.1
  have mg : Measurable g := measurable_from_prod_countable mf
  have mx : Measurable (fun x : X => (x,k x)) := measurable_id.prodMk mk
  exact mg.comp mx

set_option maxHeartbeats 1300000 in
theorem measurable_realConjugateSlope {b lam c : ℝ} (q0 : 0 ≤ (b*lam)⁻¹) (q1 : (b*lam)⁻¹<1)
    {cut : PhaseSpace → ℕ} (mcut : Measurable cut) :
    Measurable (fun p : PhaseSpace × ℝ => realConjugateSlope b lam c p.1 (cut p.1) p.2) := by
  let U (p : PhaseSpace × ℝ) (k : ℕ) := phaseLift (p.1 (-(k:ℤ)))
  have lift (j : ℤ) : Measurable (fun p : PhaseSpace × ℝ => phaseLift (p.1 j)) :=
    measurePreserving_phaseLift.measurable.comp ((measurable_pi_apply j).comp measurable_fst)
  have mU : Measurable U := measurable_pi_lambda _ fun k => lift _
  let f (N : ℕ) (p : PhaseSpace × ℝ) := ∑ j ∈ Finset.range N, (b*lam)^j*
    (tentSlope (phaseLift (p.1 j)+c^j*p.2)-tentSlope (phaseLift (p.1 j)))
  have ms (N : ℕ) : Measurable (f N) := Finset.measurable_sum _ fun j _ => measurable_const.mul
    ((measurable_tent_slope.comp ((lift _).add (measurable_const.mul measurable_snd))).sub
      (measurable_tent_slope.comp (lift _)))
  have act := measurable_indexed_sum f ms (fun p : PhaseSpace × ℝ => cut p.1) (mcut.comp measurable_fst)
  let q := (b*lam)⁻¹
  have mp : Measurable (fun p : (ℕ → ℝ) × ℝ => realPastSlope c q p.1 p.2) :=
    measurable_past_slope_param c q0 q1
  have m1 : Measurable (fun p : PhaseSpace × ℝ => realPastSlope c q (U p) p.2) :=
    mp.comp (mU.prodMk measurable_snd)
  have m0 : Measurable (fun p : PhaseSpace × ℝ => realPastSlope c q (U p) 0) :=
    mp.comp (mU.prodMk measurable_const)
  change Measurable (fun p : PhaseSpace × ℝ => (realPastSlope c q (U p) p.2 -
    realPastSlope c q (U p) 0) + f (cut p.1) p)
  exact (m1.sub m0).add act

/-- The same measurable slope is realized by the physical conjugate
perturbation and admits a nonatomic supported direction law at typical
centers. This includes every golden supercritical amplitude. -/
theorem golden_marked_conjugate_directions {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let c := goldenConj
    let μ := (physicalHaar b : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ᵐ V ∂μ,
        let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
        let code := conjugateCrossingCode b c w (fun n => phaseLift (V n))
        (∀ᶠ j : ℕ in atTop, code 0 j = Sum.inl ()) ∧
        ∀ ε : ℝ, 0<ε → ∃ d : ℝ, 0<d ∧ ∀ r : ℝ, 0<r → r<d → ∀ ξ : Measure ℝ,
          ξ {h | code h=code 0 ∧ |h|≤r ∧ |torusHeight b lam (V+T) h|≤ε*r} ≤
          ξ {h | code h=code 0 ∧ |h|≤r ∧ |torusHeight b lam V h+A (V,w)*h|≤2*(ε*r)}) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) := by
  intro b c μ
  have hc : |c| < 1 := abs_lt.2 ⟨neg_one_lt_goldConj,goldConj_neg.trans zero_lt_one⟩
  have lp := (inv_pos.mpr gold_pos).trans hs
  have bp := mul_pos gold_pos lp
  obtain ⟨cut,mc,good⟩ := crossing_cutoff b c
  let A (p : PhaseSpace × ℝ) := realConjugateSlope b lam c p.1 (cut p.1) p.2
  refine ⟨A,measurable_realConjugateSlope (inv_pos.mpr bp).le
    ((inv_lt_one₀ bp).2 ((inv_lt_iff_one_lt_mul₀' gold_pos).1 hs)) mc,?_,?_⟩
  · intro w hw
    filter_upwards [golden_piece_projection_mass hs h1 w hw,
      conjugate_future_crossings_finite gold_pos.ne' hc _ (physicalHaar_stationary one_lt_gold).2] with V piece clear
    obtain ⟨N,tail,est⟩ := piece
    have eq := same_slope_at_cutoffs b lam c V w tail (fun j hj => good V clear j hj w hw)
    exact ⟨eventually_atTop.2 ⟨N,tail⟩,by simpa only [A,←eq] using est⟩
  · filter_upwards [conjugate_slope_support one_lt_gold hs hc goldenConj_powers_irrational
      (physicalHaar b) (physicalHaar_stationary one_lt_gold).2] with V supports
    exact supports (cut V)

end Takagi
