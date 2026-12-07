import Takagi.ConjugateDirectionLaw

/-! Local comparison of actual height masses on the crossing pieces.
The horizontal and external-height tests below use the same source measure. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- At every relative output resolution, the perturbed height can be
replaced by its tangent projection on a sufficiently small crossing piece.
The estimate is uniform over the source measures on the horizontal line,
so it can also be used for restricted conditional measures. -/
theorem conjugate_piece_projection_mass {b lam c : ℝ} (hb : 1<b) (hs : b⁻¹<lam)
    (h1 : lam<1) (hc : |c|<1) (fast : b*|lam*c| < 1) (w : ℝ) (hw : |w|≤1)
    (physical : (fun j : ℤ => ((c^j*w:ℝ):PhaseCircle)) ∈ orbitGroup b)
    (μ : ProbabilityMeasure PhaseSpace)
    (inv : ∀ g : orbitGroup b, MeasurePreserving (fun z : PhaseSpace => z+g.val) (μ : Measure PhaseSpace) μ) :
    let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
    ∀ᵐ V ∂(μ : Measure PhaseSpace),
      let code := conjugateCrossingCode b c w (fun n => phaseLift (V n))
      ∃ N : ℕ, (∀ j ≥ N, code 0 j = Sum.inl ()) ∧
        ∀ ε : ℝ, 0<ε → ∃ d : ℝ, 0<d ∧ ∀ r : ℝ, 0<r → r<d → ∀ ξ : Measure ℝ,
          ξ {h | code h=code 0 ∧ |h|≤r ∧ |torusHeight b lam (V+T) h|≤ε*r} ≤
          ξ {h | code h=code 0 ∧ |h|≤r ∧ |torusHeight b lam V h+realConjugateSlope b lam c V N w*h|≤2*(ε*r)} := by
  intro T
  filter_upwards [conjugate_height_on_center_piece hb hs h1 hc w hw physical μ inv,
    conjugateCoordinate_deriv_zero hb fast μ inv] with V piece flat
  obtain ⟨N,d,hd,H⟩ := piece
  dsimp only at H
  obtain ⟨tail,id⟩ := H
  let U (n : ℕ) := phaseLift (V n)
  let D := conjugateCoordinate (lam*c) b U
  let A := pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift ((V+T) j)) -
    pastSlopeValue (b*lam)⁻¹ (fun j => phaseLift (V j)) +
    ∑ j ∈ Finset.range N, (b*lam)^j*(tentSlope (U j+c^j*w)-tentSlope (U j))
  have slope : realConjugateSlope b lam c V N w=A := realConjugateSlope_eq_height_coefficient b lam c V N w
  refine ⟨N,tail,?_⟩
  intro ε hp
  have limit : Tendsto (fun h => h⁻¹*(D h-D 0)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [smul_eq_mul,zero_add] using flat.tendsto_slope_zero
  have close := Metric.tendsto_nhdsWithin_nhds.1 limit ε hp
  obtain ⟨u,hu,near⟩ := close
  refine ⟨min d u,lt_min hd hu,?_⟩
  intro r hr hr' ξ
  apply measure_mono; intro h hh
  obtain ⟨same,small,vert⟩ := hh
  refine ⟨same,small,?_⟩
  have ih := (id h (small.trans_lt (hr'.trans_le (min_le_left _ _))) same).1
  change torusHeight b lam (V+T) h-torusHeight b lam V h = A*h+w*(D h-D 0) at ih
  have error : |D h-D 0| ≤ ε*r := by
    by_cases zero : h=0
    · simp [zero,(mul_pos hp hr).le]
    have abspos := abs_pos.mpr zero
    have dist : dist h 0 < u := by simpa [Real.dist_eq] using small.trans_lt (hr'.trans_le (min_le_right _ _))
    have step := near (show h ∈ ({0}ᶜ : Set ℝ) from zero) dist
    rw [Real.dist_eq,sub_zero,abs_mul,abs_inv,←div_eq_inv_mul,div_lt_iff₀ abspos] at step
    exact step.le.trans (mul_le_mul_of_nonneg_left small hp.le)
  have weighted : |w*(D h-D 0)| ≤ ε*r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans error
  rw [slope]
  change |torusHeight b lam V h+A*h| ≤ _
  rw [show torusHeight b lam V h+A*h=torusHeight b lam (V+T) h-w*(D h-D 0) by linarith only [ih]]
  exact (abs_sub _ _).trans (by linarith only [weighted,vert])

/-- No geometric input is left as a hypothesis in the golden application
of the cell-mass comparison. This result holds throughout its supercritical range. -/
theorem golden_piece_projection_mass {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1)
    (w : ℝ) (hw : |w|≤1) :
    let b := goldenRatio
    let c := goldenConj
    let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
    ∀ᵐ V ∂(physicalHaar b : Measure PhaseSpace),
      let code := conjugateCrossingCode b c w (fun n => phaseLift (V n))
      ∃ N : ℕ, (∀ j ≥ N, code 0 j = Sum.inl ()) ∧
        ∀ ε : ℝ, 0<ε → ∃ d : ℝ, 0<d ∧ ∀ r : ℝ, 0<r → r<d → ∀ ξ : Measure ℝ,
          ξ {h | code h=code 0 ∧ |h|≤r ∧ |torusHeight b lam (V+T) h|≤ε*r} ≤
          ξ {h | code h=code 0 ∧ |h|≤r ∧ |torusHeight b lam V h+realConjugateSlope b lam c V N w*h|≤2*(ε*r)} := by
  intro b c T
  have hc : |goldenConj| < 1 := abs_lt.2 ⟨neg_one_lt_goldConj,goldConj_neg.trans zero_lt_one⟩
  have lp := (inv_pos.mpr gold_pos).trans hs
  have fast : goldenRatio * |lam*goldenConj| < 1 := by
    rw [abs_mul,abs_of_pos lp,abs_of_neg goldConj_neg]
    calc
      _ = -(goldenRatio*goldenConj)*lam := by ring
      _ < 1 := by simpa [gold_mul_goldConj] using h1
  have phys : T ∈ orbitGroup b := by
    have bridge (j : ℤ) : (((w:ℂ)*(goldenConj:ℂ)^j).re) = goldenConj^j*w := by
      rw [←Complex.ofReal_zpow,←Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
    simpa only [bridge,T,c,b] using golden_conjugate_phases (w:ℂ)
  exact conjugate_piece_projection_mass one_lt_gold hs h1 hc fast w hw phys _ (physicalHaar_stationary one_lt_gold).2

end Takagi
