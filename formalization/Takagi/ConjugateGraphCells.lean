import Takagi.ConjugateSampling
import Takagi.MarkedFlip
import Takagi.StationaryReturns

/-! The conjugate comparison at the graph point selected by an actual
horizontal input. The countable partition of the input is fixed before
sampling its center or its conditional measure. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

private theorem floor_shift_period (s : ℝ) (k : ℤ) :
    ⌊2*(s+k)⌋ = ⌊2*s⌋+2*k := by
  rw [show 2*(s+k)=2*s+((2*k:ℤ):ℝ) by push_cast; ring,Int.floor_add_intCast]

private def translateCode (k : ℤ) : Unit ⊕ (ℤ × ℤ) → Unit ⊕ (ℤ × ℤ)
  | .inl u => .inl u
  | .inr p => .inr (p.1+2*k,p.2+2*k)

private theorem translateCode_injective (k : ℤ) : Function.Injective (translateCode k) := by
  rintro (u|⟨a,b⟩) (v|⟨c,d⟩) h <;> simpa [translateCode] using h

/-- Adding an integer period to a phase coordinate relabels the code
injectively. Equality of two codes is invariant under recentering. -/
private theorem crossingCode_recenter (b c w : ℝ) (V : PhaseSpace) (x h : ℝ) :
    let U (n : ℕ) := phaseLift (V n)
    let W (n : ℕ) := phaseLift ((V+translationOrbit b x) n)
    conjugateCrossingCode b c w W h=conjugateCrossingCode b c w W 0 ↔
      conjugateCrossingCode b c w U (x+h)=conjugateCrossingCode b c w U x := by
  intro U W
  have lift (n : ℕ) : (W n:PhaseCircle)=((U n+b^n*x:ℝ):PhaseCircle) := by
    rw [AddCircle.coe_add,(phaseLift_spec _).2,(phaseLift_spec _).2]
    simp [translationOrbit]
  have shifts (n : ℕ) : ∃ k : ℤ, W n=U n+b^n*x+(k:ℝ) := by
    obtain ⟨k,eq⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 (lift n))
    have e : (k:ℝ)=W n-(U n+b^n*x) := by simpa [zsmul_eq_mul] using eq
    exact ⟨k,by linarith⟩
  choose k hk using shifts
  have term (t : ℝ) (n : ℕ) :
      conjugateCrossingCode b c w W t n=translateCode (k n) (conjugateCrossingCode b c w U (x+t) n) := by
    let s := U n+b^n*(x+t)
    have e : W n + b^n*t=s+k n := by rw [hk]; dsimp [s]; ring
    simp only [conjugateCrossingCode,e,show s+k n+c^n*w=(s+c^n*w)+k n by ring,
      floor_shift_period,add_left_inj]
    change (if ⌊2*s⌋=⌊2*(s+c^n*w)⌋ then _ else _) = translateCode _ (if ⌊2*s⌋=⌊2*(s+c^n*w)⌋ then _ else _)
    split <;> rfl
  constructor <;> intro H <;> funext n
  · have eq := congrFun H n
    rw [term,term,add_zero] at eq
    exact translateCode_injective _ eq
  · rw [term,term,add_zero,congrFun H n]

/-- At every supercritical golden amplitude, a fixed base phase gives a
fixed partition of inputs for a sampled graph center. Both sides use one
arbitrary source measure on displacements and the same projection slope
whose essential support carries a nonatomic probability. -/
theorem golden_graph_cell_comparison {lam : ℝ} (hs : goldenRatio⁻¹<lam) (h1 : lam<1) :
    let b := goldenRatio
    let c := goldenConj
    let μ := (physicalHaar b : Measure PhaseSpace)
    ∃ A : PhaseSpace × ℝ → ℝ, Measurable A ∧
      (∀ w : ℝ, |w|≤1 → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∀ᵐ p ∂μ.prod ν,
        let V := p.1
        let x := p.2
        let T : PhaseSpace := fun j => ((c^j*w:ℝ):PhaseCircle)
        let code := conjugateCrossingCode b c w (fun n => phaseLift (V n))
        let a := A (V+translationOrbit b x,w)
        ∀ ε : ℝ, 0<ε → ∃ d : ℝ, 0<d ∧ ∀ r : ℝ, 0<r → r<d → ∀ ξ : Measure ℝ,
          ξ {h | code (x+h)=code x ∧ |h|≤r ∧
              |torusHeight b lam (V+T) (x+h)-torusHeight b lam (V+T) x|≤ε*r} ≤
          ξ {h | code (x+h)=code x ∧ |h|≤r ∧
              |torusHeight b lam V (x+h)-torusHeight b lam V x+a*h|≤2*(ε*r)}) ∧
      (∀ᵐ V ∂μ, ∃ ω : Measure ℝ, IsProbabilityMeasure ω ∧ NoAtoms ω ∧
        ∀ᵐ t ∂ω, ∀ s ∈ 𝓝 t, ((volume.restrict (ball (0:ℝ) 1)).map (fun w => A (V,w))) s ≠ 0) := by
  intro b c μ
  obtain ⟨A,mA,sample,support⟩ := golden_marked_conjugate_directions hs h1
  refine ⟨A,mA,?_,support⟩
  intro w hw ν prob
  have tr := translated_phase_sampling b (physicalHaar b) (physicalHaar_stationary one_lt_gold) ν
  filter_upwards [tr.quasiMeasurePreserving.ae (sample w hw)] with p hp
  rcases p with ⟨V,x⟩
  intro _ _ T code a ε ep
  obtain ⟨d,hd,H⟩ := hp.2 ε ep
  refine ⟨d,hd,?_⟩
  intro r hr hr' ξ
  have est := H r hr hr' ξ
  let W := V+translationOrbit b x
  let centered := conjugateCrossingCode b c w (fun n => phaseLift (W n))
  change ξ {h | centered h=centered 0 ∧ |h|≤r ∧ |torusHeight b lam (W+T) h|≤ε*r} ≤
    ξ {h | centered h=centered 0 ∧ |h|≤r ∧ |torusHeight b lam W h+a*h|≤2*(ε*r)} at est
  have labels (h : ℝ) : centered h=centered 0 ↔ code (x+h)=code x :=
    crossingCode_recenter b c w V x h
  have left (h : ℝ) : torusHeight b lam (W+T) h =
      torusHeight b lam (V+T) (x+h)-torusHeight b lam (V+T) x := by
    dsimp only [W]; rw [add_right_comm V (translationOrbit b x) T]
    exact torus_recenter one_lt_gold hs h1 _ _ _
  have right (h : ℝ) : torusHeight b lam W h=torusHeight b lam V (x+h)-torusHeight b lam V x :=
    torus_recenter one_lt_gold hs h1 _ _ _
  simpa only [labels,left,right] using est

end Takagi
