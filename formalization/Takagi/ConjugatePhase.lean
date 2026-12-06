import Takagi.ConjugateSplit
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Real.GoldenRatio

/-! The contracting conjugate produces actual translations in the physical
phase group. Both embeddings preserve every integral Laurent relation. -/
noncomputable section
namespace Takagi
open Set Polynomial
open scoped Polynomial

/-- For every complex direction z the conjugate translation belongs to the
physical orbit closure at the real base. All integer coordinates are included. -/
theorem conjugate_phase_mem {K : Type*} [Field K] (σ : K →+* ℝ) (τ : K →+* ℂ) (a : K) (z : ℂ) :
    (fun j : ℤ => (((z*(τ a)^j).re:ℝ):PhaseCircle)) ∈ orbitGroup (σ a) := by
  apply (mem_orbitGroup_iff _).mpr
  intro h hz
  let A := ∑ j ∈ h.support, (h j : K) * a^j
  have hs : σ A = phaseFrequency (σ a) h := by simp [A,phaseFrequency]
  have hA : A = 0 := σ.injective (by simpa using hs.trans hz)
  have ht : (∑ j ∈ h.support, (h j : ℂ)*(τ a)^j) = 0 := by
    simpa [A] using congrArg τ hA
  have hsum : (∑ j ∈ h.support, (h j : ℝ)*(z*(τ a)^j).re) = 0 := by
    have H := congrArg Complex.re (show z*(∑ j ∈ h.support, (h j : ℂ)*(τ a)^j) = 0 by rw [ht,mul_zero])
    rw [Finset.mul_sum] at H
    have scale (t : ℤ) (w : ℂ) : ((t:ℂ)*w).re = (t:ℝ)*w.re := by simp [Complex.mul_re]
    simpa only [mul_left_comm z,Complex.re_sum,scale,Complex.zero_re] using H
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  have angle : Finsupp.linearCombination ℤ (fun j : ℤ => (((z*(τ a)^j).re:ℝ):PhaseCircle)) h = 0 := by
    change (∑ j ∈ h.support, h j • q (z*(τ a)^j).re) = 0
    simp only [← map_zsmul, ← map_sum, zsmul_eq_mul,hsum,map_zero]
  change (AddCircle.toCircle _ : ℂ) = 1
  rw [angle,AddCircle.toCircle_zero]; rfl

/-- At every real base with a nonzero frequency in all future tails there is
one contracting complex root whose entire family of conjugate translations
lies in the physical group. -/
theorem contracting_phase_of_remote_frequency {b ξ : ℝ} (hb : 1 < b) (hξ : ξ ≠ 0)
    (tail : ∀ n : ℕ, FutureFrequency b n ξ) :
    ∃ (P : ℤ[X]) (c : ℂ), P.IsPrimitive ∧ Irreducible (P.map (algebraMap ℤ ℚ)) ∧
      aeval b P = 0 ∧ aeval c P = 0 ∧ 0 < ‖c‖ ∧ ‖c‖ < 1 ∧
      ∀ z : ℂ, (fun j : ℤ => (((z*c^j).re:ℝ):PhaseCircle)) ∈ orbitGroup b := by
  rcases remote_or_contracting_conjugate hb with impossible | ⟨_,P,c,prim,irr,br,_,cr,pos,small⟩
  · exact (hξ (impossible ξ tail)).elim
  refine ⟨P,c,prim,irr,br,cr,pos,small,?_⟩
  let f := P.map (algebraMap ℤ ℚ)
  letI : Fact (Irreducible f) := ⟨irr⟩
  have r : f.eval₂ (algebraMap ℚ ℝ) b = 0 := (aeval_map_algebraMap ℚ b P).trans br
  have s : f.eval₂ (algebraMap ℚ ℂ) c = 0 := (aeval_map_algebraMap ℚ c P).trans cr
  let σ := AdjoinRoot.lift (algebraMap ℚ ℝ) b r
  let τ := AdjoinRoot.lift (algebraMap ℚ ℂ) c s
  intro z
  have H := conjugate_phase_mem σ τ (AdjoinRoot.root f) z
  simpa only [σ,τ,AdjoinRoot.lift_root] using H

/-- At the golden ratio the recurrence gives an integral polynomial
reciprocal. In particular 1 survives all future depths. -/
theorem golden_future_frequency (n : ℕ) : FutureFrequency goldenRatio n 1 := by
  apply future_frequency_of_reciprocal (X-1)
  · simp only [map_sub,map_one,aeval_X]
    nlinarith [gold_sq]
  · exact ⟨1,by simp⟩

/-- The selected direction in the golden-ratio example is the actual
conjugate (1-√5)/2. -/
theorem golden_conjugate_phases (z : ℂ) :
    (fun j : ℤ => (((z*(goldenConj:ℂ)^j).re:ℝ):PhaseCircle)) ∈ orbitGroup goldenRatio := by
  obtain ⟨P,c,_,irr,br,cr,_,small,mem⟩ :=
    contracting_phase_of_remote_frequency one_lt_gold one_ne_zero golden_future_frequency
  let f := P.map (algebraMap ℤ ℚ)
  let Q : ℚ[X] := X^2-X-1
  have froot : aeval goldenRatio f = 0 := (aeval_map_algebraMap ℚ goldenRatio P).trans br
  have alg : IsAlgebraic ℚ goldenRatio := ⟨f,irr.ne_zero,froot⟩
  have div : f ∣ minpoly ℚ goldenRatio :=
    (minpoly.irreducible alg.isIntegral).dvd_symm irr (minpoly.dvd ℚ _ froot)
  have gr : aeval goldenRatio Q = 0 := by simp [Q]
  have dvd := div.trans (minpoly.dvd ℚ _ gr)
  obtain ⟨t,ht⟩ := dvd
  have cf : aeval c f = 0 := (aeval_map_algebraMap ℚ c P).trans cr
  have cq : aeval c Q = 0 := by rw [ht,map_mul,cf,zero_mul]
  have poly : c^2-c-1 = 0 := by simpa [Q] using cq
  have sum : (goldenRatio:ℂ)+goldenConj = 1 := by exact_mod_cast gold_add_goldConj
  have prod : (goldenRatio:ℂ)*goldenConj = -1 := by exact_mod_cast gold_mul_goldConj
  have roots : (c-goldenRatio)*(c-goldenConj) = 0 := by
    calc
      _ = c^2-c*((goldenRatio:ℂ)+goldenConj)+(goldenRatio:ℂ)*goldenConj := by ring
      _ = 0 := by rw [sum,prod,mul_one]; linear_combination poly
  rcases mul_eq_zero.mp roots with left | right
  · rw [sub_eq_zero.mp left,Complex.norm_real,Real.norm_of_nonneg gold_pos.le] at small
    exact (one_lt_gold.asymm small).elim
  · simpa only [sub_eq_zero.mp right] using mem z

end Takagi
