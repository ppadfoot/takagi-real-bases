import Takagi.Prof.PLBasic
import Takagi.WindowSquare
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
import Takagi.WindowProgression

/-! A uniform square bound for input points that pass a physical window
test. Summing over the finite choice of lengths and residues eliminates
all dependence on the individual choice made by each input. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set MeasureTheory Filter
open scoped ENNReal

private def countTarget (p : ℝ) (M m : ℕ) := ⌈(p*M-(2*p+1)*m)/m⌉₊

private lemma cost_bound {β p s : ℝ} (pos : 0<β) (h1 : β≤1) (hs : 0≤s)
    (M : ℕ) {m : ℕ} (hm : 0<m) :
    s*(β^m)^countTarget p M m ≤
      s*β^(p*M) * β^(-(2*p+1)*m) := by
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have cnt := (div_le_iff₀ mp).1 (Nat.le_ceil ((p*M-(2*p+1)*m)/m))
  change p*M-(2*p+1)*m ≤ (countTarget p M m:ℝ)*m at cnt
  have h := Real.rpow_le_rpow_of_exponent_ge pos h1 (show p*M+(-(2*p+1)*m)≤((m*countTarget p M m:ℕ):ℝ) by
    push_cast; linarith)
  rw [Real.rpow_natCast,pow_mul,Real.rpow_add pos] at h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hs

open scoped Classical in
/-- Uniform in the observation scale, position and input set. For side s
and window length M, the estimate is C s β^(p M), where β^m is the cost
of a successful length-m step. The explicit C depends only on the finite
block set, p and β. -/
theorem tent_window_square_decay {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ B>0, ∀ (V : ℤ → ℝ) (ms : Finset ℕ) (β p : ℝ), 0<β → β≤1 → 0≤p →
    (∀ m ∈ ms, 0<m) → ∀ (K : ℕ) (a v : ℝ) (E : Set ℝ),
      let l := windowStart (Real.logb 2 b) K
      let r := windowStop (Real.logb 2 lam⁻¹) K
      let s := ((2:ℝ)^(K+1))⁻¹
      let S := Finset.Ico l r
      let tests (x : ℝ) (m j : ℕ) := physicalPhase b (fun i => (V i:PhaseCircle)) x j ∈
        returnPhases b lam ((B+1)*lam^m) (ENNReal.ofReal (β^m/2))
      (∀ m ∈ ms, m≤r-l) →
      (∀ x ∈ E, x ∈ Ico a (a+s) ∧ height tent b lam V x ∈ Ico v (v+s)) →
      (∀ x ∈ E, ∃ m ∈ ms, ENNReal.ofReal p <
        (((S.filter (tests x m)).card:ℝ≥0∞)/S.card)) →
      volume E ≤ (∑ m ∈ ms, (m:ℝ≥0∞)*ENNReal.ofReal (β^(-(2*p+1)*m))) *
        ENNReal.ofReal (s*β^(p*((r-l:ℕ):ℝ))) := by
  classical
  obtain ⟨B,hB,square⟩ := tent_physical_square_mass hb hs h1
  refine ⟨B,hB,?_⟩
  intro V ms β p hβ hβ1 hp positive K a v E l r s S tests fits inside visits
  let M := r-l
  let L (m d : ℕ) := (M-1-d)/m
  let C (m d : ℕ) := {x ∈ E | countTarget p M m ≤ ((Finset.range (L m d)).filter
    (fun j => tests x m (l+d+j*m))).card}
  have cover : E ⊆ ⋃ m ∈ ms, ⋃ d ∈ Finset.range m, C m d := by
    intro x hE
    obtain ⟨m,hm,hit⟩ := visits x hE
    have pos := positive m hm
    have Spos : S.Nonempty := Finset.nonempty_Ico.mpr (by have := fits m hm; omega)
    have clean := (ENNReal.lt_div_iff_mul_lt (Or.inr (by simp)) (Or.inl (by simp))).mp hit
    have numer : p*(S.card:ℝ) < ((S.filter (tests x m)).card:ℝ) := by
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hp,←ENNReal.ofReal_natCast] at clean
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hp (Nat.cast_nonneg _))).mp clean
    have count : p*(M:ℝ)<((S.filter (tests x m)).card:ℝ) := by
      simpa only [S,Nat.card_Ico] using numer
    obtain ⟨d,hd,_,_,_,good⟩ := good_window_progression pos (fits m hm) (tests x m) hp count
    exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion₂.mpr ⟨d,Finset.mem_range.mpr hd,hE,good⟩⟩
  have bound (m : ℕ) (hm : m ∈ ms) (d : ℕ) (hd : d ∈ Finset.range m) :
      volume (C m d) ≤ ENNReal.ofReal (β^(-(2*p+1)*m)) * ENNReal.ofReal (s*β^(p*(M:ℝ))) := by
    have pos := positive m hm
    have ord := residue_grid pos (fits m hm) (Finset.mem_range.mp hd)
    have win (j : ℕ) (hj : j≤L m d) : l+d+j*m ∈ Finset.Ico l r := by
      have h := ord.2.1 j hj
      change d+j*m<r-l at h
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    have raw := square V K (l+d) m (L m d) (countTarget p M m) a v (β^m) (C m d)
      (pow_pos hβ _) (pow_le_one₀ hβ.le hβ1) win (fun x hx => inside x hx.1) (fun _ hx => hx.2)
    apply raw.trans
    rw [←ENNReal.ofReal_mul (Real.rpow_pos_of_pos hβ _).le,mul_comm (β^(_ : ℝ))]
    exact ENNReal.ofReal_le_ofReal (cost_bound (s := s) hβ hβ1 (by dsimp [s]; positivity) M pos)
  calc
    volume E ≤ _ := measure_mono cover
    _ ≤ _ := measure_biUnion_finset_le ms _
    _ ≤ ∑ m ∈ ms, ∑ d ∈ Finset.range m, volume (C m d) :=
      Finset.sum_le_sum fun m _ => measure_biUnion_finset_le (Finset.range m) _
    _ ≤ ∑ m ∈ ms, ∑ _d ∈ Finset.range m,
      ENNReal.ofReal (β^(-(2*p+1)*m)) * ENNReal.ofReal (s*β^(p*(M:ℝ))) :=
      Finset.sum_le_sum fun m hm => Finset.sum_le_sum (bound m hm)
    _ = _ := by simp [Finset.sum_mul,nsmul_eq_mul,mul_assoc,M]

end Takagi.Prof