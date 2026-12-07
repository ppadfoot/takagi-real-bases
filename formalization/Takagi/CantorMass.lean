import Takagi.CantorGeometry
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-! The ternary product probability and its relative mass estimate. A small
ball meets only one coarse cylinder. A descendant of fixed extra depth lies
inside the ball and has a whole child outside the specified strip. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Filter
open scoped Topology ENNReal

def ternaryLaw : Measure TernaryAddress :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Fin 3)).toMeasure)

instance : IsProbabilityMeasure ternaryLaw := by unfold ternaryLaw; infer_instance

theorem ternaryLaw_cylinder (v : TernaryAddress) (k : ℕ) :
    ternaryLaw (PiNat.cylinder v k) = ENNReal.ofReal ((1/3:ℝ)^k) := by
  rw [PiNat.cylinder_eq_pi,ternaryLaw,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have one (j : Fin 3) : (PMF.uniformOfFintype (Fin 3)).toMeasure {j} =
      ENNReal.ofReal (1/3:ℝ) := by
    rw [PMF.toMeasure_apply_singleton _ j (measurableSet_singleton _),PMF.uniformOfFintype_apply]
    norm_num [ENNReal.ofReal_div_of_pos]
  simp only [one,Finset.prod_const,Finset.card_range,ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/3)]

/-- The fair address law has full support. -/
instance : Measure.IsOpenPosMeasure ternaryLaw where
  open_pos O hO hne := by
    obtain ⟨v,hv⟩ := hne
    obtain ⟨S,⟨w,k,rfl⟩,_,sub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Fin 3)).exists_subset_of_mem_open hv hO
    have pos : 0 < ternaryLaw (PiNat.cylinder w k) := by
      rw [ternaryLaw_cylinder,ENNReal.ofReal_pos]; positivity
    exact (pos.trans_le (measure_mono sub)).ne'

/-- For a continuous code on compact ternary space, the image is exactly the
set of points whose every open neighborhood has positive pushforward mass. -/
theorem ternaryLaw_map_support {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] {f : TernaryAddress → E} (hf : Continuous f) (z : E) :
    z ∈ range f ↔ ∀ O : Set E, IsOpen O → z ∈ O → 0 < ternaryLaw.map f O := by
  constructor
  · rintro ⟨v,rfl⟩ O hO hz
    rw [Measure.map_apply hf.measurable hO.measurableSet]
    exact (hO.preimage hf).measure_pos _ ⟨v,hz⟩
  · intro test
    by_contra miss
    have op := (isCompact_range hf).isClosed.isOpen_compl
    have bad := test _ op miss
    rw [Measure.map_apply hf.measurable op.measurableSet] at bad
    simp at bad

private lemma geometric_bracket {s g r : ℝ} (hs : 0 < s) (h1 : s < 1)
    (hr : 0 < r) (small : r ≤ g) :
    ∃ k : ℕ, g*s^(k+1) < r ∧ r ≤ g*s^k := by
  classical
  have E : ∃ n : ℕ, g*s^n < r :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.le h1).const_mul g).eventually
      (gt_mem_nhds (show g*0 < r by simpa using hr)) |>.exists
  obtain ⟨k,eq⟩ : ∃ k, Nat.find E = k+1 := Nat.exists_eq_succ_of_ne_zero (by
    intro eq; have h := Nat.find_spec E; simp [eq,not_lt.mpr small] at h)
  exact ⟨k,eq ▸ Nat.find_spec E,le_of_not_gt (Nat.find_min E (show k<Nat.find E by omega))⟩

/-- A direct lower bound on the share of ball mass escaping a strip of relative
width ε. The same ε works for all centers, radii and test strips. -/
theorem address_relative_escape {L A : Type*} [MeasurableSpace (ℕ → A)]
    (μ : Measure (ℕ → A)) {weight : ℝ} (positive : 0<weight)
    (cyl : ∀ v k, μ (PiNat.cylinder v k)=ENNReal.ofReal (weight^k))
    (ball : (ℕ → A) → ℝ → Set (ℕ → A)) (outside : L → ℝ → Set (ℕ → A))
    {s gap cap width : ℝ} (hs : 0<s) (h1 : s<1) (hg : 0<gap) (hw : 0<width)
    (outer : ∀ v k r, 0<r → r ≤ gap*s^k → ball v r ⊆ PiNat.cylinder v k)
    (inner : ∀ v k r, cap*s^k < r → PiNat.cylinder v k ⊆ ball v r)
    (mono : ∀ l {a b : ℝ}, a ≤ b → outside l b ⊆ outside l a)
    (child : ∀ v k l, ∃ w ∈ PiNat.cylinder v k, PiNat.cylinder w (k+1) ⊆ outside l (width*s^k)) :
    ∃ ε > 0, ∀ v r, 0<r → r ≤ gap → ∀ l,
      ENNReal.ofReal ε * μ (ball v r) ≤ μ (ball v r ∩ outside l (ε*r)) := by
  obtain ⟨M,small⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.le h1).const_mul cap).eventually
    (gt_mem_nhds (show cap*0 < gap*s by simpa using mul_pos hg hs)) |>.exists
  change cap*s^M < gap*s at small
  let ε := min (weight^(M+1)) (width*s^M/gap)
  have he : 0<ε := lt_min (by positivity) (div_pos (mul_pos hw (pow_pos hs _)) hg)
  refine ⟨ε,he,?_⟩
  intro v r hr hr0 l
  obtain ⟨k,hk,hk'⟩ := geometric_bracket hs h1 hr hr0
  have fit : cap*s^(k+M)<r := by
    calc
      _ = (cap*s^M)*s^k := by rw [pow_add]; ring
      _ < (gap*s)*s^k := mul_lt_mul_of_pos_right small (pow_pos hs _)
      _ < _ := by simpa only [pow_succ,mul_assoc,mul_comm s] using hk
  obtain ⟨w,hwv,exit⟩ := child v (k+M) l
  have inBall := inner v (k+M) r fit
  have below : PiNat.cylinder w (k+M+1) ⊆ PiNat.cylinder v (k+M) := by
    rw [←PiNat.mem_cylinder_iff_eq.mp hwv]
    exact PiNat.cylinder_anti w (by omega)
  have scale : ε*r ≤ width*s^(k+M) := calc
    _ ≤ (width*s^M/gap)*(gap*s^k) := mul_le_mul (min_le_right ..) hk' hr.le (by positivity)
    _ = _ := by rw [pow_add]; field_simp; ring
  calc
    _ ≤ ENNReal.ofReal (weight^(M+1)) * μ (PiNat.cylinder v k) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left ..)) (measure_mono (outer v k r hr hk'))
    _ = μ (PiNat.cylinder w (k+M+1)) := by
      rw [cyl,cyl,←ENNReal.ofReal_mul (by positivity),
        ←pow_add]; congr 2; omega
    _ ≤ _ := by apply measure_mono; intro x hx; exact ⟨inBall (below hx),mono l scale (exit hx)⟩

theorem ternary_relative_escape {L : Type*}
    (ball : TernaryAddress → ℝ → Set TernaryAddress) (outside : L → ℝ → Set TernaryAddress)
    {s gap cap width : ℝ} (hs : 0<s) (h1 : s<1) (hg : 0<gap) (hw : 0<width)
    (outer : ∀ v k r, 0<r → r ≤ gap*s^k → ball v r ⊆ PiNat.cylinder v k)
    (inner : ∀ v k r, cap*s^k < r → PiNat.cylinder v k ⊆ ball v r)
    (mono : ∀ l {a b : ℝ}, a ≤ b → outside l b ⊆ outside l a)
    (child : ∀ v k l, ∃ w ∈ PiNat.cylinder v k, PiNat.cylinder w (k+1) ⊆ outside l (width*s^k)) :
    ∃ ε > 0, ∀ v r, 0<r → r ≤ gap → ∀ l,
      ENNReal.ofReal ε * ternaryLaw (ball v r) ≤ ternaryLaw (ball v r ∩ outside l (ε*r)) :=
  address_relative_escape ternaryLaw (by norm_num : (0:ℝ)<1/3) ternaryLaw_cylinder ball outside hs h1 hg hw outer inner mono child

end Takagi
