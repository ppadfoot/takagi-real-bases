import Takagi.ComplexPlacement
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.KinkPlacement
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Uniform placement of complex child discs. At each level a rotation
turns the normal coordinate into the real kink lattice. The transverse
coordinate ranges over an interval of length at most twice the radius. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set MeasureTheory Filter
open scoped Topology ENNReal

private def normalRotation (d : ℂ) (nz : d≠0) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  rotation ⟨(‖d‖:ℂ)/d,mem_sphere_zero_iff_norm.2 (by
    simp [norm_div,Real.norm_of_nonneg (norm_nonneg d),norm_ne_zero_iff.mpr nz])⟩

private lemma normal_re {d : ℂ} (nz : d≠0) (z : ℂ) :
    (normalRotation d nz z).re = ‖d‖*(z/d).re := by
  change (((‖d‖:ℂ)/d)*z).re=_
  rw [show (‖d‖:ℂ)/d*z=(‖d‖:ℂ)*(z/d) by ring,Complex.re_ofReal_mul]

private lemma coordinate_bounds (T : ℂ ≃ₗᵢ[ℝ] ℂ) (z w : ℂ) :
    dist (T z).re (T w).re ≤ dist z w ∧ dist (T z).im (T w).im ≤ dist z w := by
  have eq : ‖T z-T w‖=dist z w := by rw [← map_sub,T.norm_map,dist_eq_norm]
  rw [←eq,Real.dist_eq,Real.dist_eq]
  exact ⟨Complex.abs_re_le_norm (T z-T w),Complex.abs_im_le_norm (T z-T w)⟩

/-- All sufficiently fine block depths admit a disc of radius κ‖c‖^n
inside each prescribed disc, avoiding all n earlier families of kink lines.
The placement constant is independent of the phases and the parent disc. -/
theorem complex_kink_free_placement {c : ℂ} (hc : c≠0) (hs : ‖c‖<1) :
    ∃ κ > 0, ∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ (U : ℕ → ℝ) (x : ℂ), ∃ y : ℂ,
      Metric.closedBall y (κ*‖c‖^n) ⊆ Metric.ball x e ∧
      ∀ i<n, Disjoint (Metric.closedBall y (κ*‖c‖^n)) (complexKinkLevel c (U i) i) := by
  classical
  let ρ := ‖c‖
  have hp : 0<ρ := norm_pos_iff.mpr hc
  set M : ℝ := (PLProfile.N:ℝ)+1
  have M1 : 1 ≤ M := by simp only [M]; linarith [(Nat.cast_nonneg PLProfile.N : (0:ℝ) ≤ PLProfile.N)]
  let κ := (1-ρ)/(64*M)
  have hκ : 0<κ := div_pos (sub_pos.mpr hs) (by positivity)
  refine ⟨κ,hκ,?_⟩
  intro e he
  let R := e/2
  have hR : 0<R := by dsimp [R]; positivity
  have shrink := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hs).const_mul κ
  have count := (tendsto_self_mul_const_pow_of_lt_one hp.le hs).const_mul (2*κ*M)
  filter_upwards [shrink.eventually (gt_mem_nhds (show κ*0 < R by simpa using hR)),
    count.eventually (gt_mem_nhds (show (2*κ*M)*0 < R/4 by simpa using (by positivity : 0<R/4)))] with n small few
  let d := κ*ρ^n
  have hd : 0<d := mul_pos hκ (pow_pos hp _)
  change d < R at small
  change (2*κ*M)*((n:ℝ)*ρ^n) < R/4 at few
  intro U x
  let T (i : ℕ) := normalRotation (c^i) (pow_ne_zero i hc)
  let f (i : ℕ) (z : ℂ) := ((T i z).re,(T i z).im)
  let A (i : ℕ) := RealKinkPlacement.obstacles ρ (U i) (T i x).re R d i
  let Q (i : ℕ) := A i ×ˢ Metric.closedBall (T i x).im R
  let S (i : ℕ) := f i ⁻¹' Q i
  let total := ⋃ i ∈ Finset.range n, S i
  let cost (i : ℕ) := (PLProfile.N:ℝ)*((8*R/ρ^i+1)*(2*d))
  have obstacle (i : ℕ) : volume (S i) ≤ ENNReal.ofReal (cost i*(2*R)) := by
    have mp : MeasurePreserving (f i) volume volume :=
      Complex.volume_preserving_equiv_real_prod.comp (T i).measurePreserving
    apply (mp.measure_preimage_le (Q i)).trans
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_closedBall,ENNReal.ofReal_mul (show 0≤cost i by dsimp [cost]; positivity)]
    exact mul_le_mul_right' (by simpa [A,cost,abs_of_pos hp] using
      RealKinkPlacement.obstacle_mass (c := ρ) hR.le hd.le (U i) (T i x).re i) _
  have total_mass : volume total ≤ ENNReal.ofReal ((∑ i ∈ Finset.range n, cost i)*(2*R)) := by
    apply (measure_biUnion_finset_le _ _).trans
    rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (by intro i hi; dsimp [cost]; positivity)]
    exact Finset.sum_le_sum (fun i _ => obstacle i)
  have Nle : (PLProfile.N:ℝ) ≤ M := by simp only [M]; linarith
  have costle (i : ℕ) : cost i ≤ (16*R*κ*M)*(ρ^n/ρ^i)+2*d*M := by
    have e : (8*R/ρ^i+1)*(2*d) = (16*R*κ)*(ρ^n/ρ^i)+2*d := by dsimp [d]; ring
    simp only [cost]; rw [e]
    calc (PLProfile.N:ℝ)*((16*R*κ)*(ρ^n/ρ^i)+2*d) ≤ M*((16*R*κ)*(ρ^n/ρ^i)+2*d) :=
          mul_le_mul_of_nonneg_right Nle (by positivity)
      _ = _ := by ring
  have rearrange : (∑ i ∈ Finset.range n, cost i) ≤
      (16*R*κ*M)*(∑ i ∈ Finset.range n, ρ^n/ρ^i) + (2*κ*M)*((n:ℝ)*ρ^n) := by
    refine (Finset.sum_le_sum fun i _ => costle i).trans_eq ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum]; simp [d]; ring
  have cap := mul_le_mul_of_nonneg_left (older_geometric_weight hp hs n) (show 0≤16*R*κ*M by positivity)
  have id : (16*R*κ*M)*(1/(1-ρ))=R/4 := by
    dsimp [κ]; field_simp [show 1-ρ≠0 from (sub_pos.mpr hs).ne']; ring
  rw [id] at cap
  have price : (∑ i ∈ Finset.range n, cost i) < R/2 := by linarith
  have area : ENNReal.ofReal (R^2) ≤ volume (Metric.ball x R) := by
    rw [Complex.volume_ball,ENNReal.ofReal_pow hR.le]
    have pi_lower : (1:ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
    have hpNN : (1:NNReal) ≤ NNReal.pi := by exact_mod_cast pi_lower
    exact le_mul_of_one_le_right' (by exact_mod_cast hpNN)
  have tooSmall : volume total < volume (Metric.ball x R) := by
    apply (total_mass.trans_lt ?_).trans_le area
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    nlinarith [mul_lt_mul_of_pos_right price (show 0<2*R by positivity)]
  obtain ⟨y,hy,miss⟩ := Set.not_subset.mp (fun incl => (not_le_of_gt tooSmall) (measure_mono incl))
  refine ⟨y,?_,?_⟩
  · intro z hz
    have tri := dist_triangle z y x
    change dist z y ≤ d at hz
    change dist y x < R at hy
    change dist z x < e
    dsimp [R] at small hy
    linarith
  · intro i hi
    apply Set.disjoint_left.mpr
    intro z hz hk
    have normEq (w : ℂ) : (T i w).re/ρ^i = (w/c^i).re := by
      change (normalRotation _ _ w).re/_=_
      rw [normal_re,norm_pow]; exact mul_div_cancel_left₀ _ (pow_ne_zero i hp.ne')
    have hit : (T i z).re ∈ kinkLattice ρ (U i) i := by
      obtain ⟨m,k,hk⟩ := hk
      exact ⟨m,k,by rw [normEq]; exact hk⟩
    have a := coordinate_bounds (T i) y x
    have b := coordinate_bounds (T i) z y
    have oc := RealKinkPlacement.obstacle_hit (c := ρ) hp.ne' small.le (a.1.trans_lt hy) (b.1.trans hz) hit
    exact miss (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,oc,(a.2.trans_lt hy).le⟩)

end Takagi.Prof
