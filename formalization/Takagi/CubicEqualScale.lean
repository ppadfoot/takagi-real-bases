import Takagi.ComplexPhysicalDirections
import Takagi.Examples

/-! The cubic equal-scale parameters from Remark 5.14. The same conjugate
produces physical phase translations and the joint three-dimensional
direction measure. -/
noncomputable section
namespace Takagi
open Set Polynomial MeasureTheory
open scoped Polynomial

/-- The cubic in Remark 5.14 selects a unique real base above nine. -/
theorem cubic_base_exists_unique : ∃! b : ℝ, 9<b ∧ b^3-9*b^2-1=0 := by
  let f (x : ℝ) := x^2*(x-9)
  have cont : Continuous f := by fun_prop
  obtain ⟨b,hb,root⟩ := intermediate_value_Icc (by norm_num : (9:ℝ)≤10) cont.continuousOn
    (show (1:ℝ) ∈ Icc (f 9) (f 10) by norm_num [f])
  change b^2*(b-9)=1 at root
  have above : 9<b := lt_of_le_of_ne hb.1 (by rintro rfl; norm_num at root)
  refine ⟨b,⟨above,by linarith only [root]⟩,?_⟩
  rintro x ⟨hx,hp⟩
  have mono {u v : ℝ} (hu : 9<u) (uv : u<v) : f u<f v := by
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (pow_le_pow_left₀ (by linarith) uv.le 2)
      (sub_lt_sub_right uv 9) (by linarith) (pow_pos (by linarith) 2)
  have equal : f x = f b := by dsimp [f]; linarith only [root,hp]
  exact le_antisymm (le_of_not_gt fun h => (mono above h).ne equal.symm)
    (le_of_not_gt fun h => (mono hx h).ne equal)

/-- The selected nonreal conjugate has exactly the scale of the horizontal
coordinate in the height projection. No irreducibility hypothesis is needed. -/
theorem cubic_equalScale_conjugate {b : ℝ} (hb : 9<b) (root : b^3-9*b^2-1=0) :
    ∃ c : ℂ, c.im≠0 ∧ c^3-9*c^2-1=0 ∧ ‖c‖=b^(-(1/2:ℝ)) ∧ ‖c‖=(b*b^(-(1/2:ℝ)))⁻¹ ∧
      (∀ n : ℕ, 0<n → ∀ r : ℚ, c^n≠(r:ℂ)) ∧
      ∀ z : ℂ, (fun j : ℤ => (((z*c^j).re:ℝ):PhaseCircle)) ∈ orbitGroup b := by
  have bl : 1<b := by linarith
  have bp := zero_lt_one.trans bl
  have tail : ∀ n : ℕ, FutureFrequency b n 1 := future_frequency_of_reciprocal (X^2-9*X)
    (by simp [map_ofNat]; linarith only [root]) ⟨1,by simp⟩
  obtain ⟨P,c,_,irr,br,cr,pos,small,translations⟩ := contracting_phase_of_remote_frequency bl one_ne_zero tail
  let f := P.map (algebraMap ℤ ℚ)
  letI : Fact (Irreducible f) := ⟨irr⟩
  have r : f.eval₂ (algebraMap ℚ ℝ) b=0 := (aeval_map_algebraMap ℚ b P).trans br
  have s : f.eval₂ (algebraMap ℚ ℂ) c=0 := (aeval_map_algebraMap ℚ c P).trans cr
  let σ := AdjoinRoot.lift (algebraMap ℚ ℝ) b r
  let τ := AdjoinRoot.lift (algebraMap ℚ ℂ) c s
  let a := AdjoinRoot.root f
  have eq : a^3-9*a^2-1=0 := σ.injective (by simpa [σ,a,map_ofNat] using root)
  have poly := congrArg τ eq
  simp [τ,a,map_ofNat] at poly
  have realRoot : (b:ℂ)^3-9*(b:ℂ)^2-1=0 := by exact_mod_cast root
  have diff : c-(b:ℂ)≠0 := by
    intro e
    have := sub_eq_zero.mp e
    rw [this,Complex.norm_real,Real.norm_of_nonneg bp.le] at small
    linarith
  have quadratic : c^2+((b:ℂ)-9)*c+(b:ℂ)*((b:ℂ)-9)=0 := by
    apply (mul_eq_zero.mp (show (c-(b:ℂ))*(c^2+((b:ℂ)-9)*c+(b:ℂ)*((b:ℂ)-9))=0 by
      linear_combination poly-realRoot)).resolve_left diff
  have re := congrArg Complex.re quadratic
  have im := congrArg Complex.im quadratic
  simp [pow_two,Complex.mul_re,Complex.mul_im] at re im
  have nr : c.im≠0 := by
    intro zero
    have rc : c=(c.re:ℂ) := Complex.ext (by simp) (by simp [zero])
    have cq : c.re^3-9*c.re^2-1=0 := by rw [rc] at poly; exact_mod_cast poly
    have lt : c.re<1 := (Complex.re_le_norm c).trans_lt small
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c.re) (show c.re-9≤0 by linarith)]
  have sum : 2*c.re+(b-9)=0 := (mul_eq_zero.mp (show c.im*(2*c.re+(b-9))=0 by linarith only [im])).resolve_left nr
  have normsq : ‖c‖^2=b*(b-9) := by
    nlinarith only [Complex.sq_norm_sub_sq_re c,re,congrArg (c.re * ·) sum]
  let lam := b^(-(1/2:ℝ))
  have lp : 0<lam := Real.rpow_pos_of_pos bp _
  have lamsq : lam^2=b⁻¹ := by
    dsimp [lam]; rw [←Real.rpow_mul_natCast bp.le]; norm_num; exact Real.rpow_neg_one b
  have square : b*‖c‖^2=1 := by rw [normsq]; linarith only [root]
  have same : ‖c‖=lam := by
    have equal : ‖c‖^2=lam^2 := by rw [lamsq]; apply (mul_right_inj' bp.ne').mp; simpa [bp.ne'] using square
    nlinarith [sq_nonneg (‖c‖-lam)]
  have inverse : ‖c‖=(b*lam)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [same]; calc
      _ = b*lam^2 := by ring
      _ = 1 := by rw [lamsq,mul_inv_cancel₀ bp.ne']
  refine ⟨c,nr,poly,same,inverse,?_,translations⟩
  simpa only [σ,τ,a,AdjoinRoot.lift_root] using conjugate_powers_not_rational σ τ a
    (by simpa only [σ,a,AdjoinRoot.lift_root] using bl) (by simpa only [τ,a,AdjoinRoot.lift_root] using small)

/-- Actual direction laws in every parameter ball at the cubic equality:
the scalar and spatial conclusions use the same probability and parameter. -/
theorem cubic_direction_measure {b : ℝ} (hb : 9<b) (root : b^3-9*b^2-1=0) :
    let q := (b*b^(-(1/2:ℝ)))⁻¹
    ∃ c : ℂ, c.im≠0 ∧ ‖c‖=q ∧
      (∀ z : ℂ, (fun j : ℤ => (((z*c^j).re:ℝ):PhaseCircle)) ∈ orbitGroup b) ∧
      ∀ (U : ℕ → ℝ) (x₀ : ℂ) (r : ℝ), 0<r →
        ∃ (x : FourAddress → ℂ) (ω : Measure ℂ),
          Topology.IsClosedEmbedding x ∧ range x ⊆ Metric.ball x₀ r ∧
          (∀ z ∈ range x, ContinuousAt (complexPastSlope c q U) z) ∧
          IsProbabilityMeasure ω ∧ ω (range x)=1 ∧
          ScalarMassEscape (ω.map (complexPastSlope c q U)) ((complexPastSlope c q U) '' range x) ∧
          SpatialMassEscape (ω.map (fun z => (z,complexPastSlope c q U z)))
            ((fun z => (z,complexPastSlope c q U z)) '' range x) := by
  intro q
  obtain ⟨c,im,_,amplitude,eq,irr,tr⟩ := cubic_equalScale_conjugate hb root
  have nz : c≠0 := by rintro rfl; exact im rfl
  have small : ‖c‖<1 := amplitude.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))
  refine ⟨c,im,eq,tr,?_⟩
  intro U x₀ r hr
  obtain ⟨x,ω,emb,sub,cont,_,prob,full,scalar,joint⟩ := complex_past_direction_measure nz small irr
    ((norm_pos_iff.mpr nz).trans_eq eq) (eq ▸ small) U x₀ r hr
  exact ⟨x,ω,emb,sub,cont,prob,full,scalar,joint eq⟩

/-- Available unconditional graph bounds for the cubic test, uniform in phase. -/
theorem cubic_graph_bounds {b : ℝ} (hb : 9<b) :
    ∃ d : ℝ, 1<d ∧ ∀ (p : ℕ → ℝ) (I : Set ℝ), (interior I).Nonempty →
      ENNReal.ofReal d ≤ dimH (graph b (b^(-(1/2:ℝ))) p I) ∧
      dimH (graph b (b^(-(1/2:ℝ))) p I) ≤ ENNReal.ofReal (3/2) := by
  have bl : 1<b := by linarith
  have hs : b⁻¹<b^(-(1/2:ℝ)) := by
    rw [←Real.rpow_neg_one]; exact Real.rpow_lt_rpow_of_exponent_lt bl (by norm_num)
  have hl := Real.rpow_lt_one_of_one_lt_of_neg bl (by norm_num : -(1/2:ℝ)<0)
  obtain ⟨d,h,lo⟩ := tent_graph_dim_strict_lower bl hs hl
  refine ⟨d,h,fun p I hi => ⟨lo p I hi,?_⟩⟩
  convert graph_dim_power_upper bl (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1) p I using 1
  norm_num

end Takagi
