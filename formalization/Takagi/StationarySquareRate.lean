import Takagi.StationaryReturns
import Takagi.RecurrentScales

/-! The changing-phase limit in the stationary graph formula. The mass
is measured in a square centred on the actual two-sided graph point. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

def graphSquareMass (f : ℝ → ℝ) (x r : ℝ) :=
  volume {y : ℝ | |y-x|≤r ∧ |f y-f x|≤r}

theorem graphSquareMass_pos {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) {r : ℝ} (hr : 0<r) :
    0<(graphSquareMass f x r).toReal := by
  let A := {y : ℝ | |y-x|≤r ∧ |f y-f x|≤r}
  have near : A∈𝓝 x := by
    filter_upwards [ball_mem_nhds x hr,(hf.continuousAt (x := x)).eventually (ball_mem_nhds (f x) hr)] with y hy hfy
    exact ⟨(mem_ball.1 hy).le,(mem_ball.1 hfy).le⟩
  have sub : A⊆closedBall x r := fun _ h => h.1
  exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume near).ne' (lt_of_le_of_lt (measure_mono sub) (isBounded_closedBall.measure_lt_top (μ := volume))).ne

theorem height_shear {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (V : PhaseSpace) :
    let p (n : ℕ) := phaseLift (V n)
    (∃ L : ℝ≥0, LipschitzWith L (fun x => series b lam p x-torusHeight b lam V x)) ∧ Continuous (torusHeight b lam V) := by
  intro p
  let U (j : ℤ) := phaseLift (V j)
  have lifts : (fun j => (U j : PhaseCircle))=V := funext (fun j => (phaseLift_spec _).2)
  have prof (x : ℝ) : profileSeries tent b lam U x=series b lam p x := by
    apply tsum_congr; intro n; simp only [p,U,term,add_comm]
  have ht (x : ℝ) : height tent b lam U x=torusHeight b lam V x := by rw [←torusHeight_of_real,lifts]
  obtain ⟨L,lip⟩ := uniform_profile_minus_height_lipschitz tent_lipschitz tent_norm_le hb hs h1
  have he := lip U
  simp_rw [prof,ht] at he
  refine ⟨⟨L,he⟩,?_⟩
  have s := continuous_series ((inv_pos.2 (zero_lt_one.trans hb)).trans hs).le h1 b p
  simpa only [sub_sub_cancel] using s.sub he.continuous

theorem square_mass_at_shift {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (V : PhaseSpace) (x : ℝ) (n : ℕ) :
    graphSquareMass (torusHeight b lam V) x ((b⁻¹)^n) =
      ENNReal.ofReal ((b⁻¹)^n)*phaseReturnMass b lam (phaseShift^[n] (V+translationOrbit b x)) (((b*lam)⁻¹)^n) := by
  let U (j : ℤ) := phaseLift (V j)
  have lifts : (fun j => (U j : PhaseCircle))=V := funext (fun j => (phaseLift_spec _).2)
  have b0 := zero_lt_one.trans hb
  have sh : (fun j => (shift (physical U b x) n j : PhaseCircle))=phaseShift^[n] (V+translationOrbit b x) := by
    rw [iterate_physical b0.ne']
    funext j
    change ((U (j+n)+b^(j+(n:ℤ))*x : ℝ) : PhaseCircle) = V (j+n)+((b^j*(b^n*x):ℝ):PhaseCircle)
    rw [AddCircle.coe_add,(phaseLift_spec _).2,zpow_add₀ b0.ne',zpow_natCast,mul_assoc]
  rw [←sh,←lifts,graphSquareMass,phaseReturnMass]
  simpa only [torusHeight_of_real,inv_pow,returnSet] using square_return_mass tent_lipschitz tent_norm_le hb hs h1 U x n

private theorem physical_ae_at_inputs {b : ℝ} (μ : ProbabilityMeasure PhaseSpace) (hμ : μ∈stationaryLaws b)
    {P : PhaseSpace → Prop} (hp : ∀ᵐ W ∂(μ : Measure PhaseSpace), P W) :
    ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᵐ x : ℝ ∂volume, P (V+translationOrbit b x) := by
  obtain ⟨B,hB,mB,h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have full : ∀ᵐ W ∂(μ : Measure PhaseSpace), W∉B := measure_zero_iff_ae_nmem.1 h0
  have ct : Continuous (translationOrbit b) := continuous_pi fun j =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  have m : MeasurableSet {z : ℝ × PhaseSpace | z.2+translationOrbit b z.1∉B} :=
    (continuous_snd.add (ct.comp continuous_fst)).measurable mB.compl
  have H := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := (μ : Measure PhaseSpace)) m).1
    (Eventually.of_forall fun x => (hμ.2 ⟨translationOrbit b x,(translationOrbit b).range.le_topologicalClosure ⟨x,rfl⟩⟩).quasiMeasurePreserving.ae full)
  exact H.mono fun V hv => hv.mono fun x hx => by by_contra bad; exact hx (hB bad)

theorem stationary_graph_square_rate {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ∈stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ HeightLowerForLaw b lam μ t ∧ ExactStationaryHeight hb hs h1 μ t ∧
      ∀ᵐ V ∂(μ : Measure PhaseSpace), ∀ᵐ x : ℝ ∂volume,
        Tendsto (fun n : ℕ => -Real.log (graphSquareMass (torusHeight b lam V) x ((b⁻¹)^n)).toReal/n)
          atTop (𝓝 (Real.log b+t*Real.log (b*lam))) := by
  let q := (b*lam)⁻¹
  have b0 := zero_lt_one.trans hb
  have l0 := (inv_pos.mpr b0).trans hs
  have q0 : 0<q := inv_pos.2 (mul_pos b0 l0)
  have q1 : q<1 := (inv_lt_one₀ (mul_pos b0 l0)).2 ((inv_lt_iff_one_lt_mul₀' b0).1 hs)
  obtain ⟨t,tp,t1,law,exactH,returns⟩ := ergodic_phase_return_rate hb hs h1 μ hμ erg
  let F (n : ℕ) (W : PhaseSpace) := -Real.log (phaseReturnMass b lam W (q^n)).toReal/n
  have mf (n : ℕ) : Measurable (F n) := (Real.measurable_log.comp (measurable_phaseReturnMass hb hs h1 _).ennreal_toReal).neg.div_const _
  have visits := ergodic_diagonal_good_times erg F mf (returns q q0 q1)
  refine ⟨t,tp,t1,law,exactH,?_⟩
  filter_upwards [physical_ae_at_inputs μ hμ visits] with V H
  filter_upwards [H] with x times
  obtain ⟨k,kt,gap,rate⟩ := times
  let f := torusHeight b lam V
  have hf := (height_shear hb hs h1 V).2
  let m (n : ℕ) := graphSquareMass f x (b⁻¹^n)
  have pos (n : ℕ) : 0<(m n).toReal := graphSquareMass_pos hf x (pow_pos (inv_pos.2 b0) _)
  have uMono : Monotone (fun n : ℕ => -Real.log (m n).toReal) := by
    intro i j ij
    have rr := pow_le_pow_of_le_one (inv_nonneg.2 b0.le) (inv_lt_one_of_one_lt₀ hb).le ij
    have le : m j≤m i := measure_mono (fun y hy => ⟨hy.1.trans rr,hy.2.trans rr⟩)
    exact neg_le_neg (Real.log_le_log (pos j) (ENNReal.toReal_mono (ENNReal.toReal_pos_iff.1 (pos i)).2.ne le))
  apply interpolate_return_rate kt gap _ uMono
  have H := rate.const_add (Real.log b)
  rw [show -Real.log q=Real.log (b*lam) by simp only [q,Real.log_inv,neg_neg]] at H
  apply H.congr'
  filter_upwards [kt.eventually (eventually_gt_atTop 0)] with j kj
  let n := k j
  let v := (phaseReturnMass b lam (phaseShift^[n] (V+translationOrbit b x)) (q^n)).toReal
  have rr := pow_pos (inv_pos.2 b0) n
  have id : (m n).toReal=b⁻¹^n*v := by
    simp only [m,f,square_mass_at_shift hb hs h1,ENNReal.toReal_mul,ENNReal.toReal_ofReal rr.le,v,q]
  have vp : 0<v := pos_of_mul_pos_right (id ▸ pos n) rr.le
  change Real.log b+ -Real.log v/(n:ℝ)= -Real.log (m n).toReal/(n:ℝ)
  rw [id,Real.log_mul rr.ne' vp.ne',Real.log_pow,Real.log_inv]
  field_simp [show (n:ℝ)≠0 by exact_mod_cast kj.ne']; ring

end Takagi
