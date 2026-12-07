import Takagi.ExternalWindowEntropy

/-! Comparing a realized conditional fine address with projection of the displayed planar cell law. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- Recover an unscaled coordinate from the recorded translated cell
and a normalized point, including endpoints of the closed cube. -/
def cellLift (o : Fin 2 → ℝ) (i : Fin 2 → ℤ) (k : ℕ) (z : ObservationCube 2) (d : Fin 2) :=
  o d+((i d:ℝ)+(z d:ℝ))/(2:ℝ)^k

theorem cellLift_observation (o u : Fin 2 → ℝ) (k : ℕ) :
    cellLift o (translatedCell o u k) k (translatedCellPoint o u k) = u := by
  funext d
  dsimp only [cellLift,translatedCell,translatedCellPoint]
  rw [add_comm (↑⌊_⌋ : ℝ) (Int.fract _),Int.fract_add_floor]
  field_simp

/-- A realized fine address of the external output lies inside a tangent
projection ball in the normalized planar cube. The comparison is uniform
over all slopes within one relative dyadic unit of the derivative and
all other test points, irrespective of how those points are sampled. -/
theorem external_fine_address_in_projection_ball (F : ℝ → ℝ) (u : Fin 2 → ℝ)
    {a : ℝ} (der : HasDerivAt F a (u 0)) (l : ℕ) :
    let γ := ((2:ℝ)^l)⁻¹
    ∀ᶠ k : ℕ in atTop, ∀ (o : Fin 2 → ℝ) (q : ℝ), |q-a| ≤ γ →
      let i := translatedCell o u k
      let v := translatedCellPoint o u k
      ∀ z : ObservationCube 2,
        let w := cellLift o i k z
        scalarAddress (k+l) (w 1+F (w 0))=scalarAddress (k+l) (u 1+F (u 0)) →
        scalarProjection q z ∈ ball (scalarProjection q v) (4*γ) := by
  intro γ
  have gp : 0<γ := by dsimp [γ]; positivity
  have H : Tendsto (fun h => h⁻¹*(F (u 0+h)-F (u 0))) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    simpa only [smul_eq_mul] using der.tendsto_slope_zero
  obtain ⟨d,hd,near⟩ := Metric.tendsto_nhdsWithin_nhds.1 H γ gp
  have diff {h : ℝ} (hh : |h|<d) :
      |(F (u 0+h)-F (u 0))-a*h| ≤ γ*|h| := by
    by_cases hz : h=0
    · simp [hz]
    have lt := near (show h ∈ ({0}ᶜ : Set ℝ) from hz) (by simpa [Real.dist_eq] using hh)
    rw [Real.dist_eq,show h⁻¹*(F (u 0+h)-F (u 0))-a=((F (u 0+h)-F (u 0))-a*h)/h by field_simp; ring,
      abs_div,div_lt_iff₀ (abs_pos.mpr hz)] at lt
    exact lt.le
  have ev := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹)
    (by norm_num : (2:ℝ)⁻¹<1)).eventually_lt_const hd
  filter_upwards [ev] with k hk
  intro o q close i v z w address
  let B := (2:ℝ)^k
  have bp : 0<B := by dsimp [B]; positivity
  have pos : 0<(2:ℝ)^(k+l) := by positivity
  have coords (j : Fin 2) : B*(w j-u j)=(z j:ℝ)-(v j:ℝ) := by
    have e := congrFun (cellLift_observation o u k) j
    change o j+((i j:ℝ)+(v j:ℝ))/B = u j at e
    change B*((o j+((i j:ℝ)+(z j:ℝ))/B)-u j)=_
    rw [←e]; field_simp
  have hor : B*|w 0-u 0| ≤ 1 := by
    rw [←abs_of_pos bp,←abs_mul,coords]
    exact abs_le.2 ⟨by linarith [(z 0).2.1,(v 0).2.2],by linarith [(z 0).2.2,(v 0).2.1]⟩
  have small : |w 0-u 0| < d := by
    have e : |w 0-u 0| ≤ 1/B := (le_div_iff₀ bp).2 (by simpa only [mul_comm] using hor)
    exact e.trans_lt (by simpa [B,one_div,inv_pow] using hk)
  have rem := diff small
  rw [add_sub_cancel] at rem
  have err : |F (w 0)-F (u 0)-q*(w 0-u 0)| ≤ 2*γ*|w 0-u 0| := by
    have eq : F (w 0)-F (u 0)-q*(w 0-u 0)=(F (w 0)-F (u 0)-a*(w 0-u 0))+(a-q)*(w 0-u 0) := by ring
    rw [eq]
    have lag := mul_le_mul_of_nonneg_right close (abs_nonneg (w 0-u 0))
    rw [abs_sub_comm q a] at lag
    exact (abs_add_le ..).trans (by rw [abs_mul]; linarith)
  let ext := (w 1+F (w 0))-(u 1+F (u 0))
  have floor := address
  change ⌊(2:ℝ)^(k+l)*(w 1+F (w 0))⌋=⌊(2:ℝ)^(k+l)*(u 1+F (u 0))⌋ at floor
  have addr (v v' : ℝ) (e : ⌊v⌋=⌊v'⌋) : |v-v'|<1 := by
    have h := Int.floor_le v
    have h' := Int.lt_floor_add_one v
    rw [e] at h h'
    exact abs_lt.2 ⟨by linarith [Int.lt_floor_add_one v'],by linarith [Int.floor_le v']⟩
  have scaled := addr _ _ floor
  rw [←mul_sub,abs_mul,abs_of_pos pos,pow_add] at scaled
  have extSmall : B*|ext| < γ := by
    rw [show γ=1/(2:ℝ)^l by simp [γ,one_div],lt_div_iff₀ (by positivity)]
    change (2:ℝ)^k*|ext| *2^l<1
    dsimp only [ext]; nlinarith only [scaled]
  let dxy := q*((z 0:ℝ)-(v 0:ℝ))+((z 1:ℝ)-(v 1:ℝ))
  have eq : dxy=B*ext-B*(F (w 0)-F (u 0)-q*(w 0-u 0)) := by
    dsimp only [dxy,ext]; rw [←coords,←coords]; ring
  have sep : |dxy|<4*γ := by
    have bound := mul_le_mul_of_nonneg_left err bp.le
    have gain := mul_le_mul_of_nonneg_left hor (show 0≤2*γ by positivity)
    rw [eq]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_pos bp]
    nlinarith only [bound,gain,extSmall,gp]
  have dp : 0<Real.sqrt (1+q^2) := Real.sqrt_pos.2 (by positivity)
  have one : 1≤Real.sqrt (1+q^2) := by nlinarith [Real.sq_sqrt (show 0≤1+q^2 by positivity),sq_nonneg q]
  change dist (scalarProjection q z) (scalarProjection q v)<4*γ
  rw [Real.dist_eq,scalarProjection,scalarProjection,←sub_div,abs_div,abs_of_pos dp,div_lt_iff₀ dp]
  have rearr : q*(z 0:ℝ)+(z 1:ℝ)-(q*(v 0:ℝ)+(v 1:ℝ))=dxy := by dsimp [dxy]; ring
  rw [rearr]
  exact sep.trans_le (le_mul_of_one_le_right (by positivity) one)

/-- For the actual prefix- and cell-conditioned law, almost every sample
eventually satisfies a fine-atom mass bound at the realized center.
All choices of prefix index work at the same scales. -/
theorem conditional_external_atom_projection {Ω S W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] {s : Ω → S} {u o : Ω → Fin 2 → ℝ}
    (ms : Measurable s) (mu : Measurable u) (mo : Measurable o)
    (w : ℕ → Ω → W) (mw : ∀ n, Measurable (w n)) {F : S × ℝ → ℝ} (mF : Measurable F)
    {A : Ω → ℝ} (der : ∀ᵐ x ∂P, HasDerivAt (fun h => F (s x,h)) (A x) (u x 0)) (l : ℕ) :
    let γ := ((2:ℝ)^l)⁻¹
    let Y x := u x 1+F (s x,u x 0)
    let j k x := scalarAddress (k+l) (Y x)
    let data n k x := (((s x,o x),translatedCell (o x) (u x) k),w n x)
    let v k x := translatedCellPoint (o x) (u x) k
    ∀ᵐ x ∂P, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ q : ℝ, |q-A x| ≤ γ →
      let pair := conditionalWindowPair P (data n k) (v k) x
      (condDistrib (j k) (data n k) P (data n k x)) {j k x} ≤
        (projectionKernel (q,pair.1)) (ball (scalarProjection q pair.2) (4*γ)) := by
  intro γ Y j data v
  let D := ((S × (Fin 2 → ℝ)) × (Fin 2 → ℤ)) × W
  let obs (k : ℕ) (p : D × ObservationCube 2) :=
    let lifted := cellLift p.1.1.1.2 p.1.1.2 k p.2
    scalarAddress (k+l) (lifted 1+F (p.1.1.1.1,lifted 0))
  have mm (k : ℕ) : Measurable (obs k) := by
    have coord (d : Fin 2) : Measurable (fun p : D × ObservationCube 2 =>
        cellLift p.1.1.1.2 p.1.1.2 k p.2 d) := by
      have mi : Measurable (fun p : D × ObservationCube 2 => (p.1.1.2 d : ℝ)) :=
        (measurable_of_countable (f := (Int.cast : ℤ → ℝ))).comp ((measurable_pi_apply d).comp measurable_fst.fst.snd)
      have mz : Measurable (fun p : D × ObservationCube 2 => (p.2 d : ℝ)) :=
        measurable_subtype_coe.comp ((measurable_pi_apply d).comp measurable_snd)
      exact ((measurable_pi_apply d).comp measurable_fst.fst.fst.snd).add ((mi.add mz).div_const _)
    exact (measurable_scalarAddress _).comp ((coord 1).add (mF.comp (measurable_fst.fst.fst.fst.prodMk (coord 0))))
  have md n k : Measurable (data n k) := ((ms.prodMk mo).prodMk (translated_cell_measurable mo mu k).1).prodMk (mw n)
  have mv k : Measurable (v k) := (translated_cell_measurable mo mu k).2
  have my : Measurable Y := ((measurable_pi_apply 1).comp mu).add (mF.comp (ms.prodMk ((measurable_pi_apply 0).comp mu)))
  let C n k := condDistrib (v k) (data n k) P
  have cond (k n : ℕ) : ∀ᵐ x ∂P, condDistrib (j k) (data n k) P (data n k x) =
      (C n k (data n k x)).map (fun z => obs k (data n k x,z)) := by
    have eq (x : Ω) : obs k (data n k x,v k x)=j k x := by
      dsimp only [obs,data,v,j,Y]; rw [cellLift_observation]
    have joint := observableKernel_joint P (P.map (data n k)) (C n k) (data n k) (v k) (md n k) (mv k)
      (compProd_map_condDistrib (mv k).aemeasurable).symm (obs k) (mm k)
    simp only [eq] at joint
    exact (ae_of_ae_map (md n k).aemeasurable
      (condDistrib_ae_eq_of_measure_eq_compProd (md n k) ((measurable_scalarAddress _).comp my)
        (observableKernel (C n k) (obs k) (mm k)) joint)).mono fun x h => h.symm
  have allK : ∀ᵐ x ∂P, ∀ k n, condDistrib (j k) (data n k) P (data n k x) =
      (C n k (data n k x)).map (fun z => obs k (data n k x,z)) :=
    ae_all_iff.2 fun k => ae_all_iff.2 (cond k)
  filter_upwards [der,allK] with x df hc
  filter_upwards [external_fine_address_in_projection_ball (fun h => F (s x,h)) (u x) df l] with k geom
  intro n q close pair
  have hs : Measurable (scalarProjection q) := measurable_scalarProjection.comp (measurable_const.prodMk measurable_id)
  have mob : Measurable (fun z => obs k (data n k x,z)) := (mm k).comp measurable_prodMk_left
  rw [hc k n,Measure.map_apply mob (measurableSet_singleton _)]
  change _ ≤ (Measure.map (scalarProjection q) (C n k (data n k x))) _
  rw [Measure.map_apply hs measurableSet_ball]
  exact measure_mono (fun z hz => geom (o x) q close z hz)

end Takagi
