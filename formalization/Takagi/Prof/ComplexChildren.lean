import Takagi.Prof.PLBasic
import Takagi.ComplexChildren
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.KinkPlacement
import Takagi.ComplexPlane
import Takagi.Prof.ComplexPlacement
import Takagi.Prof.ComplexRescaling

/-! Compactness gives four child discs that work for every phase and
escape every affine plane. The intercept and normal are normalized
together in the maximum norm, making their parameter space compact. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter
open scoped Topology

private abbrev Cube := ℕ → Icc (0:ℝ) 1
private abbrev Vertices := Fin 4 → ℂ
private abbrev PhaseVertices := Cube × (Vertices × ℝ)
private abbrev Coeffs := Fin 4 → ℝ
private abbrev PlaneSphere := Metric.sphere (0:Coeffs) 1

private def goodFour (f : ℂ → ℝ) (x : ℂ) (r e : ℝ) (p : Vertices) : Prop :=
  (∀ i, p i ∈ Metric.ball x r) ∧ (∀ i j, i ≠ j → e < |f (p i)-f (p j)|) ∧
  ∀ l : PlaneSphere, ∃ i, e < |complexPlaneValue l.1 (p i) (f (p i))|

private lemma lower_good {f x r a b p} (ab : a≤b) (h : goodFour f x r b p) :
    goodFour f x r a p :=
  ⟨h.1,fun i j ne => ab.trans_lt (h.2.1 i j ne),fun l =>
    (h.2.2 l).imp (fun _ test => ab.trans_lt test)⟩

set_option maxHeartbeats 600000 in
private lemma around_phase {c : ℂ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) {q : ℝ} (hq : 0<q) (h1 : q<1)
    (x : ℂ) {r : ℝ} (hr : 0<r) (u : Cube) :
    ∃ V ∈ 𝓝 u, ∃ p : Vertices, ∃ e>0, ∀ s ∈ V, ∀ z ∈ Metric.ball p e,
      goodFour (complexSlopeSeries c q (fun i => (s i:ℝ))) x r e z := by
  let B (s : Cube) := complexSlopeSeries c q (fun i => (s i:ℝ))
  obtain ⟨p,hp,inj,det⟩ := complexSlopeSeries_tetrahedron nz hc irr hq h1 (fun i => (u i:ℝ)) x hr
  let y : PhaseVertices := (u,p,0)
  let F (t : PlaneSphere × PhaseVertices) (i : Fin 4) := B t.2.1 (t.2.2.1 i)
  let test : Set (PlaneSphere × PhaseVertices) := {t |
    (∀ i, t.2.2.1 i ∈ Metric.ball x r) ∧
    (∀ i j, i≠j → t.2.2.2 < |F t i-F t j|) ∧
    ∃ i, t.2.2.2 < |complexPlaneValue t.1.val (t.2.2.1 i) (F t i)|}
  have localTest (l : PlaneSphere) : test ∈ 𝓝 (l,y) := by
    have point (i : Fin 4) : Continuous (fun t : PlaneSphere × PhaseVertices => t.2.2.1 i) := by fun_prop
    have height (i : Fin 4) : ContinuousAt (fun t => F t i) (l,y) := by
      exact complexSlopeSeries_continuousAt_family c hq.le h1
        (fun (t : PlaneSphere × PhaseVertices) j => (t.2.1 j : ℝ)) (fun t => t.2.2.1 i) (l,y)
        (fun _ => by fun_prop) (point i).continuousAt (hp i).2.1
    have level : ContinuousAt (fun t : PlaneSphere × PhaseVertices => t.2.2.2) (l,y) := by fun_prop
    have win : ∀ᶠ t : PlaneSphere × PhaseVertices in 𝓝 (l,y), ∀ i : Fin 4,
        t.2.2.1 i ∈ Metric.ball x r := by
      apply eventually_all.2
      intro i
      exact (point i).continuousAt (Metric.isOpen_ball.mem_nhds (hp i).1)
    have gaps : ∀ᶠ t : PlaneSphere × PhaseVertices in 𝓝 (l,y), ∀ i j : Fin 4,
        i≠j → t.2.2.2 < |F t i-F t j| := by
      apply eventually_all.2; intro i; apply eventually_all.2; intro j
      by_cases eq : i=j
      · exact Eventually.of_forall (fun _ ne => (ne eq).elim)
      · have pos : 0 < |B u (p i)-B u (p j)| := abs_pos.mpr (sub_ne_zero.mpr (inj.ne eq))
        exact (level.eventually_lt ((height i).sub (height j)).abs pos).mono (fun _ ht _ => ht)
    obtain ⟨i,miss⟩ : ∃ i, complexPlaneValue l.val (p i) (B u (p i)) ≠ 0 := by
      by_contra! onPlane
      have diff : p 1 ≠ p 0 := fun eq => (by decide : (1:Fin 4) ≠ 0) (inj (congrArg (B u) eq))
      obtain ⟨a,b,d,e⟩ := slopeTetrahedron_spans (B u) p diff det onPlane
      have zero : l.val=0 := by funext j; fin_cases j <;> assumption
      have unit := mem_sphere_zero_iff_norm.1 l.property
      rw [zero,norm_zero] at unit; norm_num at unit
    have value : ContinuousAt (fun t : PlaneSphere × PhaseVertices => complexPlaneValue t.1.val (t.2.2.1 i) (F t i)) (l,y) := by
      have coeff (j : Fin 4) : ContinuousAt (fun t : PlaneSphere × PhaseVertices => t.1.val j) (l,y) :=
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      have z := (point i).continuousAt (x := (l,y))
      exact (((coeff 0).mul (Complex.continuous_re.continuousAt.comp z)).add
        ((coeff 1).mul (Complex.continuous_im.continuousAt.comp z))).add
        ((coeff 2).mul (height i)) |>.add (coeff 3)
    have far := level.eventually_lt value.abs (abs_pos.mpr miss)
    filter_upwards [win,gaps,far] with t w g f
    exact ⟨w,g,i,f⟩
  have tube := (isCompact_univ : IsCompact (univ : Set PlaneSphere)).mem_nhdsSet_prod_of_forall
    (l := 𝓝 y) (s := test) (fun l _ => by rw [←nhds_prod_eq]; exact localTest l)
  obtain ⟨S,hS,W,hW,rect⟩ := Filter.mem_prod_iff.1 tube
  obtain ⟨V,hV,D,hD,inside⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨P,hP,T,hT,inner⟩ := mem_nhds_prod_iff.1 hD
  obtain ⟨a,ha,pa⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨d,hd,td⟩ := Metric.mem_nhds_iff.mp hT
  let e := min a (d/2)
  have he : 0<e := lt_min ha (by positivity)
  have ed : e ∈ T := td (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos he] using
    (show e<d from (min_le_right ..).trans_lt (by linarith)))
  refine ⟨V,hV,p,e,he,?_⟩
  intro s hs z hz
  have insideW := inside (show (s,z,e) ∈ V ×ˢ D from
    ⟨hs,inner ⟨pa (Metric.ball_subset_ball (min_le_left ..) hz),ed⟩⟩)
  have all (l : PlaneSphere) : (l,s,z,e) ∈ test := rect ⟨subset_of_mem_nhdsSet hS (mem_univ l),insideW⟩
  let l0 : PlaneSphere := ⟨fun _ => 1,by simp [mem_sphere_zero_iff_norm,pi_norm_const]⟩
  exact ⟨(all l0).1,(all l0).2.1,fun l => (all l).2.2⟩

private lemma complexSlope_fract (c : ℂ) (q : ℝ) (U : ℕ → ℝ) :
    complexSlopeSeries c q (fun i => Int.fract (U i))=complexSlopeSeries c q U := by
  funext z; apply tsum_congr; intro i
  have H := tentSlope_add_int (Int.fract (U i)+(z/c^i).re) ⌊U i⌋
  have E : Int.fract (U i)+(z/c^i).re+⌊U i⌋ = U i+(z/c^i).re := by linarith [Int.fract_add_floor (U i)]
  rw [E] at H; simp [H]

private lemma compact_four {c : ℂ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) {q : ℝ} (hq : 0<q) (h1 : q<1)
    (x : ℂ) {r : ℝ} (hr : 0<r) :
    ∃ e>0, ∀ U : ℕ → ℝ, ∃ p : Vertices, ∀ z ∈ Metric.ball p e, goodFour (complexSlopeSeries c q U) x r e z := by
  classical
  choose V hV p e he rect using around_phase nz hc irr hq h1 x hr
  obtain ⟨S,cover⟩ := finite_cover_nhds hV
  have contained (u : Cube) : ∃ v ∈ S, u ∈ V v := by
    obtain ⟨v,hv,uv⟩ := mem_iUnion₂.mp (cover.symm ▸ (mem_univ u))
    exact ⟨v,hv,uv⟩
  obtain ⟨v,hv,_⟩ := contained (fun _ => ⟨0,by norm_num⟩)
  let δ := S.inf' ⟨v,hv⟩ e
  refine ⟨δ,(Finset.lt_inf'_iff _).2 (fun s _ => he s),?_⟩
  intro U
  let u : Cube := fun i => ⟨Int.fract (U i),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨t,ht,ut⟩ := contained u
  have le : δ ≤ e t := Finset.inf'_le _ ht
  refine ⟨p t,?_⟩
  intro z hz
  have H := rect t u ut z (Metric.ball_subset_ball le hz)
  change goodFour (complexSlopeSeries c q (fun i => Int.fract (U i))) x r (e t) z at H
  rw [complexSlope_fract] at H
  exact lower_good le H

/-- Four entire child regions have separated heights. For each affine plane
with normalized coefficient vector, at least one full region escapes a strip
of uniform positive width. All phases have the same widths and radii. -/
theorem complexSlopeSeries_plane_escape {c : ℂ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) {q : ℝ} (hq : 0<q) (h1 : q<1)
    (x : ℂ) {r : ℝ} (hr : 0<r) :
    ∃ e>0, ∀ U : ℕ → ℝ, ∃ p : Fin 4 → ℂ,
      (∀ i, Metric.ball (p i) e ⊆ Metric.ball x r) ∧
      (∀ i j, i≠j → ∀ a ∈ Metric.ball (p i) e, ∀ b ∈ Metric.ball (p j) e,
        e < |complexSlopeSeries c q U a-complexSlopeSeries c q U b|) ∧
      ∀ l : Fin 4 → ℝ, ‖l‖=1 → ∃ i, ∀ z ∈ Metric.ball (p i) e,
        e < |complexPlaneValue l z (complexSlopeSeries c q U z)| := by
  classical
  obtain ⟨e,he,test⟩ := compact_four nz hc irr hq h1 x hr
  refine ⟨e,he,?_⟩
  intro U
  obtain ⟨p,H⟩ := test U
  refine ⟨p,?_,?_,?_⟩
  · intro i z hz
    let a := Function.update p i z
    have ball : a ∈ Metric.ball p e := (dist_pi_lt_iff he).2 (fun j => by
      by_cases d : j=i <;> simp [a,d,hz,Metric.mem_ball.mp hz,he])
    simpa [a] using (H a ball).1 i
  · intro i j ne a ha b hb
    let z := Function.update (Function.update p i a) j b
    have ball : z ∈ Metric.ball p e := (dist_pi_lt_iff he).2 (fun t => by
      by_cases tj : t=j <;> by_cases ti : t=i <;> simp_all [z,Metric.mem_ball])
    simpa [z,ne] using (H z ball).2.1 i j ne
  · intro l unit
    by_contra! bad
    choose z hz near using bad
    obtain ⟨i,far⟩ := (H z ((dist_pi_lt_iff he).2 hz)).2.2 ⟨l,mem_sphere_zero_iff_norm.2 unit⟩
    exact (not_le_of_gt far) (near i)

/-- A common block depth works for all phases. The strip bound is homogeneous
in all affine coefficients and therefore accommodates arbitrary offsets. -/
theorem complex_direction_children {c : ℂ} (nz : c≠0) (hc : ‖c‖<1)
    (irr : ∀ n : ℕ, 0<n → ∀ r : ℚ, c^n ≠ (r:ℂ)) {q : ℝ} (hq : 0<q) (h1 : q<1) :
    ∃ κ>0, (∀ e>0, ∀ᶠ n : ℕ in atTop, ∀ (U : ℕ → ℝ) (x : ℂ), ∃ y : ℂ,
      Metric.closedBall y (κ*‖c‖^n) ⊆ Metric.ball x e ∧
      ∀ i<n, Disjoint (Metric.closedBall y (κ*‖c‖^n)) (complexKinkLevel c (U i) i)) ∧
    ∃ δ>0, ∀ᶠ n : ℕ in atTop, ∀ U : ℕ → ℝ, ∃ d : Fin 4 → ℂ,
      let I := fun j => Metric.closedBall (d j) (κ*‖c‖^n)
      (∀ j, I j ⊆ Metric.ball 0 κ ∧ ∀ i<n, Disjoint (I j) (complexKinkLevel c (U i) i)) ∧
      (∀ i j, i≠j → ∀ a ∈ I i, ∀ b ∈ I j,
        δ < |complexSlopeSeries c q U a-complexSlopeSeries c q U b|) ∧
      ∀ l : Fin 4 → ℝ, l≠0 → ∃ j, ∀ z ∈ I j,
        δ*‖l‖ < |complexPlaneValue l z (complexSlopeSeries c q U z)| := by
  classical
  obtain ⟨κ,hκ,place⟩ := complex_kink_free_placement nz hc
  obtain ⟨e,he,test⟩ := complexSlopeSeries_plane_escape nz hc irr hq h1 0 hκ
  refine ⟨κ,hκ,place,e,he,?_⟩
  filter_upwards [place e he] with n deep
  intro U
  obtain ⟨p,fit,gap,escape⟩ := test U
  choose d inc clear using fun j : Fin 4 => deep U (p j)
  refine ⟨d,fun j => ⟨(inc j).trans (fit j),clear j⟩,
    fun i j ne a ha b hb => gap i j ne a (inc i ha) b (inc j hb),?_⟩
  intro l ne
  let m := ‖l‖⁻¹ • l
  have pos := norm_pos_iff.mpr ne
  have norm : ‖m‖=1 := by simp [m,norm_smul,Real.norm_of_nonneg pos.le,pos.ne']
  obtain ⟨j,miss⟩ := escape m norm
  refine ⟨j,?_⟩
  intro z hz
  have H := miss z (inc j hz)
  let v := complexSlopeSeries c q U z
  have id : complexPlaneValue m z v=‖l‖⁻¹*complexPlaneValue l z v := by
    simp [m,complexPlaneValue,Pi.smul_apply,smul_eq_mul]; ring
  change e < |complexPlaneValue m z v| at H
  rw [id,abs_mul,abs_of_pos (inv_pos.mpr pos)] at H
  exact (lt_div_iff₀ pos).mp (by simpa [div_eq_inv_mul] using H)

end Takagi.Prof