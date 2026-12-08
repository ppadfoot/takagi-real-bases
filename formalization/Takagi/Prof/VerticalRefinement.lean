import Takagi.Prof.PLBasic
import Takagi.VerticalRefinement
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.HeightBranch
import Takagi.Prof.IntervalTrajectory
import Takagi.Prof.FiniteBranchWord
import Takagi.Prof.WordSampling
import Takagi.Prof.WordDisintegration
import Takagi.Prof.PastWindow
import Takagi.Prof.PastWindowMass
import Takagi.Prof.FiniteStateLaw
import Takagi.Prof.FullPastLaw
import Takagi.Prof.PastEndpoints
import Takagi.Prof.ParentSampling
import Takagi.Prof.LabelledSampling
import Takagi.Prof.HeightEntropy
import Takagi.Prof.StationaryCoding
import Takagi.Prof.Oscillation
import Takagi.Prof.TransferWindows
import Takagi.Prof.Bounds
import Takagi.Prof.Measure
import Takagi.Prof.MeasureUpper
import Takagi.Prof.MassDistribution
import Takagi.Prof.StripMass
import Takagi.Prof.WitnessGrid
import Takagi.Prof.DyadicTransfer
import Takagi.Prof.WindowSquare
import Takagi.Prof.StationaryWindows
import Takagi.Prof.TransferExhaustion
import Takagi.Prof.BallTransfer
import Takagi.Prof.TransferDensity
import Takagi.Prof.SharpTransfer
import Takagi.Prof.HeightPower
import Takagi.Prof.IntervalHeightBound
import Takagi.Prof.TrajectoryEntropy
import Takagi.Prof.PrefixGraphLaw
import Takagi.Prof.HeightWindowSampling
import Takagi.Prof.PhaseHeightDimension
import Takagi.Prof.HeightGridEntropy
import Takagi.Prof.HorizontalGridEntropy
import Takagi.Prof.PrefixEntropyWindow
import Takagi.Prof.RandomPrefixInformation
import Takagi.Prof.PlanarEntropyWindow

/-! Probability estimates for the auxiliary prefix whose height is on
the coarse dyadic scale. Both cell informations use the same prefix. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

private theorem height_mesh {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (k : ℕ) :
    let N := heightPrefixDepth lam k
    let h := ((2:ℝ)⁻¹)^k/lam^N
    lam ≤ h ∧ h ≤ 1 ∧ (((2:ℝ)⁻¹)^k*b^N)⁻¹ ≤ lam⁻¹ := by
  intro N h
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  have big : 1<lam⁻¹ := (one_lt_inv₀ lp).2 h1
  have H := matched_grid_meshes (b := lam⁻¹) (lam := 1) big (by simpa using h1) k
  have top : h≤1 := by simpa only [h,N,heightPrefixDepth,inv_pow,div_eq_mul_inv] using H.2.2
  have invh : h⁻¹≤lam⁻¹ := by simpa only [h,N,heightPrefixDepth,inv_pow,div_eq_mul_inv] using H.1
  have hp : 0<h := div_pos (by positivity) (pow_pos lp _)
  have small : lam≤h := (inv_le_inv₀ hp lp).1 invh
  have cmp : lam⁻¹≤b := by simpa using (inv_le_inv₀ lp (inv_pos.mpr bp)).2 hs.le
  have mesh : h ≤ ((2:ℝ)⁻¹)^k*b^N := by
    change ((2:ℝ)⁻¹)^k/lam^N ≤ _
    rw [div_eq_mul_inv,←inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr lp).le cmp _) (by positivity)
  exact ⟨small,top,((inv_le_inv₀ (hp.trans_le mesh) hp).2 mesh).trans invh⟩

/-- At the vertical matching scale the cost of the realised coarse cell
is bounded uniformly in its depth and in the grid translation. -/
theorem height_prefix_coarse_entropy {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    ∃ C : ℝ, ∀ (μ : ProbabilityMeasure PhaseSpace) (k : ℕ) (a c : ℝ),
      prefixGridEntropy b lam μ (heightPrefixDepth lam k) a c (((2:ℝ)⁻¹)^k) ≤ C := by
  obtain ⟨B,hB⟩ := terminal_height_entropy_bound hb hs h1
  refine ⟨-Real.log lam+B+lam⁻¹+2,?_⟩
  intro μ k a c
  let N := heightPrefixDepth lam k
  have lp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
  have mesh := height_mesh hb hs h1 k
  have md := measurable_prefix_grid_origins hb hs h1 N a c
  rw [prefix_grid_entropy_recenter hb hs h1 μ N a c (by positivity)]
  have cost := (terminal_graph_entropy_cost hb hs h1 μ N md.1 md.2
    (r := ((2:ℝ)⁻¹)^k*b^N) (h := ((2:ℝ)⁻¹)^k/lam^N)
    (mul_pos (by positivity) (pow_pos (zero_lt_one.trans hb) _)) (div_pos (by positivity) (pow_pos lp _)) mesh.2.1).2
  have vert := hB μ N md.2 (div_pos (by positivity : 0<((2:ℝ)⁻¹)^k) (pow_pos lp _)) mesh.2.1
  have logh := Real.log_le_log lp mesh.1
  dsimp only at mesh cost vert logh ⊢
  linarith only [cost,vert,mesh.2.2,logh]

def shiftedPlanarPoint (b lam : ℝ) (p : ShiftedPlanarSource) := planarSample b lam p.1-planarGridOrigin p.2

private theorem mshift {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    Measurable (shiftedPlanarPoint b lam) :=
  ((measurable_planarSample hb hs h1).comp measurable_fst).sub (measurable_planarGridOrigin.comp measurable_snd)

def heightPrefixInformation (b lam : ℝ) (μ : ProbabilityMeasure PhaseSpace) (k j : ℕ) :=
  prefixCellInformation ((intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2))
    (planarPrefixRecord b (heightPrefixDepth lam k)) 0 (shiftedPlanarPoint b lam) j

private theorem fine_cell_ball {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (k l : ℕ) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let N := heightPrefixDepth lam k
    let nu (p : ShiftedPlanarSource) := parentHeightKernel hb hs h1 (parentObservation b N p.1)
    let y (p : ShiftedPlanarSource) := torusHeight b lam (timePhase b N p.1) (timeInput N p.1)
    ∀ᵐ p ∂P, -Real.log ((nu p).real (ball (y p) (((2:ℝ)⁻¹)^l))) ≤ heightPrefixInformation b lam μ k (k+l) p := by
  intro P N nu y
  let v := shiftedPlanarPoint b lam
  let data := planarPrefixRecord b N
  let address (w : Fin 2 → ℝ) := translatedCell 0 w (k+l)
  have mf : Measurable address := (translated_cell_measurable (a := fun _ : Fin 2 → ℝ => 0) (u := id) measurable_const measurable_id _).1
  have law := random_grid_prefix_condDistrib hb hs h1 μ hμ N
  have pos := normalized_prefix_cell_law P (measurable_planarPrefixRecord b N) (mshift hb hs h1) 0 (k+l)
  filter_upwards [law,pos] with p eq hit
  let s := prefixGraphState b N p.1
  let F (u : ℝ) := prefixGraphPoint b lam N (s,u)
  let T (q : ℝ × ℝ) := planarCoordinates q-planarGridOrigin p.2
  let height := torusHeight b lam (timePhase b N p.1)
  have mF : Measurable F := (measurable_prefixGraphPoint hb hs h1 N).comp measurable_prodMk_left
  have mT : Measurable T := measurable_planarCoordinates.sub measurable_const
  have mh : Measurable height := measurable_fixed_height hb hs h1 _
  let D := address ⁻¹' {address (v p)}
  have md : MeasurableSet D := mf (measurableSet_singleton _)
  let η := condDistrib v data P (data p)
  have meq : η D = (parentKernel s.1) ((fun x => T (F x)) ⁻¹' D) := by
    change η = (prefixGraphMeasure b lam N s).map T at eq
    change η D = _
    rw [eq,Measure.map_apply mT md]
    exact Measure.map_apply mF (mT md)
  have yp : sampledHeight b lam p.1 = (F (timeInput N p.1)).2 := by
    change torusHeight b lam (timePhase b 0 p.1) (timeInput 0 p.1) = _
    rw [prefix_input_pullback (zero_lt_one.trans hb).ne' N p.1]
    exact prefix_height_pullback hb hs h1 N p.1 _
  have incl : (fun x => T (F x)) ⁻¹' D ⊆ height ⁻¹' ball (y p) (((2:ℝ)⁻¹)^l) := by
    intro x hx
    have e := congrFun (show address (T (F x))=address (v p) from hx) 1
    change ⌊(2:ℝ)^(k+l)*(((F x).2-planarGridOrigin p.2 1)-0)⌋ =
      ⌊(2:ℝ)^(k+l)*((sampledHeight b lam p.1-planarGridOrigin p.2 1)-0)⌋ at e
    rw [yp] at e
    let u := timeInput N p.1
    let B := (2:ℝ)^(k+l)
    have gap {m n : ℝ} (h : ⌊m⌋=⌊n⌋) : |m-n|<1 := by
      have a := Int.floor_le m; have aa := Int.lt_floor_add_one m
      have b := Int.floor_le n; have bb := Int.lt_floor_add_one n
      rw [h] at a aa
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have g := gap e
    have lp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
    have Bp : 0<B := by positivity
    have alg : B*(((F x).2-planarGridOrigin p.2 1)-0)-B*(((F u).2-planarGridOrigin p.2 1)-0) =
        (B*lam^N)*(height x-height u) := by dsimp [F,prefixGraphPoint,height,s,prefixGraphState,parentObservation]; ring
    change |B*_-B*_| < 1 at g
    rw [alg,abs_mul,abs_of_pos (mul_pos Bp (pow_pos lp _))] at g
    have tiny : |height x-height u| < (B*lam^N)⁻¹ := by
      rw [←one_div]; exact (lt_div_iff₀ (mul_pos Bp (pow_pos lp _))).2 (by linarith only [g,mul_comm (B*lam^N) |height x-height u|])
    have mag : (B*lam^N)⁻¹ ≤ ((2:ℝ)⁻¹)^l := by
      have a := (height_mesh hb hs h1 k).2.1
      calc
        _ = (((2:ℝ)⁻¹)^k/lam^N)*((2:ℝ)⁻¹)^l := by simp [B,pow_add,div_eq_mul_inv,inv_pow]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) a
    exact show dist (height x) (height u) < _ from (Real.dist_eq _ _).symm ▸ tiny.trans_le mag
  have bm : η D ≤ nu p (ball (y p) (((2:ℝ)⁻¹)^l)) := by
    rw [meq]
    change _ ≤ (parentKernel s.1).map height _
    rw [Measure.map_apply mh measurableSet_ball]
    exact measure_mono incl
  have nz : η D ≠ 0 := hit.1
  exact neg_le_neg (Real.log_le_log (ENNReal.toReal_pos nz (measure_ne_top _ _)) (ENNReal.toReal_mono (measure_ne_top _ _) bm))


private theorem input_at_iterate (N : ℕ) (j : ℤ) (x : IntervalSource) :
    timeInput j (intervalShift^[N] x) = timeInput (j+N) x := by
  induction N generalizing j with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    change timeInput (j+1) (intervalShift^[N] x) = _
    rw [ih]; congr 1; omega

/-- At the vertical matching prefix, the deficit of the actual descendant
information below the height dimension tends to zero in mean. The bound
is uniform over all coarse depths, including a changing depth at each
block length. -/
theorem height_refined_descendant_deficit {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let I := heightPrefixInformation b lam μ
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real
        (ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ k : ℕ,
        (∫ p, max 0 (t-(I k (k+l) p-I k k p)/((l:ℝ)*Real.log 2)) ∂P) ≤ ε := by
  intro P₀ P I
  obtain ⟨_,t,_,tp,t1,_,_,_,rate⟩ := ergodic_phase_height_entropy hb hs h1 μ hμ erg
  refine ⟨t,tp,t1,rate,?_⟩
  let r (l : ℕ) := ((2:ℝ)⁻¹)^l
  let L (l : ℕ) := (l:ℝ)*Real.log 2
  let nu := parentHeightKernel hb hs h1
  let Z (l : ℕ) (z : IntervalSource) := clippedBallInfo (nu (parentObservation b 0 z)) (r l) (sampledHeight b lam z)/L l
  let D (l : ℕ) (z : IntervalSource) := max 0 (t-Z l z)
  have lnpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL l : - Real.log (r l) = L l := by simp [r,L,Real.log_pow,Real.log_inv]
  have lp l : 0<r l := pow_pos (by norm_num) _
  have ru l : r l≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have tiny : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),Eventually.of_forall lp⟩
  have mz := (measurable_parentObservation b 0).prodMk (measurable_sampledHeight hb hs h1)
  have mZ l : Measurable (Z l) := by
    let K : Kernel (ParentObservation × ℝ) ℝ := nu.comap Prod.fst measurable_fst
    have B : MeasurableSet {v : (ParentObservation × ℝ) × ℝ | dist v.2 v.1.2 < r l} :=
      measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
    have mass : Measurable (fun p : ParentObservation × ℝ => nu p.1 (ball p.2 (r l))) :=
      Kernel.measurable_kernel_prodMk_left (κ := K) B
    exact (measurable_const.min (Real.measurable_log.comp (mass.comp mz).ennreal_toReal).neg).div_const _
  have mD l : Measurable (D l) := measurable_const.max (measurable_const.sub (mZ l))
  have Zpos l z : 0 ≤ Z l z := div_nonneg ((clippedBallInfo_bounds _ (lp l) (ru l) _).1)
    (mul_nonneg (Nat.cast_nonneg _) lnpos.le)
  have cap l z : ‖D l z‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (by linarith [Zpos l z])
  have dlim : ∀ᵐ z ∂P₀, Tendsto (fun l => D l z) atTop (𝓝 0) := by
    filter_upwards [rate] with z hz
    have q := (tendsto_const_nhds (x := (1:ℝ))).min (hz.comp tiny)
    rw [min_eq_right t1] at q
    have zl : Tendsto (fun l => Z l z) atTop (𝓝 t) := by
      apply q.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with l hl
      have pos : 0<L l := mul_pos (by exact_mod_cast hl) lnpos
      change min 1 (_/Real.log (r l)) = min (-Real.log (r l)) _/L l
      rw [hL,←min_div_div_right pos.le,div_self pos.ne',←hL,neg_div_neg_eq]; rfl
    simpa [D] using (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := t)).sub zl)
  have ed := tendsto_integral_of_dominated_convergence (μ := P₀) (fun _ => (1:ℝ))
    (fun l => (mD l).aestronglyMeasurable) (integrable_const _) (fun l => Eventually.of_forall (cap l)) dlim
  simp only [integral_zero] at ed
  obtain ⟨C,cost⟩ := height_prefix_coarse_entropy hb hs h1
  have large : Tendsto L atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const lnpos
  have bound := ed.add (large.const_div_atTop C)
  rw [zero_add] at bound
  intro ε hp
  filter_upwards [bound.eventually_lt_const hp,eventually_gt_atTop (0:ℕ)] with l good hl
  intro k
  let N := heightPrefixDepth lam k
  let T (p : ShiftedPlanarSource) := intervalShift^[N] p.1
  have pr : MeasurePreserving T P P₀ :=
    ((intervalShift_ergodic erg).toMeasurePreserving.iterate N).comp
      ⟨measurable_fst,by simp [P,P₀,Measure.map_fst_prod]⟩
  have Ly : 0<L l := mul_pos (by exact_mod_cast hl) lnpos
  have iy (p : ShiftedPlanarSource) : sampledHeight b lam (T p) =
      torusHeight b lam (timePhase b N p.1) (timeInput N p.1) := by
    have par := congrArg (fun s : ParentObservation => s.1.1) (parent_at_iterate b N 0 p.1)
    change torusHeight b lam (timePhase b 0 (T p)) (timeInput 0 (T p)) = _
    rw [show timePhase b 0 (T p)=timePhase b N p.1 by simpa [T] using par]
    simp [T,input_at_iterate]
  have low : ∀ᵐ p ∂P, Z l (T p) ≤ I k (k+l) p /L l := by
    filter_upwards [fine_cell_ball hb hs h1 μ hμ k l] with p hf
    apply div_le_div_of_nonneg_right _ Ly.le
    change min _ _ ≤ _
    apply (min_le_right _ _).trans
    change -Real.log ((nu (parentObservation b 0 (T p))).real (ball (sampledHeight b lam (T p)) (r l))) ≤ _
    rw [iy,show parentObservation b 0 (T p)=parentObservation b N p.1 by simpa [T] using parent_at_iterate b N 0 p.1]
    exact hf
  have ii j := random_grid_prefix_information hb hs h1 μ hμ N j
  have iI j : Integrable (I k j) P := (ii j).1
  have coarse : (∫ p, I k k p ∂P) ≤ C := by
    rw [show (∫ p, I k k p ∂P)=_ from (ii k).2.2]
    exact (integral_mono (ii k).2.1 (integrable_const C) (fun _ => cost μ k _ _)).trans_eq (by simp)
  have nn (p : ShiftedPlanarSource) : 0 ≤ I k k p := neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) (prob_le_one (μ := condDistrib _ _ P _))))
  have iD : Integrable (D l ∘ T) P := (pr.integrable_comp (mD l).aestronglyMeasurable).2
    ((integrable_const (1:ℝ)).mono' (mD l).aestronglyMeasurable (Eventually.of_forall (cap l)))
  have it : Integrable (fun p => max 0 (t-(I k (k+l) p-I k k p)/L l)) P := by
    simpa only [max_comm,Pi.sub_apply] using ((integrable_const t).sub (((iI (k+l)).sub (iI k)).div_const (L l))).pos_part
  have cmp := integral_mono_ae it
    (iD.add ((iI k).div_const (L l))) (low.mono fun p h => show max 0 (t-(I k (k+l) p-I k k p)/L l) ≤ D l (T p)+I k k p/L l from by
      have one := div_nonneg (nn p) Ly.le
      apply max_le
      · exact add_nonneg (le_max_left _ _) one
      · rw [sub_div]; linarith only [h,le_max_right 0 (t-Z l (T p))])
  change (∫ p, max 0 (t-(I k (k+l) p-I k k p)/L l) ∂P) ≤ _
  refine cmp.trans ?_
  simp only [Pi.add_apply] at *
  rw [integral_add iD ((iI k).div_const _),integral_div]
  have same : (∫ p, (D l ∘ T) p ∂P) = ∫ z, D l z ∂P₀ := by
    rw [←pr.map_eq,integral_map pr.measurable.aemeasurable (mD l).aestronglyMeasurable]; rfl
  change (∫ p, (D l ∘ T) p ∂P) + _ ≤ ε
  rw [same]
  exact ((add_le_add_left (div_le_div_of_nonneg_right coarse Ly.le) _).trans good.le)

end Takagi.Prof