import Takagi.ColumnHeightWindows
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.GoodScales
import Takagi.Prof.ZeroPhaseLaw
import Takagi.Prof.HeightBranch
import Takagi.Prof.HeightEntropy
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
import Takagi.Prof.PlanarEntropyWindow
import Takagi.Prof.PrefixEntropyWindow
import Takagi.Prof.RandomPrefixInformation
import Takagi.Prof.LongPlanarWindow
import Takagi.Prof.PlanarCP
import Takagi.Prof.VerticalRefinement
import Takagi.Prof.ComponentDeficit
import Takagi.Prof.PlanarCPLower
import Takagi.Prof.MarkedFlip
import Takagi.Prof.ExponentialPieceModel
import Takagi.ColumnWindows

/-! # Column-conditioned row information for the Takagi planar sample

At the auxiliary prefix whose height is on the coarse dyadic scale, the
conditional law of the shifted planar sample is a graph piece of horizontal
width far below every fixed column width. Hence the realized column cell
carries bounded information, and the realized row carries at least the
height ball information. Removing the auxiliary prefix gives the column
deficit at the original prefix. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [Profile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

private theorem mass_log_le_one' (a : ℝ≥0∞) (ha : a ≤ 1) : a * ENNReal.ofReal (-Real.log a.toReal) ≤ 1 := by
  have ht : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  set r := a.toReal
  have ea : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal ht).symm
  rw [ea, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_one.2
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  by_cases h : r = 0
  · simp [h]
  · have := mul_le_mul_of_nonneg_left (neg_le_neg (Real.neg_inv_le_log hr)) hr
    simpa [mul_inv_cancel₀ h] using this

/-- The realized column cell at the auxiliary prefix carries bounded
information, once the columns are wide compared with the graph pieces. -/
theorem column_coarse_cost {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : ProbabilityMeasure PhaseSpace), μ ∈ stationaryLaws b → ∀ m : ℕ, ∀ᶠ k in atTop,
      ∫⁻ p, ENNReal.ofReal (-Real.log ((condDistrib (shiftedPlanarPoint b lam) (planarPrefixRecord b (heightPrefixDepth lam k))
        ((intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2))
        (planarPrefixRecord b (heightPrefixDepth lam k) p)).real
        (rectLabel k m 0 ⁻¹' {rectLabel k m 0 (shiftedPlanarPoint b lam p)})))
        ∂((intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)) ≤ ENNReal.ofReal C := by
  obtain ⟨R, Rp, bound⟩ := torus_unit_bound hb hs h1
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  refine ⟨3 * (2 * R / lam + 2), by positivity, ?_⟩
  intro μ hμ m
  -- the columns are eventually wider than the graph pieces
  have wide : ∀ᶠ k in atTop, (2:ℝ) ^ (k + m) * (b⁻¹) ^ (heightPrefixDepth lam k) ≤ 1 := by
    have li := (one_lt_inv₀ lp).2 h1
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ll : 0 < Real.log lam⁻¹ := Real.log_pos li
    have lb : Real.log lam⁻¹ < Real.log b := by
      apply Real.log_lt_log (inv_pos.mpr lp)
      have := (inv_lt_inv₀ lp (inv_pos.mpr bp)).2 hs; simpa using this
    set c := Real.log 2 / Real.log lam⁻¹
    have gap : 0 < c * Real.log b - Real.log 2 := by
      have : c * Real.log b - Real.log 2 = Real.log 2 * (Real.log b / Real.log lam⁻¹ - 1) := by
        simp only [c]; field_simp; ring
      rw [this]; apply mul_pos l2; rw [sub_pos, one_lt_div ll]; exact lb
    have lim : Tendsto (fun k : ℕ => (k:ℝ) * (c * Real.log b - Real.log 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const gap
    filter_upwards [lim.eventually_ge_atTop (m * Real.log 2 + Real.log b)] with k hk
    have fl : c * k - 1 < (heightPrefixDepth lam k : ℝ) := by
      have := Nat.lt_floor_add_one (c * k); unfold heightPrefixDepth; linarith
    have pos : 0 < (2:ℝ) ^ (k + m) * (b⁻¹) ^ (heightPrefixDepth lam k) := by positivity
    apply (Real.log_le_log_iff pos one_pos).1
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv]
    push_cast
    nlinarith [Real.log_pos hb]
  filter_upwards [wide] with k hk
  set N := heightPrefixDepth lam k
  set P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
  set v := shiftedPlanarPoint b lam
  set data := planarPrefixRecord b N
  set lab := rectLabel k m 0
  have mv : Measurable v := ((measurable_planarSample hb hs h1).comp measurable_fst).sub
    (measurable_planarGridOrigin.comp measurable_snd)
  have md := measurable_planarPrefixRecord b N
  have ml := measurable_rectLabel k m 0
  let F (z : PlanarPrefixRecord × (Fin 2 → ℝ)) :=
    ENNReal.ofReal (-Real.log ((condDistrib v data P z.1).real (lab ⁻¹' {lab z.2})))
  have mF : Measurable F := by
    have h : Measurable (fun w : PlanarPrefixRecord × (ℤ × ℤ) => condDistrib v data P w.1 (lab ⁻¹' {w.2})) :=
      measurable_from_prod_countable fun j => (condDistrib v data P).measurable_coe (ml (measurableSet_singleton j))
    exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (h.comp (measurable_fst.prodMk (ml.comp measurable_snd))).ennreal_toReal).neg
  change ∫⁻ p, F (data p, v p) ∂P ≤ _
  rw [lintegral_condDistrib_tower P md mv mF]
  have mesh := (matched_grid_meshes (b := lam⁻¹) (lam := 1) ((one_lt_inv₀ lp).2 h1) (by simpa using h1) k).1
  have hmesh : (2:ℝ) ^ k * lam ^ N ≤ lam⁻¹ := by
    have e : (((2:ℝ)⁻¹) ^ k * lam⁻¹ ^ (⌊(Real.log 2 / Real.log lam⁻¹) * k⌋₊))⁻¹ = (2:ℝ) ^ k * lam ^ N := by
      simp only [N, heightPrefixDepth, inv_pow, mul_inv_rev, inv_inv]; ring
    rw [← e]; exact mesh
  calc ∫⁻ p, ∫⁻ z, F (data p, z) ∂(condDistrib v data P (data p)) ∂P ≤ ∫⁻ _p, ENNReal.ofReal (3 * (2 * R / lam + 2)) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [random_grid_prefix_condDistrib hb hs h1 μ hμ N] with p hp
        set s := prefixGraphState b N p.1
        set g := planarGridOrigin p.2
        set x0 := s.2 - g 0
        set y0 := prefixHeightOrigin b lam N s.1.1.1 s.2 - g 1
        let A := Finset.Icc ⌊(2:ℝ) ^ (k + m) * x0⌋ ⌊(2:ℝ) ^ (k + m) * x0 + (2:ℝ) ^ (k + m) * (b⁻¹) ^ N⌋ ×ˢ
          Finset.Icc ⌊(2:ℝ) ^ k * (y0 - lam ^ N * R)⌋ ⌊(2:ℝ) ^ k * (y0 - lam ^ N * R) + (2:ℝ) ^ k * (2 * lam ^ N * R)⌋
        haveI : IsProbabilityMeasure (condDistrib v data P (data p)) := inferInstance
        have hp' : condDistrib v data P (data p) =
            (prefixGraphMeasure b lam N s).map (fun q => planarCoordinates q - g) := hp
        have mA : MeasurableSet {z : Fin 2 → ℝ | lab z ∈ A} := ml (A.finite_toSet.measurableSet)
        have supp : ∀ᵐ z ∂(condDistrib v data P (data p)), lab z ∈ A := by
          rw [hp']
          have mf : Measurable (fun q : ℝ × ℝ => planarCoordinates q - g) := measurable_planarCoordinates.sub measurable_const
          rw [ae_map_iff mf.aemeasurable mA, prefixGraphMeasure,
            ae_map_iff (p := fun q : ℝ × ℝ => lab (planarCoordinates q - g) ∈ A)
              (f := fun u => prefixGraphPoint b lam N (s, u))
              ((measurable_prefixGraphPoint hb hs h1 N).comp measurable_prodMk_left).aemeasurable (mf mA)]
          filter_upwards [ae_parentKernel_unit s.1] with u hu
          have hb' := abs_le.1 (bound s.1.1.1 u hu)
          simp only [mem_setOf_eq, mem_preimage, lab, rectLabel, prefixGraphPoint, planarCoordinates, add_zero,
            Pi.sub_apply, Fin.isValue, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
          refine Finset.mem_product.2 ⟨floor_mem_Icc ⟨?_, ?_⟩, floor_mem_Icc ⟨?_, ?_⟩⟩
          · have : 0 ≤ (b⁻¹) ^ N * u := mul_nonneg (by positivity) hu.1
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ (k + m))
            simp only [x0]; nlinarith
          · have : (b⁻¹) ^ N * u ≤ (b⁻¹) ^ N := mul_le_of_le_one_right (by positivity) hu.2
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ (k + m))
            simp only [x0]; nlinarith
          · have : -R ≤ torusHeight b lam s.1.1.1 u := hb'.1
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ lam ^ N)
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ k)
            simp only [y0]; nlinarith
          · have : torusHeight b lam s.1.1.1 u ≤ R := hb'.2
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ lam ^ N)
            have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 ^ k)
            simp only [y0]; nlinarith
        have card : (A.card : ℝ≥0∞) ≤ ENNReal.ofReal (3 * (2 * R / lam + 2)) := by
          rw [← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          rw [Finset.card_product]; push_cast
          have c1 := card_Icc_floor_le (x := (2:ℝ) ^ (k + m) * x0) (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (k + m) * (b⁻¹) ^ N)
          have c2 := card_Icc_floor_le (x := (2:ℝ) ^ k * (y0 - lam ^ N * R))
            (by positivity : (0:ℝ) ≤ (2:ℝ) ^ k * (2 * lam ^ N * R))
          have e2 : (2:ℝ) ^ k * (2 * lam ^ N * R) ≤ 2 * R / lam := by
            have : (2:ℝ) ^ k * (2 * lam ^ N * R) = 2 * R * ((2:ℝ) ^ k * lam ^ N) := by ring
            rw [this, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hmesh (by positivity)
          have n1 : (0:ℝ) ≤ (Finset.Icc ⌊(2:ℝ) ^ (k + m) * x0⌋ ⌊(2:ℝ) ^ (k + m) * x0 + (2:ℝ) ^ (k + m) * (b⁻¹) ^ N⌋).card :=
            Nat.cast_nonneg _
          have n2 : (0:ℝ) ≤ (Finset.Icc ⌊(2:ℝ) ^ k * (y0 - lam ^ N * R)⌋
            ⌊(2:ℝ) ^ k * (y0 - lam ^ N * R) + (2:ℝ) ^ k * (2 * lam ^ N * R)⌋).card := Nat.cast_nonneg _
          have hk' : (2:ℝ) ^ (k + m) * (b⁻¹) ^ N ≤ 1 := hk
          exact mul_le_mul (by linarith) (by linarith) n2 (by norm_num)
        exact (lintegral_label_info_le _ ml A supp).trans card
    _ = ENNReal.ofReal (3 * (2 * R / lam + 2)) := by simp


/-- The realized fine rectangle carries at least the height ball information. -/
theorem fine_row_ball {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (k m l : ℕ) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let N := heightPrefixDepth lam k
    let nu (p : ShiftedPlanarSource) := parentHeightKernel hb hs h1 (parentObservation b N p.1)
    let y (p : ShiftedPlanarSource) := torusHeight b lam (timePhase b N p.1) (timeInput N p.1)
    let v := shiftedPlanarPoint b lam
    ∀ᵐ p ∂P, -Real.log ((nu p).real (ball (y p) (((2:ℝ)⁻¹)^l))) ≤
      -Real.log ((condDistrib v (planarPrefixRecord b N) P (planarPrefixRecord b N p)).real
        (rectLabel k m l ⁻¹' {rectLabel k m l (v p)})) := by
  intro P N nu y v
  let data := planarPrefixRecord b N
  let address := rectLabel k m l
  have mf : Measurable address := measurable_rectLabel k m l
  have mv : Measurable v := ((measurable_planarSample hb hs h1).comp measurable_fst).sub
    (measurable_planarGridOrigin.comp measurable_snd)
  have law := random_grid_prefix_condDistrib hb hs h1 μ hμ N
  have pos := ae_condDistrib_cell_pos P (measurable_planarPrefixRecord b N) mv mf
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
    have e := congrArg Prod.snd (show address (T (F x))=address (v p) from hx)
    change ⌊(2:ℝ)^(k+l)*((F x).2-planarGridOrigin p.2 1)⌋ =
      ⌊(2:ℝ)^(k+l)*(sampledHeight b lam p.1-planarGridOrigin p.2 1)⌋ at e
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
    have alg : B*((F x).2-planarGridOrigin p.2 1)-B*((F u).2-planarGridOrigin p.2 1) =
        (B*lam^N)*(height x-height u) := by dsimp [F,prefixGraphPoint,height,s,prefixGraphState,parentObservation]; ring
    change |B*_-B*_| < 1 at g
    rw [alg,abs_mul,abs_of_pos (mul_pos Bp (pow_pos lp _))] at g
    have tiny : |height x-height u| < (B*lam^N)⁻¹ := by
      rw [←one_div]; exact (lt_div_iff₀ (mul_pos Bp (pow_pos lp _))).2 (by linarith only [g,mul_comm (B*lam^N) |height x-height u|])
    have mag : (B*lam^N)⁻¹ ≤ ((2:ℝ)⁻¹)^l := by
      have mesh := (matched_grid_meshes (b := lam⁻¹) (lam := 1) ((one_lt_inv₀ lp).2 h1) (by simpa using h1) k).2.2
      have a : ((2:ℝ)⁻¹)^k/lam^N ≤ 1 := by
        have e2 : ((2:ℝ)⁻¹)^k/lam^N = ((2:ℝ)⁻¹)^k * lam⁻¹^(⌊(Real.log 2/Real.log lam⁻¹)*k⌋₊) := by
          simp only [N, heightPrefixDepth, inv_pow, div_eq_mul_inv]
        rw [e2]; exact mesh
      calc
        _ = (((2:ℝ)⁻¹)^k/lam^N)*((2:ℝ)⁻¹)^l := by simp [B,pow_add,div_eq_mul_inv,inv_pow]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) a
    exact show dist (height x) (height u) < _ from (Real.dist_eq _ _).symm ▸ tiny.trans_le mag
  have bm : η D ≤ nu p (ball (y p) (((2:ℝ)⁻¹)^l)) := by
    rw [meq]
    change _ ≤ (parentKernel s.1).map height _
    rw [Measure.map_apply mh measurableSet_ball]
    exact measure_mono incl
  have nz : η D ≠ 0 := hit
  exact neg_le_neg (Real.log_le_log (ENNReal.toReal_pos nz (measure_ne_top _ _)) (ENNReal.toReal_mono (measure_ne_top _ _) bm))


private theorem input_at_iterate' (N : ℕ) (j : ℤ) (x : IntervalSource) :
    timeInput j (intervalShift^[N] x) = timeInput (j+N) x := by
  induction N generalizing j with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    change timeInput (j+1) (intervalShift^[N] x) = _
    rw [ih]; congr 1; omega

/-- Realized information of a rectangle at the auxiliary prefix. -/
def rectPrefixInformation (b lam : ℝ) (μ : ProbabilityMeasure PhaseSpace) (k m l : ℕ) (p : ShiftedPlanarSource) : ℝ :=
  -Real.log ((condDistrib (shiftedPlanarPoint b lam) (planarPrefixRecord b (heightPrefixDepth lam k))
    ((intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2))
    (planarPrefixRecord b (heightPrefixDepth lam k) p)).real (rectLabel k m l ⁻¹' {rectLabel k m l (shiftedPlanarPoint b lam p)}))

theorem rectPrefixInformation_nonneg (b lam : ℝ) (μ : ProbabilityMeasure PhaseSpace) (k m l : ℕ) (p : ShiftedPlanarSource) :
    0 ≤ rectPrefixInformation b lam μ k m l p :=
  neg_nonneg.2 (Real.log_nonpos measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one))

theorem measurable_rectPrefixInformation {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (k m l : ℕ) : Measurable (rectPrefixInformation b lam μ k m l) := by
  set P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
  set v := shiftedPlanarPoint b lam
  set data := planarPrefixRecord b (heightPrefixDepth lam k)
  have mv : Measurable v := ((measurable_planarSample hb hs h1).comp measurable_fst).sub
    (measurable_planarGridOrigin.comp measurable_snd)
  have md := measurable_planarPrefixRecord b (heightPrefixDepth lam k)
  have ml := measurable_rectLabel k m l
  have h : Measurable (fun w : PlanarPrefixRecord × (ℤ × ℤ) => condDistrib v data P w.1 (rectLabel k m l ⁻¹' {w.2})) :=
    measurable_from_prod_countable fun j => (condDistrib v data P).measurable_coe (ml (measurableSet_singleton j))
  exact (Real.measurable_log.comp (h.comp (md.prodMk (ml.comp mv))).ennreal_toReal).neg

/-- At the vertical matching prefix, the deficit of the column-conditioned
row information below the height dimension tends to zero in mean, uniformly
in the column depth once the cell depth is large. -/
theorem column_refined_descendant_deficit {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    let I := rectPrefixInformation b lam μ
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real
        (ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
        (∫ p, max 0 (t-(I k m l p-I k m 0 p)/((l:ℝ)*Real.log 2)) ∂P) ≤ ε := by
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
  obtain ⟨C,C0,cost⟩ := column_coarse_cost hb hs h1
  have large : Tendsto L atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const lnpos
  have bound := ed.add (large.const_div_atTop C)
  rw [zero_add] at bound
  intro ε hp
  filter_upwards [bound.eventually_lt_const hp,eventually_gt_atTop (0:ℕ)] with l good hl
  intro m
  filter_upwards [cost μ hμ m] with k hk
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
    simp [T,input_at_iterate']
  have low : ∀ᵐ p ∂P, Z l (T p) ≤ I k m l p /L l := by
    filter_upwards [fine_row_ball hb hs h1 μ hμ k m l] with p hf
    apply div_le_div_of_nonneg_right _ Ly.le
    change min _ _ ≤ _
    apply (min_le_right _ _).trans
    change -Real.log ((nu (parentObservation b 0 (T p))).real (ball (sampledHeight b lam (T p)) (r l))) ≤ _
    rw [iy,show parentObservation b 0 (T p)=parentObservation b N p.1 by simpa [T] using parent_at_iterate b N 0 p.1]
    exact hf
  have mI (j : ℕ) : Measurable (I k m j) := measurable_rectPrefixInformation hb hs h1 μ k m j
  have nn (j : ℕ) (p : ShiftedPlanarSource) : 0 ≤ I k m j p := rectPrefixInformation_nonneg b lam μ k m j p
  have iI0 : Integrable (I k m 0) P := by
    refine ⟨(mI 0).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (nn 0))]
    exact hk.trans_lt ENNReal.ofReal_lt_top
  have coarse : (∫ p, I k m 0 p ∂P) ≤ C := by
    have := (ofReal_integral_eq_lintegral_ofReal iI0 (Eventually.of_forall (nn 0))).trans_le hk
    exact (ENNReal.ofReal_le_ofReal_iff C0).1 this
  have iD : Integrable (D l ∘ T) P := (pr.integrable_comp (mD l).aestronglyMeasurable).2
    ((integrable_const (1:ℝ)).mono' (mD l).aestronglyMeasurable (Eventually.of_forall (cap l)))
  have mlhs : Measurable (fun p => max 0 (t-(I k m l p-I k m 0 p)/L l)) :=
    measurable_const.max (measurable_const.sub (((mI l).sub (mI 0)).div_const _))
  have it : Integrable (fun p => max 0 (t-(I k m l p-I k m 0 p)/L l)) P := by
    apply ((integrable_const t).add (iI0.div_const (L l))).mono' mlhs.aestronglyMeasurable
    apply Eventually.of_forall; intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    apply max_le (add_nonneg tp.le (div_nonneg (nn 0 p) Ly.le))
    have := div_nonneg (nn l p) Ly.le
    rw [sub_div]; change t - (I k m l p / L l - I k m 0 p / L l) ≤ t + I k m 0 p / L l; linarith
  have cmp := integral_mono_ae it
    (iD.add (iI0.div_const (L l))) (low.mono fun p h => show max 0 (t-(I k m l p-I k m 0 p)/L l) ≤ D l (T p)+I k m 0 p/L l from by
      have one := div_nonneg (nn 0 p) Ly.le
      apply max_le
      · exact add_nonneg (le_max_left _ _) one
      · rw [sub_div]; linarith only [h,le_max_right 0 (t-Z l (T p))])
  change (∫ p, max 0 (t-(I k m l p-I k m 0 p)/L l) ∂P) ≤ _
  refine cmp.trans ?_
  have e : (∫ p, ((D l ∘ T) + fun p => I k m 0 p / L l) p ∂P) = (∫ p, (D l ∘ T) p ∂P) + (∫ p, I k m 0 p ∂P) / L l := by
    have h := integral_add iD (iI0.div_const (L l))
    rw [integral_div] at h
    exact h
  rw [e]
  have same : (∫ p, (D l ∘ T) p ∂P) = ∫ z, D l z ∂P₀ := by
    rw [←pr.map_eq,integral_map pr.measurable.aemeasurable (mD l).aestronglyMeasurable]; rfl
  rw [same]
  exact ((add_le_add_left (div_le_div_of_nonneg_right coarse Ly.le) _).trans good.le)


private theorem wholePast_nat_mono' {b : ℝ} (hb : b≠0) : Monotone (fun n : ℕ => wholePast b (n:ℤ)) :=
  monotone_nat_of_le_succ (fun n => by simpa only [Nat.cast_succ] using wholePast_le_next hb (n:ℤ))

private theorem earlier_prefix_measurable' {b : ℝ} (hb : 1<b) {n N : ℕ} (hn : n≤N) :
    Measurable[wholePast b N] (fun z => (parentObservation b 0 z,prefixGraphState b n z)) :=
  ((parentObservation_wholePast b 0).mono (wholePast_zero_le_prefix (zero_lt_one.trans hb).ne' N) le_rfl).prodMk
    (((parentObservation_wholePast b n).prodMk (prefixInputOrigin_wholePast b n)).mono (wholePast_nat_mono' (zero_lt_one.trans hb).ne' hn) le_rfl)

/-- Column deficit of the windows at an earlier prefix, through the auxiliary prefix. -/
theorem ordinary_column_deficit {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) {n k : ℕ} (m l : ℕ)
    (hn : n≤heightPrefixDepth lam k) {L t : ℝ} (hL : 0<L) (ht : 0≤t) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let Y := cellWindowPair P (planarPrefixRecord b n) (fun _ => 0) (shiftedPlanarPoint b lam) k
    let I := rectPrefixInformation b lam μ
    (∫ p, max 0 (t-columnSliceInfo m l (Y p)/L) ∂P) ≤
      (∫ p, max 0 (t-(I k m l p-I k m 0 p)/L) ∂P)+1/L := by
  intro P Y I
  let N := heightPrefixDepth lam k
  let v := shiftedPlanarPoint b lam
  have mv : Measurable v := ((measurable_planarSample hb hs h1).comp measurable_fst).sub (measurable_planarGridOrigin.comp measurable_snd)
  let mark (z : IntervalSource) := (parentObservation b 0 z,prefixGraphState b n z)
  have mm : Measurable[wholePast b N] mark := earlier_prefix_measurable' hb hn
  let B (p : ShiftedPlanarSource) := ((mark p.1,planarGridOrigin p.2),prefixGraphState b N p.1)
  let read (q : ((ParentObservation × PrefixGraphState) × (Fin 2 → ℝ)) × PrefixGraphState) : PlanarPrefixRecord :=
    ((q.1.1.1,q.1.2),q.1.1.2)
  have mB : Measurable B := (((mm.mono (wholePast_le b N) le_rfl).comp measurable_fst).prodMk
    (measurable_planarGridOrigin.comp measurable_snd)).prodMk
    ((((measurable_parentObservation b N).prodMk ((prefixInputOrigin_wholePast b N).mono (wholePast_le b N) le_rfl))).comp measurable_fst)
  have mr : Measurable read := (measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_fst.fst.snd
  have H := coarsen_column P (measurable_planarPrefixRecord b n) mB mv mr (fun _ => rfl) k m l hL ht
  have agree : ∀ᵐ p ∂P, condDistrib v B P (B p)=condDistrib v (planarPrefixRecord b N) P (planarPrefixRecord b N p) := by
    filter_upwards [random_grid_mark_condDistrib hb hs h1 μ hμ N mark mm,random_grid_prefix_condDistrib hb hs h1 μ hμ N] with p e f
    exact e.trans f.symm
  refine H.trans_eq (congrArg (· + 1/L) (integral_congr_ae ?_))
  have ml (j : ℕ) := measurable_rectLabel k m j
  filter_upwards [window_columnSliceInfo P mB mv k m l, agree,
    ae_condDistrib_cell_pos P (measurable_planarPrefixRecord b N) mv (ml l),
    ae_condDistrib_cell_pos P (measurable_planarPrefixRecord b N) mv (ml 0)] with p h a pf pc
  change max 0 (t - columnSliceInfo m l (cellWindowPair P B (fun _ => 0) v k p) / L) = _
  rw [h, a]
  congr 2
  congr 1
  change -Real.log (_ / _) = -Real.log _ - -Real.log _
  have p1 := ENNReal.toReal_pos pf (measure_ne_top _ _)
  have p0 := ENNReal.toReal_pos pc (measure_ne_top _ _)
  rw [measureReal_def, measureReal_def, Real.log_div p1.ne' p0.ne']
  ring

/-- Uniform column deficit for the actual original-prefix Takagi windows. -/
theorem planar_column_deficit {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam]
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 2)
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real
        (Metric.ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n≤heightPrefixDepth lam k →
        let Y := cellWindowPair P (planarPrefixRecord b n) (fun _ => 0) (shiftedPlanarPoint b lam) k
        (∫ p, columnSliceDeficit t m l (Y p) ∂P)≤ε := by
  intro P₀ P
  obtain ⟨t,tp,t1,hr,refined⟩ := column_refined_descendant_deficit hb hs h1 μ hμ erg
  refine ⟨t,tp,t1,hr,?_⟩
  intro ε hp
  have lnpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const lnpos
  filter_upwards [refined (ε/2) (half_pos hp),(grow.const_div_atTop 1).eventually_lt_const (half_pos hp),
    eventually_gt_atTop (0:ℕ)] with l h small hl
  intro m
  filter_upwards [h m] with k hk
  intro n hn Y
  have bound := ordinary_column_deficit hb hs h1 μ hμ m l hn (mul_pos (show (0:ℝ)<(l:ℝ) by exact_mod_cast hl) lnpos) tp.le
  exact bound.trans (by change 1/((l:ℝ)*Real.log 2)<ε/2 at small; linarith)

end Takagi.Prof