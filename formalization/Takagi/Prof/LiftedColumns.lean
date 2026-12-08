import Takagi.Prof.PLBasic
import Takagi.LiftedColumns
import Takagi.Prof.Series
import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.RealKinks
import Takagi.Prof.KinkJump
import Takagi.Prof.ComplexKinks
import Takagi.Prof.ComplexSlope
import Takagi.Prof.ComplexSimplex
import Takagi.Prof.KinkPlacement
import Takagi.Prof.ComplexPlacement
import Takagi.Prof.ComplexRescaling
import Takagi.Prof.ComplexChildren
import Takagi.Prof.ComplexCantorCoding
import Takagi.Prof.ComplexCantorGeometry
import Takagi.Prof.ComplexDirectionMeasure
import Takagi.Prof.GoodScales
import Takagi.Prof.ComplexPhysicalDirections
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
import Takagi.Prof.ConjugateLocalHeight
import Takagi.Prof.ConjugateDirectionLaw
import Takagi.Prof.ComplexHeightPieces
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
import Takagi.Prof.ParentPastCells
import Takagi.Prof.ParentPieces
import Takagi.Prof.ParentSampling
import Takagi.Prof.LabelledSampling
import Takagi.Prof.HeightEntropy
import Takagi.Prof.StationaryCoding
import Takagi.Prof.HeightPower
import Takagi.Prof.IntervalHeightBound
import Takagi.Prof.TrajectoryEntropy
import Takagi.Prof.PrefixGraphLaw
import Takagi.Prof.HeightWindowSampling
import Takagi.Prof.PhaseHeightDimension
import Takagi.Prof.HeightGridEntropy
import Takagi.Prof.HorizontalGridEntropy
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
import Takagi.Prof.ConjugateSampling
import Takagi.Prof.ConjugateFullDerivative
import Takagi.Prof.ExternalEventHeight
import Takagi.Prof.LiftedSample
import Takagi.Prof.ColumnHeightWindows
import Takagi.Prof.LiftedPieces
import Takagi.Prof.CodeFiniteness
import Takagi.Prof.LiftedExternal
import Takagi.Prof.LiftedEvent
import Takagi.Prof.ColumnLimit
import Takagi.Prof.LiftedMean
import Takagi.HColumnWindows

/-! # Column deficits of the lifted windows

On a prefix of depth `N` the complex coordinate splits into a part fixed by
the past pieces and `(λc)^N` times the complex coordinate at the terminal
time. Together with the prefix pullbacks of the input and the height, the
lifted point is an explicit function of a record measurable for the whole
past and of the terminal input, whose conditional law is the normalized
length on the parent interval. At the vertical matching prefix the lifted
point lies in boundedly many boxes of every fixed column width (the factor
`|c|^N` makes the `D` range small), and the realized row carries at least the
height ball information. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- The part of the complex coordinate fixed by the first `N` pieces. -/
def pastD (b lam : ℝ) (c : ℂ) (N : ℕ) (z : IntervalSource) : ℂ :=
  ∑ i ∈ Finset.range N, ((lam:ℂ)*c)^i * ((slopeOfPiece (timePiece b i z) : ℝ) : ℂ)

theorem pastD_wholePast (b lam : ℝ) (c : ℂ) (N : ℕ) : Measurable[wholePast b N] (pastD b lam c N) := by
  have mo : Measurable[wholePast b N] (finiteObservation b N N) :=
    Measurable.of_comap_le (show pastFiltration b N N ≤ wholePast b N from le_iSup _ _)
  apply Finset.measurable_sum; intro i hi
  let k : Fin N := ⟨i, Finset.mem_range.1 hi⟩
  have piece (z : IntervalSource) : ((finiteObservation b N N z).2 k).2 = timePiece b i z := by
    simp [finiteObservation, trajectoryLabel, k]
  have mp : Measurable[wholePast b N] (fun z => timePiece b i z) := by
    have := (measurable_of_countable (fun q : ℤ × ℤ => q.2)).comp ((measurable_pi_apply k).comp mo.snd)
    convert this using 1; funext z; exact (piece z).symm
  exact measurable_const.mul (Complex.measurable_ofReal.comp
    ((measurable_of_countable (fun j : ℤ => slopeOfPiece j)).comp mp))

theorem tentSlope_circle {x y : ℝ} (h : (x : PhaseCircle) = (y : PhaseCircle)) : tentSlope x = tentSlope y :=
  slope_circle h

/-- **Prefix split of the complex coordinate.** -/
theorem liftedD_split {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) (N : ℕ)
    (z : IntervalSource) :
    liftedD b lam c z = pastD b lam c N z +
      ((lam:ℂ)*c)^N * complexCoordinate ((lam:ℂ)*c) b (futureLift (timePhase b N z)) (timeInput N z) := by
  set A := (lam:ℂ)*c
  have hA := lam_c_lt_one hb hs h1 hc
  unfold liftedD complexCoordinate
  rw [← (complex_coordinate_summable hA (fun j => futureLift (timePhase b 0 z) j + b^j*timeInput 0 z)).sum_add_tsum_nat_add N]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    congr 2
    have e1 := phase_level_circle b 0 z i
    have e2 := piece_circle b i z
    rw [show ((i:ℤ) + 0) = (i:ℤ) by ring] at e1
    change tentSlope (phaseLift (timePhase b 0 z i) + b^i * timeInput 0 z) = _
    rw [tentSlope_circle (e1.trans e2.symm)]
    exact slope_eq_slopeOfPiece _
  · rw [← tsum_mul_left]
    apply tsum_congr; intro j
    have e1 := phase_level_circle b 0 z (j+N)
    have e2 := phase_level_circle b N z j
    have e3 : (((j+N:ℕ):ℤ) + 0) = (j:ℤ) + (N:ℤ) := by push_cast; ring
    rw [e3] at e1
    change A^(j+N) * (tentSlope (phaseLift (timePhase b 0 z ((j+N:ℕ):ℤ)) + b^(j+N) * timeInput 0 z) : ℂ) =
      A^N * (A^j * (tentSlope (phaseLift (timePhase b N z j) + b^j * timeInput N z) : ℂ))
    rw [tentSlope_circle (e1.trans e2.symm), pow_add]; ring

def auxRecord (b lam : ℝ) (c : ℂ) (N : ℕ) (p : LiftedSource) : AuxRecord :=
  (gridOrigin4 p, (prefixGraphState b N p.1, pastD b lam c N p.1))

theorem measurable_auxRecord (b lam : ℝ) (c : ℂ) (N : ℕ) : Measurable (auxRecord b lam c N) :=
  measurable_gridOrigin4.prodMk
    ((((measurable_parentObservation b N).prodMk ((prefixInputOrigin_wholePast b N).mono (wholePast_le b N) le_rfl)).prodMk
      ((pastD_wholePast b lam c N).mono (wholePast_le b N) le_rfl)).comp measurable_fst)

/-- The `D` value at a terminal input. -/
def auxD (b lam : ℝ) (c : ℂ) (N : ℕ) (r : AuxRecord) (u : ℝ) : ℂ :=
  r.2.2 + ((lam:ℂ)*c)^N * complexCoordinate ((lam:ℂ)*c) b (futureLift r.2.1.1.1.1) u

/-- The lifted point as a function of the record and the terminal input. -/
def auxPoint (b lam : ℝ) (c : ℂ) (N : ℕ) (r : AuxRecord) (u : ℝ) : Fin 4 → ℝ :=
  ![(prefixGraphPoint b lam N (r.2.1, u)).1, (auxD b lam c N r u).re, (auxD b lam c N r u).im,
    (prefixGraphPoint b lam N (r.2.1, u)).2] - r.1

theorem measurable_auxPoint {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) (N : ℕ) :
    Measurable (fun q : AuxRecord × ℝ => auxPoint b lam c N q.1 q.2) := by
  have mg : Measurable (fun q : AuxRecord × ℝ => prefixGraphPoint b lam N (q.1.2.1, q.2)) :=
    (measurable_prefixGraphPoint hb hs h1 N).comp (measurable_fst.snd.fst.prodMk measurable_snd)
  have mc := measurable_complexCoordinate_joint (lam_c_lt_one hb hs h1 hc) b
  have mD : Measurable (fun q : AuxRecord × ℝ => auxD b lam c N q.1 q.2) := by
    have h : Measurable (fun q : AuxRecord × ℝ => (futureLift q.1.2.1.1.1.1, q.2)) :=
      (measurable_futureLift.comp measurable_fst.snd.fst.fst.fst.fst).prodMk measurable_snd
    have H := mc.comp h
    have H2 := (measurable_fst.snd.snd (α := AuxRecord × ℝ)).add
      ((measurable_const (a := ((lam:ℂ)*c)^N)).mul H)
    exact H2
  refine Measurable.sub ?_ measurable_fst.fst
  apply measurable_pi_lambda; intro i
  fin_cases i
  · exact measurable_fst.comp mg
  · exact Complex.continuous_re.measurable.comp mD
  · exact Complex.continuous_im.measurable.comp mD
  · exact measurable_snd.comp mg

theorem measurable_auxPoint_right {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (N : ℕ) (r : AuxRecord) : Measurable (auxPoint b lam c N r) := by
  have h := (measurable_auxPoint hb hs h1 hc N).comp (measurable_prodMk_left (x := r))
  exact h

/-- **The lifted point through the prefix.** -/
theorem liftedPoint_eq_aux {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) (N : ℕ)
    (p : LiftedSource) :
    liftedPoint b lam c p = auxPoint b lam c N (auxRecord b lam c N p) (timeInput N p.1) := by
  have X := prefix_input_pullback (zero_lt_one.trans hb).ne' N p.1
  have Y : sampledHeight b lam p.1 = (prefixGraphPoint b lam N (prefixGraphState b N p.1, timeInput N p.1)).2 := by
    change torusHeight b lam (timePhase b 0 p.1) (timeInput 0 p.1) = _
    rw [X]; exact prefix_height_pullback hb hs h1 N p.1 _
  have D := liftedD_split hb hs h1 hc N p.1
  unfold liftedPoint auxPoint
  congr 1
  funext i
  fin_cases i
  · simp only [liftedSample, Matrix.cons_val_zero]
    rw [X]; rfl
  · simp only [liftedSample, Matrix.cons_val_one, Matrix.head_cons]
    rw [D]; rfl
  · simp only [liftedSample, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [D]; rfl
  · simp only [liftedSample, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [Y]; rfl

/-- The conditional law of the lifted point at an auxiliary record. -/
def auxLaw (b lam : ℝ) (c : ℂ) (N : ℕ) (r : AuxRecord) : Measure (Fin 4 → ℝ) :=
  (parentKernel r.2.1.1).map (auxPoint b lam c N r)

/-- **Conditional law of the lifted point given any further whole-past mark.** -/
theorem aux_condDistrib {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (N : ℕ)
    {S : Type*} [MeasurableSpace S] (mark : IntervalSource → S) (hm : Measurable[wholePast b N] mark) :
    let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 4)
    ∀ᵐ p ∂P, condDistrib (liftedPoint b lam c) (fun p => (mark p.1, auxRecord b lam c N p)) P
      (mark p.1, auxRecord b lam c N p) = auxLaw b lam c N (auxRecord b lam c N p) := by
  intro P
  let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
  let mk (z : IntervalSource) := (prefixInputOrigin b N z, (mark z, pastD b lam c N z))
  have hmk : Measurable[wholePast b N] mk :=
    (prefixInputOrigin_wholePast b N).prodMk (hm.prodMk (pastD_wholePast b lam c N))
  have joint := parentObservation_marked_joint hb η stat N mk hmk
  let sx (z : IntervalSource) := (parentObservation b N z, mk z)
  have msx : Measurable sx := (measurable_parentObservation b N).prodMk (hmk.mono (wholePast_le b N) le_rfl)
  let recd (q : (ParentObservation × (ℝ × (S × ℂ))) × (Fin 4 → PhaseCircle)) : S × AuxRecord :=
    (q.1.2.2.1, (fun i => unitRep (q.2 i), ((q.1.1, q.1.2.1), q.1.2.2.2)))
  let back (t : S × AuxRecord) : ParentObservation × (ℝ × (S × ℂ)) :=
    (t.2.2.1.1, (t.2.2.1.2, (t.1, t.2.2.2)))
  let out (q : (S × AuxRecord) × ℝ) := auxPoint b lam c N q.1.2 q.2
  have mr : Measurable recd := measurable_fst.snd.snd.fst.prodMk ((measurable_pi_lambda _ fun i =>
    unitRep_preserving.measurable.comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
    ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_fst.snd.snd.snd))
  have mb : Measurable back := measurable_snd.snd.fst.fst.prodMk
    (measurable_snd.snd.fst.snd.prodMk (measurable_fst.prodMk measurable_snd.snd.snd))
  have mo : Measurable out := (measurable_auxPoint hb hs h1 hc N).comp (measurable_fst.snd.prodMk measurable_snd)
  have J := independent_record_joint P₀ (gridShiftLaw 4) msx (timeInput_measurable N) _ joint mr mb (fun _ => rfl) mo
  let R (p : LiftedSource) := (mark p.1, auxRecord b lam c N p)
  have mR : Measurable R := ((hm.mono (wholePast_le b N) le_rfl).comp measurable_fst).prodMk
    (measurable_auxRecord b lam c N)
  have J' : P.map (fun p => (R p, liftedPoint b lam c p)) =
      P.map R ⊗ₘ observableKernel ((parentKernel.comap Prod.fst measurable_fst).comap back mb) out mo := by
    have e : (fun p : LiftedSource => (R p, liftedPoint b lam c p)) =
        fun p => (recd (sx p.1, p.2), out (recd (sx p.1, p.2), timeInput N p.1)) := by
      funext p; rw [liftedPoint_eq_aux hb hs h1 hc N p]; rfl
    rw [e]
    exact J
  have mv := measurable_liftedPoint (c := c) hb hs h1 hc
  have eq := condDistrib_ae_eq_of_measure_eq_compProd mR mv _ J'
  filter_upwards [ae_of_ae_map mR.aemeasurable eq] with p hp
  rw [← hp]; rfl

/-- The conditional law as a kernel. -/
def auxKernel {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) (N : ℕ) :
    Kernel AuxRecord (Fin 4 → ℝ) :=
  observableKernel (parentKernel.comap (fun r : AuxRecord => r.2.1.1) measurable_snd.fst.fst)
    (fun q => auxPoint b lam c N q.1 q.2) (measurable_auxPoint hb hs h1 hc N)

instance {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) (N : ℕ) :
    IsMarkovKernel (auxKernel (c := c) hb hs h1 hc N) := by
  unfold auxKernel; infer_instance

/-- Realized information of a box at the vertical matching prefix. -/
def liftedRectInfo {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) (k m l : ℕ)
    (p : LiftedSource) : ℝ :=
  -Real.log ((auxKernel hb hs h1 hc (heightPrefixDepth lam k) (auxRecord b lam c (heightPrefixDepth lam k) p)).real
    (hRectLabel (a := 3) k m l ⁻¹' {hRectLabel k m l (liftedPoint b lam c p)}))

theorem liftedRectInfo_nonneg {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (k m l : ℕ) (p : LiftedSource) : 0 ≤ liftedRectInfo hb hs h1 hc k m l p :=
  neg_nonneg.2 (Real.log_nonpos measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one))

theorem measurable_liftedRectInfo {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (k m l : ℕ) : Measurable (liftedRectInfo hb hs h1 hc k m l) := by
  set N := heightPrefixDepth lam k
  have ml := measurable_hRectLabel (a := 3) k m l
  have h : Measurable (fun w : AuxRecord × ((Fin 3 → ℤ) × ℤ) =>
      auxKernel (c := c) hb hs h1 hc N w.1 (hRectLabel k m l ⁻¹' {w.2})) :=
    measurable_from_prod_countable fun j => (auxKernel hb hs h1 hc N).measurable_coe (ml (measurableSet_singleton j))
  exact (Real.measurable_log.comp (h.comp ((measurable_auxRecord b lam c N).prodMk
    (ml.comp (measurable_liftedPoint hb hs h1 hc)))).ennreal_toReal).neg

/-- At the vertical matching prefix the lifted point meets boundedly many
boxes of any fixed column width. -/
theorem lifted_column_coarse_cost {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ᶠ k in atTop, ∀ r : AuxRecord,
      ∫⁻ z, ENNReal.ofReal (-Real.log ((auxKernel hb hs h1 hc (heightPrefixDepth lam k) r).real
        (hRectLabel (a := 3) k m 0 ⁻¹' {hRectLabel k m 0 z}))) ∂(auxKernel hb hs h1 hc (heightPrefixDepth lam k) r)
        ≤ ENNReal.ofReal C := by
  obtain ⟨R, Rp, bound⟩ := torus_unit_bound hb hs h1
  have bp := zero_lt_one.trans hb
  have lp := (inv_pos.mpr bp).trans hs
  set A := (lam:ℂ)*c
  have hA := lam_c_lt_one hb hs h1 hc
  set K := 1 / (1 - ‖A‖)
  have Kp : 0 < K := one_div_pos.2 (by linarith)
  refine ⟨27 * (2 * R / lam + 2), by positivity, ?_⟩
  intro m
  have li := (one_lt_inv₀ lp).2 h1
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ll : 0 < Real.log lam⁻¹ := Real.log_pos li
  have depth : Tendsto (heightPrefixDepth lam) atTop atTop := by
    unfold heightPrefixDepth
    exact tendsto_nat_floor_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (div_pos l2 ll))
  have wide : ∀ᶠ k in atTop, (2:ℝ) ^ (k + m) * (b⁻¹) ^ (heightPrefixDepth lam k) ≤ 1 := by
    have lb : Real.log lam⁻¹ < Real.log b := by
      apply Real.log_lt_log (inv_pos.mpr lp)
      have := (inv_lt_inv₀ lp (inv_pos.mpr bp)).2 hs; simpa using this
    set c' := Real.log 2 / Real.log lam⁻¹
    have gap : 0 < c' * Real.log b - Real.log 2 := by
      have : c' * Real.log b - Real.log 2 = Real.log 2 * (Real.log b / Real.log lam⁻¹ - 1) := by
        simp only [c']; field_simp; ring
      rw [this]; apply mul_pos l2; rw [sub_pos, one_lt_div ll]; exact lb
    have lim : Tendsto (fun k : ℕ => (k:ℝ) * (c' * Real.log b - Real.log 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const gap
    filter_upwards [lim.eventually_ge_atTop (m * Real.log 2 + Real.log b)] with k hk
    have fl : c' * k - 1 < (heightPrefixDepth lam k : ℝ) := by
      have := Nat.lt_floor_add_one (c' * k); unfold heightPrefixDepth; linarith
    have pos : 0 < (2:ℝ) ^ (k + m) * (b⁻¹) ^ (heightPrefixDepth lam k) := by positivity
    apply (Real.log_le_log_iff pos one_pos).1
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv]
    push_cast
    nlinarith [Real.log_pos hb]
  have hmesh (k : ℕ) : (2:ℝ) ^ k * lam ^ (heightPrefixDepth lam k) ≤ lam⁻¹ := by
    have mesh := (matched_grid_meshes (b := lam⁻¹) (lam := 1) ((one_lt_inv₀ lp).2 h1) (by simpa using h1) k).1
    have e : (((2:ℝ)⁻¹) ^ k * lam⁻¹ ^ (⌊(Real.log 2 / Real.log lam⁻¹) * k⌋₊))⁻¹ =
        (2:ℝ) ^ k * lam ^ (heightPrefixDepth lam k) := by
      simp only [heightPrefixDepth, inv_pow, mul_inv_rev, inv_inv]; ring
    rw [← e]; exact mesh
  have small : ∀ᶠ k in atTop, (2:ℝ)^(k+m) * (2 * (‖A‖^(heightPrefixDepth lam k) * K)) ≤ 1 := by
    have cz : Tendsto (fun k => ‖c‖^(heightPrefixDepth lam k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc).comp depth
    have cst : 0 < (2:ℝ)^m * 2 * K * lam⁻¹ := by positivity
    filter_upwards [cz.eventually_le_const (show (0:ℝ) < 1 / ((2:ℝ)^m * 2 * K * lam⁻¹) by positivity)] with k hk
    have nA : ‖A‖ = lam * ‖c‖ := by
      simp only [A, norm_mul, Complex.norm_real, Real.norm_of_nonneg lp.le]
    have e : (2:ℝ)^(k+m) * (2 * (‖A‖^(heightPrefixDepth lam k) * K)) =
        ((2:ℝ)^m * 2 * K) * ((2:ℝ)^k * lam^(heightPrefixDepth lam k)) * ‖c‖^(heightPrefixDepth lam k) := by
      rw [nA, mul_pow, pow_add]; ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left (hmesh k) (show (0:ℝ) ≤ (2:ℝ)^m * 2 * K by positivity)
    calc ((2:ℝ)^m * 2 * K) * ((2:ℝ)^k * lam^(heightPrefixDepth lam k)) * ‖c‖^(heightPrefixDepth lam k)
        ≤ ((2:ℝ)^m * 2 * K * lam⁻¹) * ‖c‖^(heightPrefixDepth lam k) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ ((2:ℝ)^m * 2 * K * lam⁻¹) * (1 / ((2:ℝ)^m * 2 * K * lam⁻¹)) :=
          mul_le_mul_of_nonneg_left hk cst.le
      _ = 1 := by field_simp
  filter_upwards [wide, small] with k hk hk2
  intro r
  set N := heightPrefixDepth lam k
  set κ := auxKernel (c := c) hb hs h1 hc N r
  set s := r.2.1.1
  set V := r.2.1.1.1.1
  set d := r.2.1.2
  set g := r.1
  set ρ := ‖A‖^N * K
  have ρp : 0 ≤ ρ := by positivity
  let lo : Fin 3 → ℝ := ![d - g 0, r.2.2.re - ρ - g 1, r.2.2.im - ρ - g 2]
  let wd : Fin 3 → ℝ := ![(b⁻¹)^N, 2*ρ, 2*ρ]
  let T (i : Fin 3) := Finset.Icc ⌊(2:ℝ)^(k+m) * lo i⌋ ⌊(2:ℝ)^(k+m) * lo i + (2:ℝ)^(k+m) * wd i⌋
  set y0 := prefixHeightOrigin b lam N V d - g 3
  let Tv := Finset.Icc ⌊(2:ℝ)^(k+0) * (y0 - lam^N * R)⌋
    ⌊(2:ℝ)^(k+0) * (y0 - lam^N * R) + (2:ℝ)^(k+0) * (2 * lam^N * R)⌋
  let Afin := Fintype.piFinset T ×ˢ Tv
  have mA : MeasurableSet {z : Fin 4 → ℝ | hRectLabel (a := 3) k m 0 z ∈ Afin} :=
    measurable_hRectLabel k m 0 (Afin.finite_toSet.measurableSet)
  have supp : ∀ᵐ z ∂κ, hRectLabel (a := 3) k m 0 z ∈ Afin := by
    change ∀ᵐ z ∂(parentKernel s).map (auxPoint b lam c N r), _
    have mp : Measurable (auxPoint b lam c N r) := (measurable_auxPoint hb hs h1 hc N).comp measurable_prodMk_left
    rw [ae_map_iff mp.aemeasurable mA]
    filter_upwards [ae_parentKernel_unit s] with u hu
    have hb' := abs_le.1 (bound V u hu)
    have cc := norm_complexCoordinate_le hA b (futureLift V) u
    have big : ‖A^N * complexCoordinate A b (futureLift V) u‖ ≤ ρ := by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left cc (by positivity)
    have re := (abs_le.1 ((Complex.abs_re_le_norm _).trans big))
    have im := (abs_le.1 ((Complex.abs_im_le_norm _).trans big))
    have p0 : auxPoint b lam c N r u 0 = d + (b⁻¹)^N * u - g 0 := rfl
    have p1 : auxPoint b lam c N r u 1 = r.2.2.re + (A^N * complexCoordinate A b (futureLift V) u).re - g 1 := by
      simp [auxPoint, auxD, A, V, g]
    have p2 : auxPoint b lam c N r u 2 = r.2.2.im + (A^N * complexCoordinate A b (futureLift V) u).im - g 2 := by
      simp [auxPoint, auxD, A, V, g]
    have p3 : auxPoint b lam c N r u 3 = prefixHeightOrigin b lam N V d + lam^N * torusHeight b lam V u - g 3 := rfl
    have z0 : 0 ≤ (b⁻¹)^N * u := mul_nonneg (by positivity) hu.1
    have z1 : (b⁻¹)^N * u ≤ (b⁻¹)^N := mul_le_of_le_one_right (by positivity) hu.2
    have t0 := mul_le_mul_of_nonneg_left hb'.1 (by positivity : (0:ℝ) ≤ lam ^ N)
    have t1 := mul_le_mul_of_nonneg_left hb'.2 (by positivity : (0:ℝ) ≤ lam ^ N)
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
    · fin_cases i
      · change ⌊(2:ℝ)^(k+m) * auxPoint b lam c N r u 0⌋ ∈ T 0
        exact label_box_mem (by positivity) (by simp only [lo, p0, Matrix.cons_val_zero]; linarith)
          (by simp only [lo, wd, p0, Matrix.cons_val_zero]; linarith)
      · change ⌊(2:ℝ)^(k+m) * auxPoint b lam c N r u 1⌋ ∈ T 1
        exact label_box_mem (by positivity)
          (by simp only [lo, p1, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]; linarith)
          (by simp only [lo, wd, p1, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]; linarith)
      · change ⌊(2:ℝ)^(k+m) * auxPoint b lam c N r u 2⌋ ∈ T 2
        exact label_box_mem (by positivity)
          (by simp only [lo, p2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
            Matrix.cons_val_one]; linarith)
          (by simp only [lo, wd, p2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
            Matrix.cons_val_one]; linarith)
    · change ⌊(2:ℝ)^(k+0) * auxPoint b lam c N r u 3⌋ ∈ Tv
      exact label_box_mem (by positivity) (by rw [p3]; simp only [y0]; linarith)
        (by rw [p3]; simp only [y0]; linarith)
  have card : (Afin.card : ℝ≥0∞) ≤ ENNReal.ofReal (27 * (2 * R / lam + 2)) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.card_product, Fintype.card_piFinset]; push_cast
    have each (i : Fin 3) : ((T i).card : ℝ) ≤ 3 := by
      have w0 : 0 ≤ wd i := by fin_cases i <;> simp [wd] <;> positivity
      have hw : (2:ℝ)^(k+m) * wd i ≤ 1 := by
        fin_cases i
        · simpa [wd] using hk
        · simp only [wd, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]; exact hk2
        · simp only [wd, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
            Matrix.cons_val_one]; exact hk2
      have := card_Icc_floor_le (x := (2:ℝ)^(k+m) * lo i) (by positivity : (0:ℝ) ≤ (2:ℝ)^(k+m) * wd i)
      linarith
    have prod : ∏ i, ((T i).card : ℝ) ≤ 27 := by
      calc ∏ i, ((T i).card : ℝ) ≤ ∏ _i : Fin 3, (3:ℝ) :=
            Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => each i)
        _ = 27 := by norm_num
    have cv := card_Icc_floor_le (x := (2:ℝ)^(k+0) * (y0 - lam^N * R))
      (by positivity : (0:ℝ) ≤ (2:ℝ)^(k+0) * (2 * lam ^ N * R))
    have e2 : (2:ℝ)^(k+0) * (2 * lam ^ N * R) ≤ 2 * R / lam := by
      have : (2:ℝ)^(k+0) * (2 * lam ^ N * R) = 2 * R * ((2:ℝ) ^ k * lam ^ N) := by ring
      rw [this, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (hmesh k) (by positivity)
    exact mul_le_mul prod (by linarith) (Nat.cast_nonneg _) (by norm_num)
  exact (lintegral_label_info_le κ (measurable_hRectLabel k m 0) Afin supp).trans card

/-- The realized column information at the matching prefix has bounded mean. -/
theorem lifted_column_coarse_integral {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ᶠ k in atTop,
      ∫⁻ p, ENNReal.ofReal (liftedRectInfo (c := c) hb hs h1 hc k m 0 p)
        ∂((intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 4)) ≤ ENNReal.ofReal C := by
  obtain ⟨C, C0, cost⟩ := lifted_column_coarse_cost (c := c) hb hs h1 hc
  refine ⟨C, C0, fun m => ?_⟩
  filter_upwards [cost m] with k hk
  set N := heightPrefixDepth lam k
  set P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 4)
  let R (p : LiftedSource) := ((), auxRecord b lam c N p)
  have mR : Measurable R := measurable_const.prodMk (measurable_auxRecord b lam c N)
  have mv := measurable_liftedPoint (c := c) hb hs h1 hc
  set lab := hRectLabel (a := 3) k m 0
  have ml := measurable_hRectLabel (a := 3) k m 0
  let F (z : (Unit × AuxRecord) × (Fin 4 → ℝ)) :=
    ENNReal.ofReal (-Real.log ((auxKernel (c := c) hb hs h1 hc N z.1.2).real (lab ⁻¹' {lab z.2})))
  have mF : Measurable F := by
    have h : Measurable (fun w : (Unit × AuxRecord) × ((Fin 3 → ℤ) × ℤ) =>
        auxKernel (c := c) hb hs h1 hc N w.1.2 (lab ⁻¹' {w.2})) :=
      measurable_from_prod_countable fun j =>
        ((auxKernel hb hs h1 hc N).measurable_coe (ml (measurableSet_singleton j))).comp measurable_snd
    exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (h.comp (measurable_fst.prodMk (ml.comp measurable_snd))).ennreal_toReal).neg
  change ∫⁻ p, F (R p, liftedPoint b lam c p) ∂P ≤ _
  rw [lintegral_condDistrib_tower P mR mv mF]
  calc ∫⁻ p, ∫⁻ z, F (R p, z) ∂(condDistrib (liftedPoint b lam c) R P (R p)) ∂P ≤ ∫⁻ _p, ENNReal.ofReal C ∂P := by
        apply lintegral_mono_ae
        filter_upwards [aux_condDistrib (c := c) hb hs h1 hc η stat N (fun _ => ()) measurable_const] with p hp
        change ∫⁻ z, F (R p, z) ∂(condDistrib (liftedPoint b lam c) R P (R p)) ≤ _
        rw [show condDistrib (liftedPoint b lam c) R P (R p) = auxLaw b lam c N (auxRecord b lam c N p) from hp]
        exact hk _
    _ = ENNReal.ofReal C := by simp

set_option maxHeartbeats 1000000 in
/-- The realized fine box carries at least the height ball information. -/
theorem lifted_fine_row_ball {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (k m l : ℕ) :
    let P := (intervalSourceLaw (η : Measure PhaseSpace)).prod (gridShiftLaw 4)
    let N := heightPrefixDepth lam k
    ∀ᵐ p ∂P, -Real.log ((parentHeightKernel hb hs h1 (parentObservation b N p.1)).real
        (ball (torusHeight b lam (timePhase b N p.1) (timeInput N p.1)) (((2:ℝ)⁻¹)^l))) ≤
      liftedRectInfo (c := c) hb hs h1 hc k m l p := by
  intro P N
  let R (p : LiftedSource) := ((), auxRecord b lam c N p)
  have mR : Measurable R := measurable_const.prodMk (measurable_auxRecord b lam c N)
  have mv := measurable_liftedPoint (c := c) hb hs h1 hc
  have ml := measurable_hRectLabel (a := 3) k m l
  filter_upwards [aux_condDistrib (c := c) hb hs h1 hc η stat N (fun _ => ()) measurable_const,
    ae_condDistrib_cell_pos P mR mv ml] with p law hit
  set r := auxRecord b lam c N p
  set κ := auxKernel (c := c) hb hs h1 hc N r
  set D := hRectLabel (a := 3) k m l ⁻¹' {hRectLabel k m l (liftedPoint b lam c p)}
  have hit' : κ D ≠ 0 := by
    have e : condDistrib (liftedPoint b lam c) R P (R p) = auxLaw b lam c N r := law
    rw [e] at hit; exact hit
  let height := torusHeight b lam (timePhase b N p.1)
  have mh : Measurable height := measurable_fixed_height hb hs h1 _
  let F := auxPoint b lam c N r
  have mF : Measurable F := measurable_auxPoint_right hb hs h1 hc N r
  have md : MeasurableSet D := ml (measurableSet_singleton _)
  have meq : κ D = parentKernel (parentObservation b N p.1) (F ⁻¹' D) := Measure.map_apply mF md
  have vp : liftedPoint b lam c p = F (timeInput N p.1) := liftedPoint_eq_aux hb hs h1 hc N p
  have incl : F ⁻¹' D ⊆ height ⁻¹' ball (height (timeInput N p.1)) (((2:ℝ)⁻¹)^l) := by
    intro x hx
    have e := congrArg Prod.snd (show hRectLabel (a := 3) k m l (F x) = hRectLabel k m l (liftedPoint b lam c p) from hx)
    rw [vp] at e
    change ⌊(2:ℝ)^(k+l) * F x (Fin.last 3)⌋ = ⌊(2:ℝ)^(k+l) * F (timeInput N p.1) (Fin.last 3)⌋ at e
    have q (u : ℝ) : F u (Fin.last 3) = prefixHeightOrigin b lam N (timePhase b N p.1) (prefixInputOrigin b N p.1) +
        lam^N * height u - gridOrigin4 p 3 := rfl
    rw [q, q] at e
    let B := (2:ℝ)^(k+l)
    have gap {m n : ℝ} (h : ⌊m⌋=⌊n⌋) : |m-n|<1 := by
      have a := Int.floor_le m; have aa := Int.lt_floor_add_one m
      have b := Int.floor_le n; have bb := Int.lt_floor_add_one n
      rw [h] at a aa
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have g := gap e
    have lp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
    have Bp : 0<B := by positivity
    have alg : B*(prefixHeightOrigin b lam N (timePhase b N p.1) (prefixInputOrigin b N p.1) + lam^N * height x -
        gridOrigin4 p 3) - B*(prefixHeightOrigin b lam N (timePhase b N p.1) (prefixInputOrigin b N p.1) +
        lam^N * height (timeInput N p.1) - gridOrigin4 p 3) = (B*lam^N)*(height x-height (timeInput N p.1)) := by ring
    change |B*_-B*_| < 1 at g
    rw [alg,abs_mul,abs_of_pos (mul_pos Bp (pow_pos lp _))] at g
    have tiny : |height x-height (timeInput N p.1)| < (B*lam^N)⁻¹ := by
      rw [←one_div]; exact (lt_div_iff₀ (mul_pos Bp (pow_pos lp _))).2
        (by linarith only [g,mul_comm (B*lam^N) |height x-height (timeInput N p.1)|])
    have mag : (B*lam^N)⁻¹ ≤ ((2:ℝ)⁻¹)^l := by
      have mesh := (matched_grid_meshes (b := lam⁻¹) (lam := 1) ((one_lt_inv₀ lp).2 h1) (by simpa using h1) k).2.2
      have a : ((2:ℝ)⁻¹)^k/lam^N ≤ 1 := by
        have e2 : ((2:ℝ)⁻¹)^k/lam^N = ((2:ℝ)⁻¹)^k * lam⁻¹^(⌊(Real.log 2/Real.log lam⁻¹)*k⌋₊) := by
          simp only [N, heightPrefixDepth, inv_pow, div_eq_mul_inv]
        rw [e2]; exact mesh
      calc
        _ = (((2:ℝ)⁻¹)^k/lam^N)*((2:ℝ)⁻¹)^l := by simp [B,pow_add,div_eq_mul_inv,inv_pow]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) a
    exact show dist (height x) (height (timeInput N p.1)) < _ from (Real.dist_eq _ _).symm ▸ tiny.trans_le mag
  have bm : κ D ≤ parentHeightKernel hb hs h1 (parentObservation b N p.1)
      (ball (height (timeInput N p.1)) (((2:ℝ)⁻¹)^l)) := by
    rw [meq]
    change _ ≤ (parentKernel (parentObservation b N p.1)).map height _
    rw [Measure.map_apply mh measurableSet_ball]
    exact measure_mono incl
  exact neg_le_neg (Real.log_le_log (ENNReal.toReal_pos hit' (measure_ne_top _ _))
    (ENNReal.toReal_mono (measure_ne_top _ _) bm))

/-- At the vertical matching prefix, the deficit of the column-conditioned
row information of the lifted point below the height dimension tends to zero
in mean, uniformly in the column depth once the cell depth is large. -/
theorem lifted_column_refined_deficit {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam] (hc : ‖c‖<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 4)
    let I := liftedRectInfo (c := c) hb hs h1 hc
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
  obtain ⟨C,C0,cost⟩ := lifted_column_coarse_integral (c := c) hb hs h1 hc μ hμ
  have large : Tendsto L atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const lnpos
  have bound := ed.add (large.const_div_atTop C)
  rw [zero_add] at bound
  intro ε hp
  filter_upwards [bound.eventually_lt_const hp,eventually_gt_atTop (0:ℕ)] with l good hl
  intro m
  filter_upwards [cost m] with k hk
  let N := heightPrefixDepth lam k
  let T (p : LiftedSource) := intervalShift^[N] p.1
  have pr : MeasurePreserving T P P₀ :=
    ((intervalShift_ergodic erg).toMeasurePreserving.iterate N).comp
      ⟨measurable_fst,by simp [P,P₀,Measure.map_fst_prod]⟩
  have Ly : 0<L l := mul_pos (by exact_mod_cast hl) lnpos
  have iy (p : LiftedSource) : sampledHeight b lam (T p) =
      torusHeight b lam (timePhase b N p.1) (timeInput N p.1) := by
    have par := congrArg (fun s : ParentObservation => s.1.1) (parent_at_iterate b N 0 p.1)
    change torusHeight b lam (timePhase b 0 (T p)) (timeInput 0 (T p)) = _
    rw [show timePhase b 0 (T p)=timePhase b N p.1 by simpa [T] using par]
    simp [T,input_at_iterate_lifted]
  have low : ∀ᵐ p ∂P, Z l (T p) ≤ I k m l p /L l := by
    filter_upwards [lifted_fine_row_ball (c := c) hb hs h1 hc μ hμ k m l] with p hf
    apply div_le_div_of_nonneg_right _ Ly.le
    change min _ _ ≤ _
    apply (min_le_right _ _).trans
    change -Real.log ((nu (parentObservation b 0 (T p))).real (ball (sampledHeight b lam (T p)) (r l))) ≤ _
    rw [iy,show parentObservation b 0 (T p)=parentObservation b N p.1 by simpa [T] using parent_at_iterate b N 0 p.1]
    exact hf
  have mI (j : ℕ) : Measurable (I k m j) := measurable_liftedRectInfo hb hs h1 hc k m j
  have nn (j : ℕ) (p : LiftedSource) : 0 ≤ I k m j p := liftedRectInfo_nonneg hb hs h1 hc k m j p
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
    (iD.add (iI0.div_const (L l))) (low.mono fun p h => show max 0 (t-(I k m l p-I k m 0 p)/L l) ≤
      D l (T p)+I k m 0 p/L l from by
      have one := div_nonneg (nn 0 p) Ly.le
      apply max_le
      · exact add_nonneg (le_max_left _ _) one
      · rw [sub_div]; linarith only [h,le_max_right 0 (t-Z l (T p))])
  change (∫ p, max 0 (t-(I k m l p-I k m 0 p)/L l) ∂P) ≤ _
  refine cmp.trans ?_
  have e : (∫ p, ((D l ∘ T) + fun p => I k m 0 p / L l) p ∂P) =
      (∫ p, (D l ∘ T) p ∂P) + (∫ p, I k m 0 p ∂P) / L l := by
    have h := integral_add iD (iI0.div_const (L l))
    rw [integral_div] at h
    exact h
  rw [e]
  have same : (∫ p, (D l ∘ T) p ∂P) = ∫ z, D l z ∂P₀ := by
    rw [←pr.map_eq,integral_map pr.measurable.aemeasurable (mD l).aestronglyMeasurable]; rfl
  rw [same]
  exact ((add_le_add_left (div_le_div_of_nonneg_right coarse Ly.le) _).trans good.le)

theorem wholePast_nat_mono_lifted {b : ℝ} (hb : b≠0) : Monotone (fun n : ℕ => wholePast b (n:ℤ)) :=
  monotone_nat_of_le_succ (fun n => by simpa only [Nat.cast_succ] using wholePast_le_next hb (n:ℤ))

theorem earlier_prefix_measurable_lifted {b : ℝ} (hb : 1<b) {n N : ℕ} (hn : n≤N) :
    Measurable[wholePast b N] (fun z => (parentObservation b 0 z,prefixGraphState b n z)) :=
  ((parentObservation_wholePast b 0).mono (wholePast_zero_le_prefix (zero_lt_one.trans hb).ne' N) le_rfl).prodMk
    (((parentObservation_wholePast b n).prodMk (prefixInputOrigin_wholePast b n)).mono
      (wholePast_nat_mono_lifted (zero_lt_one.trans hb).ne' hn) le_rfl)

/-- Column deficit of the lifted windows at an earlier prefix, through the
vertical matching prefix. -/
theorem lifted_ordinary_column_deficit {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) (hc : ‖c‖<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) {n k : ℕ} (m l : ℕ)
    (hn : n≤heightPrefixDepth lam k) {L t : ℝ} (hL : 0<L) (ht : 0≤t) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 4)
    let Y := cellWindowPair P (liftedRecord b n) (fun _ => 0) (liftedPoint b lam c) k
    let I := liftedRectInfo (c := c) hb hs h1 hc
    (∫ p, max 0 (t-hColumnSliceInfo m l (Y p)/L) ∂P) ≤
      (∫ p, max 0 (t-(I k m l p-I k m 0 p)/L) ∂P)+1/L := by
  intro P Y I
  let N := heightPrefixDepth lam k
  let v := liftedPoint b lam c
  have mv : Measurable v := measurable_liftedPoint hb hs h1 hc
  let mark (z : IntervalSource) := (parentObservation b 0 z,prefixGraphState b n z)
  have mm : Measurable[wholePast b N] mark := earlier_prefix_measurable_lifted hb hn
  let B (p : LiftedSource) := (mark p.1, auxRecord b lam c N p)
  let read (q : (ParentObservation × PrefixGraphState) × AuxRecord) :
      (ParentObservation × (Fin 4 → ℝ)) × PrefixGraphState := ((q.1.1, q.2.1), q.1.2)
  have mB : Measurable B := ((mm.mono (wholePast_le b N) le_rfl).comp measurable_fst).prodMk
    (measurable_auxRecord b lam c N)
  have mr : Measurable read := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_fst.snd
  have H := coarsen_hColumn P (measurable_liftedRecord b n) mB mv mr (fun _ => rfl) k m l hL ht
  refine H.trans_eq (congrArg (· + 1/L) (integral_congr_ae ?_))
  have ml (j : ℕ) := measurable_hRectLabel (a := 3) k m j
  filter_upwards [window_hColumnSliceInfo P mB mv k m l, aux_condDistrib (c := c) hb hs h1 hc μ hμ N mark mm,
    ae_condDistrib_cell_pos P mB mv (ml l), ae_condDistrib_cell_pos P mB mv (ml 0)] with p h a pf pc
  have a' : condDistrib v B P (B p) = auxKernel hb hs h1 hc N (auxRecord b lam c N p) := a
  change max 0 (t - hColumnSliceInfo m l (cellWindowPair P B (fun _ => 0) v k p) / L) = _
  rw [h, a']
  rw [a'] at pf pc
  congr 2
  congr 1
  change -Real.log (_ / _) = -Real.log _ - -Real.log _
  have p1 := ENNReal.toReal_pos pf (measure_ne_top _ _)
  have p0 := ENNReal.toReal_pos pc (measure_ne_top _ _)
  rw [measureReal_def, measureReal_def, Real.log_div p1.ne' p0.ne']
  ring

/-- Uniform column deficit for the lifted windows at every earlier prefix. -/
theorem lifted_column_deficit {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam] (hc : ‖c‖<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (erg : Ergodic phaseShift (μ : Measure PhaseSpace)) :
    let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 4)
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ z ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 z)).real
        (Metric.ball (sampledHeight b lam z) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n≤heightPrefixDepth lam k →
        let Y := cellWindowPair P (liftedRecord b n) (fun _ => 0) (liftedPoint b lam c) k
        (∫ p, hColumnSliceDeficit t m l (Y p) ∂P)≤ε := by
  intro P₀ P
  obtain ⟨t,tp,t1,hr,refined⟩ := lifted_column_refined_deficit (c := c) hb hs h1 hc μ hμ erg
  refine ⟨t,tp,t1,hr,?_⟩
  intro ε hp
  have lnpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const lnpos
  filter_upwards [refined (ε/2) (half_pos hp),(grow.const_div_atTop 1).eventually_lt_const (half_pos hp),
    eventually_gt_atTop (0:ℕ)] with l h small hl
  intro m
  filter_upwards [h m] with k hk
  intro n hn Y
  have bound := lifted_ordinary_column_deficit (c := c) hb hs h1 hc μ hμ m l hn
    (mul_pos (show (0:ℝ)<(l:ℝ) by exact_mod_cast hl) lnpos) tp.le
  exact bound.trans (by change 1/((l:ℝ)*Real.log 2)<ε/2 at small; linarith)

/-- **The lifted CP limit with mean one bit and vanishing column deficits.** -/
theorem lifted_cp_column {b lam : ℝ} {c : ℂ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) [NoCancel b lam] (hc : ‖c‖<1)
    (η : ProbabilityMeasure PhaseSpace) (stat : η ∈ stationaryLaws b) (erg : Ergodic phaseShift (η : Measure PhaseSpace)) :
    let N (n : ℕ) := ⌊(Real.log 2/Real.log b)*n⌋₊
    let len (n : ℕ) := n*n-1
    let P₀ := intervalSourceLaw (η : Measure PhaseSpace)
    let P := P₀.prod (gridShiftLaw 4)
    let M := (windowDepthLaw len).prod P
    let s (p : LiftedSource) := parentObservation b 0 p.1
    let o (p : LiftedSource) : Fin 4 → ℝ := fun i => unitRep (p.2 i)
    let u (p : LiftedSource) := liftedSample b lam c p.1
    let ws (n : ℕ) (p : LiftedSource) := prefixGraphState b (N n) p.1
    let mark (p : LiftedSource) : LiftedMark := ((s p, o p), u p)
    let z := mark ∘ Prod.snd
    let Y n := sampledWindowPair P len s o u (ws n) n
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      (∀ᵐ x ∂P₀, Tendsto (fun r : ℝ => Real.log ((parentHeightKernel hb hs h1 (parentObservation b 0 x)).real
        (Metric.ball (sampledHeight b lam x) r))/Real.log r) (𝓝[>] 0) (𝓝 t)) ∧
      ∃ (k : ℕ → ℕ) (Q : Kernel _ (HPair 3)),
      StrictMono k ∧ IsMarkovKernel Q ∧ MarkedSampleLimit M z Y k Q ∧
      (∀ᵐ q ∂M.map z, DyadicCP (Q q) ∧ ∀ᵐ p ∂Q q, p.2 ∉ rationalCubeFaces 4 ∧ p.1.val (rationalCubeFaces 4)=0) ∧
      Real.log 2 ≤ ∫ p, dyadicEntropy 1 p.2.1 ∂(M.map z ⊗ₘ Q) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, (∫ p, hColumnSliceDeficit t m l p.2 ∂(M.map z ⊗ₘ Q)) ≤ ε := by
  intro N len P₀ P M s o u ws mark z Y
  obtain ⟨k,Q,mk,mQ,lim,prop,mean⟩ := lifted_cp_entropy_ge_one_bit (c := c) hb hs h1 hc η stat erg
  obtain ⟨t,tp,t1,hr,col⟩ := lifted_column_deficit (c := c) hb hs h1 hc η stat erg
  letI := mQ
  refine ⟨t,tp,t1,hr,k,Q,mk,mQ,lim,prop,mean,?_⟩
  have ms : Measurable s := (measurable_parentObservation b 0).comp measurable_fst
  have ma : Measurable o := measurable_gridOrigin4
  have mu : Measurable u := (measurable_liftedSample hb hs h1 hc).comp measurable_fst
  have mw (n : ℕ) : Measurable (ws n) :=
    (((measurable_parentObservation b (N n)).prodMk ((prefixInputOrigin_wholePast b (N n)).mono
      (wholePast_le b (N n)) le_rfl))).comp measurable_fst
  have mz : Measurable z := ((ms.prodMk ma).prodMk mu).comp measurable_snd
  have my n : Measurable (Y n) := (selected_cell_pair P len ms ma mu (mw n) n).1
  have cmp (n j : ℕ) : N n ≤ heightPrefixDepth lam (n+j) := by
    have lp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hs
    have li := (one_lt_inv₀ lp).2 h1
    have ib : lam⁻¹≤b := by simpa using (inv_le_inv₀ lp (inv_pos.mpr (zero_lt_one.trans hb))).2 hs.le
    apply Nat.floor_mono
    apply mul_le_mul (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (Real.log_pos li)
      (Real.log_le_log (inv_pos.mpr lp) ib)) (by exact_mod_cast Nat.le_add_right n j) (Nat.cast_nonneg _)
      (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos li).le)
  intro ε hp
  filter_upwards [col (ε/2) (half_pos hp)] with l hl
  intro m
  have conv := lim.h_column_deficit M mz my prop tp.le m l
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hl m)
  have far : ∀ᶠ i in atTop, K0 ≤ k i := mk.tendsto_atTop.eventually_ge_atTop K0
  have ev : ∀ᶠ i in atTop, (∫ x, hColumnSliceDeficit t m l (Y (k i) x) ∂M) ≤ ε/2 := by
    filter_upwards [far] with i hi
    let n := k i
    have bound p : ‖hColumnSliceDeficit (a := 3) t m l p‖≤t := by
      have z := hColumnSliceDeficit_bounds (a := 3) tp.le m l p
      simpa only [Real.norm_eq_abs,abs_of_nonneg z.1] using z.2
    have avg := sampled_window_mean_test P len ms ma mu (mw n) n _ (measurable_hColumnSliceDeficit (a := 3) t m l) t bound
    change (∫ x, hColumnSliceDeficit t m l (Y n x) ∂M) ≤ _
    rw [avg]
    let data x := ((s x,o x),ws n x)
    have each (j : ℕ) : (∫ x, hColumnSliceDeficit (a := 3) t m l (cellWindowPair P data o u (n+j) x) ∂P) ≤ ε/2 := by
      have cell (x : LiftedSource) : translatedCell (o x) (u x) (n+j)=translatedCell 0 (liftedPoint b lam c x) (n+j) := by
        funext i; simp [translatedCell,liftedPoint,u,o,gridOrigin4]
      have point (x : LiftedSource) : translatedCellPoint (o x) (u x) (n+j)=
          translatedCellPoint 0 (liftedPoint b lam c x) (n+j) := by
        funext i; apply Subtype.ext; simp [translatedCellPoint,liftedPoint,u,o,gridOrigin4]
      unfold cellWindowPair; simp_rw [cell,point]
      exact hK0 (n+j) (hi.trans (Nat.le_add_right _ _)) (N n) (cmp n j)
    have avgb := Finset.sum_le_sum (s := Finset.range (len n+1)) (fun j _ => each j)
    have size : 0<((len n+1:ℕ):ℝ) := by positivity
    rw [←div_eq_inv_mul]; apply (div_le_iff₀ size).2
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm (ε/2)] using avgb
  exact (le_of_tendsto conv ev).trans (half_le_self hp.le)

end Takagi.Prof