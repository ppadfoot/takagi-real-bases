import Takagi.LiftedMean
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
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- The part of the complex coordinate fixed by the first `N` pieces. -/
def pastD (b lam : ℝ) (c : ℂ) (N : ℕ) (z : IntervalSource) : ℂ :=
  ∑ i ∈ Finset.range N, ((lam:ℂ)*c)^i * (((-1:ℝ)^(timePiece b i z) : ℝ) : ℂ)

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
    ((measurable_of_countable (fun j : ℤ => (-1:ℝ)^j)).comp mp))

theorem tentSlope_circle {x y : ℝ} (h : (x : PhaseCircle) = (y : PhaseCircle)) : tentSlope x = tentSlope y := by
  obtain ⟨k, hk⟩ := circle_lifts_int h
  unfold tentSlope
  rw [hk, floor_two_add_int, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

theorem phase_level_circle (b : ℝ) (j : ℤ) (z : IntervalSource) (n : ℕ) :
    ((phaseLift (timePhase b j z n) + b^n * timeInput j z : ℝ) : PhaseCircle) = z.1 (n + j) := by
  rw [AddCircle.coe_add, (phaseLift_spec _).2]
  simp only [timePhase, Pi.sub_apply, translationOrbit, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zpow_natCast]
  abel

theorem piece_circle (b : ℝ) (n : ℕ) (z : IntervalSource) :
    ((unitRep (timePhase b n z 0) + timeInput n z : ℝ) : PhaseCircle) = z.1 n := by
  rw [AddCircle.coe_add, (unitRep_spec _).2]
  simp only [timePhase, Pi.sub_apply, translationOrbit, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zpow_zero, one_mul,
    zero_add]
  abel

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
    rfl
  · rw [← tsum_mul_left]
    apply tsum_congr; intro j
    have e1 := phase_level_circle b 0 z (j+N)
    have e2 := phase_level_circle b N z j
    have e3 : (((j+N:ℕ):ℤ) + 0) = (j:ℤ) + (N:ℤ) := by push_cast; ring
    rw [e3] at e1
    change A^(j+N) * (tentSlope (phaseLift (timePhase b 0 z ((j+N:ℕ):ℤ)) + b^(j+N) * timeInput 0 z) : ℂ) =
      A^N * (A^j * (tentSlope (phaseLift (timePhase b N z j) + b^j * timeInput N z) : ℂ))
    rw [tentSlope_circle (e1.trans e2.symm), pow_add]; ring

/-- Auxiliary record: grid origin, prefix graph state and the past part of `D`. -/
abbrev AuxRecord := (Fin 4 → ℝ) × (PrefixGraphState × ℂ)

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

end Takagi
