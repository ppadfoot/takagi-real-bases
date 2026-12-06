import Takagi.PrefixEntropyWindow
import Takagi.WindowInformation

/-! Conditional sampling of the planar graph after adjoining the independent
grid shift. Compute the mean information of the actual half-open cell
from the fixed-shift prefix entropies, retaining the original parent. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- All information visible at a given time is still visible at the next time.
Dropping the latest label also requires reconstructing the previous phase. -/
theorem wholePast_le_next {b : ℝ} (hb : b ≠ 0) (j : ℤ) :
    wholePast b j ≤ wholePast b (j+1) := by
  apply iSup_le
  intro n
  let m := wholePast b (j+1)
  have obs : Measurable[m] (finiteObservation b (j+1) (n+1)) :=
    Measurable.of_comap_le (show pastFiltration b (j+1) (n+1) ≤ m from le_iSup _ _)
  let last : Fin (n+1) := Fin.last n
  have start : j+1-((n+1:ℕ):ℤ)=j-n := by push_cast; ring
  have digit : Measurable[m] (timeDigit b j) := by
    have h := ((measurable_pi_apply last).comp obs.snd).fst
    simpa [finiteObservation,trajectoryLabel,last,start] using h
  have cut : Measurable[m] (timeCut b j) := by
    have h := unitRep_preserving.measurable.comp ((measurable_pi_apply n).comp obs.fst.snd)
    change Measurable[m] (fun z : IntervalSource => unitRep (futureDrivers b (j+1-((n+1:ℕ):ℤ)) z.2 (n+1))) at h
    simpa only [start,futureDrivers_cut,sub_add_cancel] using h
  have off : Measurable[m] (timeOffset b j) :=
    ((measurable_of_countable (f := ((↑) : ℤ → ℝ))).comp digit).sub cut
  have ph : Measurable[m] (timePhase b j) := by
    have term : Measurable[m] (timePhase b (j+1)) := obs.fst.fst
    have eq (z : IntervalSource) (i : ℤ) : timePhase b j z i =
        timePhase b (j+1) z (i-1) - ((b^(i-1)*timeOffset b j z : ℝ) : PhaseCircle) := by
      rw [(time_branch hb j z).2]
      change _ = (timePhase b j z (i-1+1)+_) - _
      rw [sub_add_cancel]; exact (add_sub_cancel_right _ _).symm
    exact measurable_pi_lambda _ fun i => by
      simp_rw [eq]
      exact ((measurable_pi_apply _).comp term).sub
        ((AddCircle.continuous_mk' 1).measurable.comp (measurable_const.mul off))
  change MeasurableSpace.comap (finiteObservation b j n) _ ≤ m
  apply Measurable.comap_le
  apply Measurable.prodMk
  · apply ph.prodMk
    have h := obs.fst.snd
    simpa only [finiteObservation,wordParameter,start] using h
  · apply measurable_pi_lambda; intro i
    have h := (measurable_pi_apply (Fin.castSucc i)).comp obs.snd
    simpa only [finiteObservation,start,Fin.coe_castSucc] using h

/-- A fixed initial mark can be retained when disintegrating at any later
prefix. This covers the full initial parent, including its interval endpoints. -/
theorem wholePast_zero_le_prefix {b : ℝ} (hb : b ≠ 0) (n : ℕ) :
    wholePast b 0 ≤ wholePast b (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (wholePast_le_next hb n)

/-- After adjoining an independent experiment, any measured record which
retains the original state has the original conditional sampling law. The
output may then depend measurably on the record. -/
theorem independent_record_joint {Ω G S T X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure G) [IsProbabilityMeasure ν]
    {s : Ω → S} {x : Ω → X} (ms : Measurable s) (mx : Measurable x)
    (κ : Kernel S X) [IsMarkovKernel κ]
    (joint : μ.map (fun p => (s p,x p))=μ.map s ⊗ₘ κ)
    {record : S × G → T} (md : Measurable record) {readState : T → S} (mr : Measurable readState)
    (recover : ∀ q : S × G, readState (record q)=q.1)
    {out : T × X → Y} (mo : Measurable out) :
    let data (p : Ω × G) := record (s p.1,p.2)
    let P := μ.prod ν
    P.map (fun p => (data p,out (data p,x p.1))) =
      P.map data ⊗ₘ observableKernel (κ.comap readState mr) out mo := by
  intro data P
  have md' : Measurable data := md.comp ((ms.comp measurable_fst).prodMk measurable_snd)
  apply observableKernel_joint P (P.map data) (κ.comap readState mr) data (fun p => x p.1) md' (mx.comp measurable_fst) _ out mo
  let ℓ := κ.comap readState mr
  ext U mU
  have mU' : MeasurableSet ((fun p : Ω × G => (data p,x p.1)) ⁻¹' U) :=
    (md'.prodMk (mx.comp measurable_fst)) mU
  have mp : Measurable (fun p : Ω × G => (data p,x p.1)) := md'.prodMk (mx.comp measurable_fst)
  change P.map (fun p : Ω × G => (data p,x p.1)) U = (P.map data ⊗ₘ ℓ) U
  rw [Measure.map_apply mp mU,Measure.compProd_apply mU]
  have mm := Kernel.measurable_kernel_prodMk_left (κ := ℓ) mU
  rw [lintegral_map mm md']
  change (μ.prod ν) _ = ∫⁻ p, ℓ (data p) (Prod.mk (data p) ⁻¹' U) ∂μ.prod ν
  rw [Measure.prod_apply_symm mU',lintegral_prod_symm' (fun p : Ω × G => ℓ (data p) (Prod.mk (data p) ⁻¹' U)) (mm.comp md')]
  apply lintegral_congr; intro g
  let h (p : S × X) := (record (p.1,g),p.2)
  have mh : Measurable h := (md.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  have J := congrArg (fun m : Measure (S × X) => m (h ⁻¹' U)) joint
  change (μ.map (fun p => (s p,x p))) (h ⁻¹' U) = (μ.map s ⊗ₘ κ) (h ⁻¹' U) at J
  rw [Measure.map_apply (ms.prodMk mx) (mh mU),Measure.compProd_apply (mh mU),
      lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := κ) (mh mU)) ms] at J
  refine J.trans (lintegral_congr fun p => ?_)
  change κ (s p) _ = κ (readState (record (s p,g))) _
  rw [recover]; rfl

def planarCoordinates (p : ℝ × ℝ) (i : Fin 2) := if i=0 then p.1 else p.2

theorem measurable_planarCoordinates : Measurable planarCoordinates := by
  apply measurable_pi_lambda; intro i
  by_cases h : i=0 <;> simp only [planarCoordinates,h,if_true,if_false] <;> fun_prop

def planarSample (b lam : ℝ) (z : IntervalSource) : Fin 2 → ℝ :=
  planarCoordinates (timeInput 0 z,sampledHeight b lam z)

def planarGridOrigin (g : Fin 2 → PhaseCircle) (i : Fin 2) := unitRep (g i)

theorem measurable_planarGridOrigin : Measurable planarGridOrigin := measurable_pi_lambda _ fun i =>
  unitRep_preserving.measurable.comp (measurable_pi_apply i)

abbrev PlanarPrefixRecord := (ParentObservation × (Fin 2 → ℝ)) × PrefixGraphState

def planarPrefixRecord (b : ℝ) (N : ℕ) (p : IntervalSource × (Fin 2 → PhaseCircle)) : PlanarPrefixRecord :=
  ((parentObservation b 0 p.1,planarGridOrigin p.2),prefixGraphState b N p.1)

/-- The shifted graph law remains valid after retaining any terminal-past observable. -/
theorem random_grid_mark_condDistrib {S : Type*} [MeasurableSpace S] {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (N : ℕ) (mark : IntervalSource → S) (hm : Measurable[wholePast b N] mark) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let data (p : IntervalSource × (Fin 2 → PhaseCircle)) := ((mark p.1,planarGridOrigin p.2),prefixGraphState b N p.1)
    let V (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarSample b lam p.1-planarGridOrigin p.2
    ∀ᵐ p ∂P, condDistrib V data P (data p) =
      (prefixGraphMeasure b lam N (prefixGraphState b N p.1)).map (fun q => planarCoordinates q-planarGridOrigin p.2) := by
  intro P data V
  let P₀ := intervalSourceLaw (μ : Measure PhaseSpace)
  let s (z : IntervalSource) := (parentObservation b N z,(prefixInputOrigin b N z,mark z))
  let point (z : IntervalSource) := (timeInput 0 z,sampledHeight b lam z)
  have joint := prefix_graph_marked_joint hb hs h1 μ hμ N _ hm
  let recd (q : (ParentObservation × (ℝ × S)) × (Fin 2 → PhaseCircle)) : (S × (Fin 2 → ℝ)) × PrefixGraphState :=
    ((q.1.2.2,planarGridOrigin q.2),(q.1.1,q.1.2.1))
  let back (q : (S × (Fin 2 → ℝ)) × PrefixGraphState) := (q.2.1,(q.2.2,q.1.1))
  let out (q : ((S × (Fin 2 → ℝ)) × PrefixGraphState) × (ℝ × ℝ)) := planarCoordinates q.2-q.1.1.2
  have mr : Measurable recd := (measurable_fst.snd.snd.prodMk (measurable_planarGridOrigin.comp measurable_snd)).prodMk
    (measurable_fst.fst.prodMk measurable_fst.snd.fst)
  have mb : Measurable back := measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst.fst)
  have mo : Measurable out := (measurable_planarCoordinates.comp measurable_snd).sub measurable_fst.fst.snd
  have mx : Measurable point := (timeInput_measurable 0).prodMk (measurable_sampledHeight hb hs h1)
  have ms : Measurable s := (measurable_parentObservation b N).prodMk
    (((prefixInputOrigin_wholePast b N).mono (wholePast_le b N) le_rfl).prodMk (hm.mono (wholePast_le b N) le_rfl))
  have J := independent_record_joint P₀ (gridShiftLaw 2) ms mx _ joint mr mb (fun _ => rfl) mo
  have md : Measurable data := mr.comp ((ms.comp measurable_fst).prodMk measurable_snd)
  have mv : Measurable V := mo.comp (md.prodMk (mx.comp measurable_fst))
  have eq := condDistrib_ae_eq_of_measure_eq_compProd md mv _ J
  exact (ae_of_ae_map md.aemeasurable eq).mono fun _ e => e.symm

/-- Conditional distribution of the very observation entering the random-grid
CP theorem, given the initial state, independent grid translation and prefix.
The only operation on the fixed-grid graph law is translation of coordinates. -/
theorem random_grid_prefix_condDistrib {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (N : ℕ) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let data := planarPrefixRecord b N
    let V (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarSample b lam p.1-planarGridOrigin p.2
    ∀ᵐ p ∂P, condDistrib V data P (data p) =
      (prefixGraphMeasure b lam N (prefixGraphState b N p.1)).map (fun q => planarCoordinates q-planarGridOrigin p.2) :=
  random_grid_mark_condDistrib hb hs h1 μ hμ N (parentObservation b 0)
    ((parentObservation_wholePast b 0).mono (wholePast_zero_le_prefix (zero_lt_one.trans hb).ne' N) le_rfl)

/-- For an observation visiting finitely many cells almost surely, its
expected realised information is its mean conditional Shannon entropy. -/
theorem finite_conditional_information {Ω S X J : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {u : Ω → X}
    (ms : Measurable s) (mu : Measurable u) {f : X → J} (mf : Measurable f)
    (A : Finset J) (rangeA : ∀ᵐ z ∂μ, f (u z) ∈ A) :
    let κ := condDistrib u s μ
    let I (z : Ω) := -Real.log ((κ (s z)).real (f ⁻¹' {f (u z)}))
    Integrable I μ ∧ Integrable (fun z => observationEntropy (κ (s z)) f) μ ∧
      (∫ z, I z ∂μ) = ∫ z, observationEntropy (κ (s z)) f ∂μ := by
  classical
  intro κ I
  let D (j : J) := f ⁻¹' {j}
  have md j : MeasurableSet (D j) := mf (measurableSet_singleton j)
  let c (j : J) (a : S) := -Real.log ((κ a).real (D j))
  have mc j : Measurable (c j) := (Real.measurable_log.comp (κ.measurable_coe (md j)).ennreal_toReal).neg
  let F (j : J) (p : S × X) := (D j).indicator (fun _ => c j p.1) p.2
  have mF j : Measurable (F j) := (mc j).comp measurable_fst |>.piecewise (measurable_snd (md j)) measurable_const
  have joint : μ.map (fun p => (s p,u p)) = μ.map s ⊗ₘ κ := (compProd_map_condDistrib (X := s) mu.aemeasurable (μ := μ)).symm
  have it (j : J) : Integrable (F j) (μ.map (fun x => (s x,u x))) := by
    rw [joint]
    apply (Measure.integrable_compProd_iff (mF j).aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (fun a => ?_),?_⟩
    · change Integrable ((D j).indicator (fun _ => c j a)) (κ a)
      exact (integrable_const _).indicator (md j)
    have val (a : S) : (∫ y, ‖F j (a,y)‖ ∂κ a) = (κ a).real (D j) * ‖c j a‖ := by
      change (∫ y, ‖(D j).indicator (fun _ => c j a) y‖ ∂κ a) = _
      simp only [norm_indicator_eq_indicator_norm,integral_indicator (md j),setIntegral_const,smul_eq_mul,Measure.real]
    simp_rw [val]
    apply (integrable_const (1:ℝ)).mono' (((κ.measurable_coe (md j)).ennreal_toReal.mul (mc j).norm).aestronglyMeasurable)
    apply Eventually.of_forall; intro a
    let p := (κ a).real (D j)
    have h0 : 0≤p := measureReal_nonneg
    have h1 : p≤1 := (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one
    have hc : 0≤c j a := neg_nonneg.mpr (Real.log_nonpos h0 h1)
    change ‖p * ‖c j a‖‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 (norm_nonneg _)),Real.norm_eq_abs,abs_of_nonneg hc]
    change p * -Real.log p ≤ 1
    by_cases h : p=0
    · simp [h]
    · have hp := Real.log_le_self (inv_nonneg.mpr h0)
      rw [Real.log_inv] at hp
      exact (mul_le_mul_of_nonneg_left hp h0).trans_eq (mul_inv_cancel₀ h)
  let L (p : S × X) := c (f p.2) p.1
  have ml : Measurable L := by
    let coll (q : S × J) := c q.2 q.1
    have mcoll : Measurable coll := measurable_from_prod_countable (fun j => mc j)
    exact mcoll.comp (measurable_fst.prodMk (mf.comp measurable_snd))
  have ss := integrable_finset_sum A (fun j _ => it j)
  have msu := ms.prodMk mu
  have eq : (fun z => ∑ j ∈ A, F j (s z,u z)) =ᵐ[μ] I := rangeA.mono fun z hz => by
    simp [F,D,c,Set.indicator,Finset.sum_ite_eq',hz,I]
  have pull := (integrable_map_measure ss.aestronglyMeasurable msu.aemeasurable).1 ss
  have ii : Integrable I μ := pull.congr eq
  have jointIt : Integrable L (μ.map (fun x => (s x,u x))) :=
    (integrable_map_measure ml.aestronglyMeasurable msu.aemeasurable).2 ii
  have av := jointIt.integral_condDistrib ms.aemeasurable mu.aemeasurable
  have ce := condExp_prod_ae_eq_integral_condDistrib' ms mu.aemeasurable jointIt
  exact ⟨ii,av,(integral_condExp ms.comap_le).symm.trans (integral_congr_ae ce)⟩
theorem measurable_planarSample {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1) :
    Measurable (planarSample b lam) := measurable_planarCoordinates.comp
  ((timeInput_measurable 0).prodMk (measurable_sampledHeight hb hs h1))

theorem measurable_planarPrefixRecord (b : ℝ) (N : ℕ) : Measurable (planarPrefixRecord b N) :=
  (((measurable_parentObservation b 0).comp measurable_fst).prodMk (measurable_planarGridOrigin.comp measurable_snd)).prodMk
    (((measurable_parentObservation b N).prodMk ((prefixInputOrigin_wholePast b N).mono (wholePast_le b N) le_rfl)).comp measurable_fst)

/-- At every endpoint the expected original-cell information under the
independent random grid equals the grid average of the fixed-shift prefix
entropies. The half-open cells are identified even at their boundaries. -/
theorem random_grid_prefix_information {b lam : ℝ} (hb : 1<b) (hs : b⁻¹<lam) (h1 : lam<1)
    (μ : ProbabilityMeasure PhaseSpace) (hμ : μ ∈ stationaryLaws b) (N j : ℕ) :
    let P := (intervalSourceLaw (μ : Measure PhaseSpace)).prod (gridShiftLaw 2)
    let v (p : IntervalSource × (Fin 2 → PhaseCircle)) := planarSample b lam p.1-planarGridOrigin p.2
    let I := prefixCellInformation P (planarPrefixRecord b N) 0 v j
    let h := ((2:ℝ)⁻¹)^j
    let H (g : Fin 2 → PhaseCircle) := prefixGridEntropy b lam μ N (planarGridOrigin g 0) (planarGridOrigin g 1) h
    Integrable I P ∧ Integrable H (gridShiftLaw 2) ∧ (∫ p, I p ∂P) = ∫ g, H g ∂gridShiftLaw 2 := by
  intro P v I h H
  let data := planarPrefixRecord b N
  let f (y : Fin 2 → ℝ) := translatedCell 0 y j
  have md := measurable_planarPrefixRecord b N
  have mv : Measurable v := ((measurable_planarSample hb hs h1).comp measurable_fst).sub (measurable_planarGridOrigin.comp measurable_snd)
  have mf : Measurable f := (translated_cell_measurable (a := fun _ : Fin 2 → ℝ => 0) (u := id) measurable_const measurable_id j).1
  obtain ⟨R,Rp,bound⟩ := torus_unit_bound hb hs h1
  let A := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc ⌊(2:ℝ)^j*(-R-2)⌋ ⌊(2:ℝ)^j*(R+2)⌋)
  have vis (p : IntervalSource × (Fin 2 → PhaseCircle)) : f (v p) ∈ A := by
    apply Fintype.mem_piFinset.2; intro i
    have X := (unitRep_spec (p.1.2 0)).1
    change 0 ≤ timeInput 0 p.1 ∧ timeInput 0 p.1<1 at X
    have Y : |sampledHeight b lam p.1| ≤ R := bound _ _ ⟨X.1,X.2.le⟩
    have G := (unitRep_spec (p.2 i)).1
    change 0 ≤ planarGridOrigin p.2 i ∧ planarGridOrigin p.2 i < 1 at G
    have bb : -R-2 ≤ v p i ∧ v p i ≤ R+2 := by
      change _ ≤ (if i=0 then timeInput 0 p.1 else sampledHeight b lam p.1)-planarGridOrigin p.2 i ∧
        (if i=0 then timeInput 0 p.1 else sampledHeight b lam p.1)-planarGridOrigin p.2 i ≤ _
      rcases abs_le.1 Y with ⟨yl,yu⟩
      by_cases e : i=0
      · subst i; simp only [if_true]; constructor <;> linarith [X.1,X.2,G.1,G.2]
      · simp only [e,if_false]; constructor <;> linarith [G.1,G.2]
    have zp : 0 ≤ (2:ℝ)^j := by positivity
    change ⌊(2:ℝ)^j * (v p i-(0 : Fin 2 → ℝ) i)⌋ ∈ Finset.Icc _ _
    simp only [Pi.zero_apply,sub_zero]
    exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_left bb.1 zp),Int.floor_le_floor (mul_le_mul_of_nonneg_left bb.2 zp)⟩
  obtain ⟨ii,ie,av⟩ := finite_conditional_information P md mv mf A (Eventually.of_forall vis)
  let B (p : IntervalSource × (Fin 2 → PhaseCircle)) := observationEntropy
    (prefixGraphMeasure b lam N (prefixGraphState b N p.1))
    (fun q => (scalarGridIndex (planarGridOrigin p.2 0) h q.1,scalarGridIndex (planarGridOrigin p.2 1) h q.2))
  have eq := (random_grid_prefix_condDistrib hb hs h1 μ hμ N).mono (fun p law => show
      observationEntropy (condDistrib v data P (data p)) f = B p from by
    rw [law,observationEntropy_map _ (measurable_planarCoordinates.sub measurable_const) mf]
    apply integral_congr_ae; apply Eventually.of_forall; intro q
    have value (w : ℝ × ℝ) (i : Fin 2) :
        f (planarCoordinates w-planarGridOrigin p.2) i =
        scalarGridIndex (planarGridOrigin p.2 i) h (planarCoordinates w i) := by
      change ⌊(2:ℝ)^j*((planarCoordinates w i-planarGridOrigin p.2 i)-0)⌋ = ⌊_/((2:ℝ)⁻¹)^j⌋
      rw [inv_pow,div_inv_eq_mul,sub_zero,mul_comm]
    have cells : ((f ∘ fun w => planarCoordinates w-planarGridOrigin p.2) ⁻¹' {f (planarCoordinates q-planarGridOrigin p.2)}) =
        ((fun w : ℝ × ℝ => (scalarGridIndex (planarGridOrigin p.2 0) h w.1,scalarGridIndex (planarGridOrigin p.2 1) h w.2)) ⁻¹'
         {(scalarGridIndex (planarGridOrigin p.2 0) h q.1,scalarGridIndex (planarGridOrigin p.2 1) h q.2)}) := by
      ext w
      change f (planarCoordinates w-planarGridOrigin p.2)=f (planarCoordinates q-planarGridOrigin p.2) ↔ _
      constructor
      · intro same
        exact Prod.ext (by simpa [value,planarCoordinates] using congrFun same 0)
          (by simpa [value,planarCoordinates] using congrFun same 1)
      · intro same
        change (_,_) = (_,_) at same
        funext i; fin_cases i
        · simpa [value,planarCoordinates] using congrArg Prod.fst same
        · simpa [value,planarCoordinates] using congrArg Prod.snd same
    exact congrArg (fun U : Set (ℝ × ℝ) => -Real.log ((prefixGraphMeasure b lam N (prefixGraphState b N p.1)).real U)) cells)
  have ib : Integrable B P := ie.congr eq
  refine ⟨ii,ib.integral_prod_right,av.trans ((integral_congr_ae eq).trans ?_)⟩
  exact integral_prod_symm B ib

end Takagi
