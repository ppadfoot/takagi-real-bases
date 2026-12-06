import Takagi.CountablePieces
import Takagi.StateProjection

/-! The projected entropy estimate in §3 for a countable affine-piece
model, on the very same marked limit of the original unrestricted cells. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb

/-- At every center the slope is selected using its piece. Exact dimension
is assumed only for the scalar image of the original source conditional
on the state and piece. The conclusion estimates the unrestricted marked
CP-window laws. The subsequence is supplied by the lower-bound construction. -/
theorem marked_piece_projection_upper {Ω S W I : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace W] [MeasurableSpace I] [MeasurableSingletonClass I] [StandardBorelSpace I] [Countable I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {a u : Ω → Fin 2 → ℝ} {w : ℕ → Ω → W}
    (ms : Measurable s) (ma : Measurable a) (mu : Measurable u) (mw : ∀ n, Measurable (w n))
    {label : ((S × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) → I} (ml : Measurable label)
    {θ : S × I → ℝ} (mθ : Measurable θ) (κ : Kernel (S × I) ℝ) [IsMarkovKernel κ]
    {R t : ℝ} (hR : 0 ≤ R) (supp : ∀ v, ∀ᵐ y ∂κ v, y ∈ Icc (-R) R) (t1 : t ≤ 1) :
    let mark x := ((s x,a x),u x)
    let jointState x := (s x,label (mark x))
    let out x := planarForm (θ (jointState x)) (u x)
    μ.map (fun x => (jointState x,out x)) = μ.map jointState ⊗ₘ κ →
    (∀ᵐ x ∂μ, Tendsto (fun r : ℝ => Real.log ((κ (jointState x)).real (ball (out x) r)) / Real.log r) (𝓝[>] 0) (𝓝 t)) →
    let len (n : ℕ) := n*n-1
    let M := (windowDepthLaw len).prod μ
    let z := mark ∘ Prod.snd
    let Y n := sampledWindowPair μ len s a u (w n) n
    ∀ {k : ℕ → ℕ} {Q : Kernel _ PlanarPair} [IsMarkovKernel Q], StrictMono k → MarkedSampleLimit M z Y k Q →
      ∀ l : ℕ, (∫ p, projectedInformation l (θ (p.1.1.1,label p.1)) p.2.1 * depthCost l ∂(M.map z ⊗ₘ Q)) ≤ t * depthCost (l+1) + 5 := by
  intro mark st out joint rate len M z Y k Q _ mono lim l
  let V n := sampledWindowPair μ len st a u (w n) n
  let r (n : ℕ) (p : (ℕ → ℕ) × Ω) := n+p.1 n
  let lab (p : (ℕ → ℕ) × Ω) := label (mark p.2)
  let A (p : (ℕ → ℕ) × Ω) := θ (st p.2)
  let D n := dyadicWindowData (s ∘ Prod.snd) (a ∘ Prod.snd) (u ∘ Prod.snd) (w n ∘ Prod.snd) (r n)
  let D' n := dyadicWindowData (st ∘ Prod.snd) (a ∘ Prod.snd) (u ∘ Prod.snd) (w n ∘ Prod.snd) (r n)
  let v n (p : (ℕ → ℕ) × Ω) := translatedCellPoint (a p.2) (u p.2) (r n p)
  let P n p := (conditionalWindowPair M (fun x => (D n x,lab x)) (v n) p).1
  have mm : Measurable mark := (ms.prodMk ma).prodMk mu
  have mst : Measurable st := ms.prodMk (ml.comp mm)
  have mA : Measurable A := (mθ.comp mst).comp measurable_snd
  have mr n : Measurable (r n) := measurable_const.add ((measurable_pi_apply n).comp measurable_fst)
  have md n : Measurable (D n) := ((ms.prodMk ma).comp measurable_snd).prodMk (((mr n).prodMk
    (measurable_translatedCell_at_depth (ma.comp measurable_snd) (mu.comp measurable_snd) (mr n))).prodMk ((mw n).comp measurable_snd))
  have mlab : Measurable lab := (ml.comp mm).comp measurable_snd
  have equal n : ∀ᵐ p ∂M, P n p = (V n p).1 := by
    let Remainder := (ℕ × (Fin 2 → ℤ)) × W
    let Vec := Fin 2 → ℝ
    let f (q : ((S × Vec) × Remainder) × I) := (((q.1.1.1,q.2),q.1.1.2),q.1.2)
    let g (q : ((S × I) × Vec) × Remainder) := (((q.1.1.1,q.1.2),q.2),q.1.1.2)
    have mf : Measurable f := by dsimp [f]; fun_prop
    have mg : Measurable g := by dsimp [g]; fun_prop
    have md' : Measurable (D' n) := mf.comp ((md n).prodMk mlab)
    have mv : Measurable (v n) := (selected_cell_pair μ len ms ma mu (mw n) n).1.snd
    have E := same_data_law M ((md n).prodMk mlab) md' mv mf mg (fun _ => rfl) (fun _ => rfl)
    exact E.mono (fun p h => Subtype.ext h.symm)
  let L := depthCost (l+1)
  have cost (j : ℕ) : depthCost j = ((j+1:ℕ):ℝ)*Real.log 2 := by simp [depthCost,Real.log_pow,Real.log_inv]
  have lp : 0 < L := by dsimp [L]; rw [cost]; positivity
  let F n p := projectedInformation (l+1) (A p) (Y n p).1
  let G n p := projectedInformation (l+1) (A p) (V n p).1
  have excess : Tendsto (fun n => ∫ p, max 0 ((F n p - G n p)*L) ∂M) atTop (𝓝 0) := by
    have H := forget_window_label M (ms.comp measurable_snd) (ma.comp measurable_snd) (mu.comp measurable_snd)
      (w := fun n => w n ∘ Prod.snd) (fun n => (mw n).comp measurable_snd) mr (fun n p => Nat.le_add_right n _) ml mA (l+1)
    apply H.congr'; apply Eventually.of_forall; intro n
    apply integral_congr_ae; filter_upwards [equal n] with p h; exact congrArg
      (fun η => max 0 ((F n p-projectedInformation (l+1) (A p) η)*L)) h
  have ig n : Integrable (G n) M := by
    apply (integrable_const (1:ℝ)).mono' (((measurable_projectedInformation _).comp
      (mA.prodMk (selected_cell_pair μ len mst ma mu (mw n) n).1.fst)).aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      have h := projectedInformation_bounds (l+1) (A p) (V n p).1
      change ‖projectedInformation (l+1) (A p) (V n p).1‖ ≤ 1
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have iF n : Integrable (F n) M := by
    apply (integrable_const (1:ℝ)).mono' (((measurable_projectedInformation _).comp
      (mA.prodMk (selected_cell_pair μ len ms ma mu (mw n) n).1.fst)).aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      have h := projectedInformation_bounds (l+1) (A p) (Y n p).1
      change ‖projectedInformation (l+1) (A p) (Y n p).1‖ ≤ 1
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have total n : (∫ p, F n p*L ∂M) ≤ (∫ p, G n p*L ∂M) + ∫ p, max 0 ((F n p - G n p)*L) ∂M := by
    have ih := ((iF n).sub (ig n)).mul_const L
    have im : Integrable (fun p => max 0 ((F n p-G n p)*L)) M := (integrable_zero _ _ _).sup ih
    rw [←integral_add ((ig n).mul_const L) im]
    apply integral_mono ((iF n).mul_const L) (((ig n).mul_const L).add im)
    intro p; change F n p*L ≤ G n p*L + max 0 ((F n p-G n p)*L)
    linarith only [le_max_right 0 ((F n p-G n p)*L)]
  apply lim.variable_projected_upper M (mm.comp measurable_snd) (fun n => (selected_cell_pair μ len ms ma mu (mw n) n).1)
    (mθ.comp (measurable_fst.fst.prodMk ml))
  intro ε ep
  have cap := recorded_direction_window_upper μ mst ma mu mw mθ κ joint hR supp t1 rate (l+1) (ε/(2*L)) (by positivity)
  have small := excess.eventually_lt_const (half_pos ep)
  filter_upwards [mono.tendsto_atTop.eventually cap,mono.tendsto_atTop.eventually small] with n hn en
  have b := total (k n)
  rw [integral_mul_const] at b
  have q := mul_le_mul_of_nonneg_right hn lp.le
  change _ ≤ (t + 5 / (((l+1+1:ℕ):ℝ)*Real.log 2) + ε/(2*L))*L at q
  rw [←cost (l+1)] at q
  have simpQ : (t + 5/L + ε/(2*L))*L = t*L+5+ε/2 := by field_simp [lp.ne']; ring
  rw [simpQ] at q
  change (∫ p, F (k n) p*L ∂M) ≤ t*L + 5 + ε
  rw [integral_mul_const]
  change (∫ p, G (k n) p ∂M)*L ≤ t*L+5+ε/2 at q
  rw [integral_mul_const] at b
  linarith only [b,q,en]

end Takagi
