import Takagi.HProjection
import Takagi.PieceWindowLimit

/-! # Projected windows in any dimension

The projection of an observation `u ∈ ℝ^{a+1}` in a direction `θ ∈ ℝ^a` is
the scalar `(⟪θ,u_H⟫ + u_V)/√(1+‖θ‖²)`. When the projected observation of
the source has an exact-dimensional conditional law given a state, the
projected information of the actual prefix-conditioned dyadic cells at the
slope recorded in the state is bounded by the scalar rate, throughout the
quadratic windows. Smooth projection scores pass such bounds to marked CP
limits for directions selected measurably by the mark. -/

noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology InnerProductSpace BoundedContinuousFunction
attribute [local instance] weakLawCompact weakLawMetric weakLawMeasurable weakLawBorel weakLawProb weakLawNonempty

variable {a : ℕ}

/-- Horizontal part of a coordinate vector. -/
def vecH (u : Fin (a+1) → ℝ) : HSpace a := toH fun i => u i.castSucc

theorem measurable_vecH : Measurable (vecH (a := a)) :=
  measurable_toH.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

/-- The normalized form of a direction. -/
def hForm (θ : HSpace a) (u : Fin (a+1) → ℝ) : ℝ :=
  (⟪θ, vecH u⟫_ℝ + u (Fin.last a)) / Real.sqrt (1 + ‖θ‖ ^ 2)

theorem measurable_hForm_gen {X : Type*} [MeasurableSpace X] {f : X → HSpace a}
    {g : X → Fin (a+1) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => hForm (f x) (g x)) := by
  unfold hForm
  have mi : Measurable (fun x => ⟪f x, vecH (g x)⟫_ℝ) :=
    continuous_inner.measurable.comp (hf.prodMk (measurable_vecH.comp hg))
  have mn : Measurable (fun x => Real.sqrt (1 + ‖f x‖ ^ 2)) :=
    ((continuous_norm.measurable.comp hf).pow_const 2).const_add 1 |>.sqrt
  exact (mi.add ((measurable_pi_apply _).comp hg)).div mn

theorem hForm_cube (θ : HSpace a) (v : ObservationCube (a+1)) :
    hForm θ (fun i => (v i : ℝ)) = hScalarProjection θ v := rfl

theorem hForm_add (θ : HSpace a) (u w : Fin (a+1) → ℝ) : hForm θ (u + w) = hForm θ u + hForm θ w := by
  unfold hForm vecH
  have : (toH fun i => (u + w) i.castSucc : HSpace a) = toH (fun i => u i.castSucc) + toH (fun i => w i.castSucc) := by
    ext i; simp
  rw [this, inner_add_right, Pi.add_apply, ← add_div]; ring_nf

theorem hForm_smul (θ : HSpace a) (c : ℝ) (u : Fin (a+1) → ℝ) : hForm θ (c • u) = c * hForm θ u := by
  unfold hForm vecH
  have : (toH fun i => (c • u) i.castSucc : HSpace a) = c • toH (fun i => u i.castSucc) := by
    ext i; simp
  rw [this, inner_smul_right, Pi.smul_apply, smul_eq_mul]; ring

theorem norm_vecH_le (u : Fin (a+1) → ℝ) (hu : ∀ i, |u i| ≤ 1) : ‖vecH u‖ ≤ a + 1 := by
  have h := EuclideanSpace.norm_eq (vecH u)
  rw [h]
  have each (i : Fin a) : ‖(vecH u) i‖ ^ 2 ≤ 1 := by
    simp only [vecH, toH_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [hu i.castSucc, abs_nonneg (u i.castSucc), sq_abs (u i.castSucc)]
  have sum : ∑ i, ‖(vecH u) i‖ ^ 2 ≤ a := by
    calc ∑ i, ‖(vecH u) i‖ ^ 2 ≤ ∑ _i : Fin a, (1:ℝ) := Finset.sum_le_sum fun i _ => each i
      _ = a := by simp
  calc Real.sqrt (∑ i, ‖(vecH u) i‖ ^ 2) ≤ Real.sqrt a := Real.sqrt_le_sqrt sum
    _ ≤ a + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]

theorem abs_hForm_le (θ : HSpace a) (u : Fin (a+1) → ℝ) (hu : ∀ i, |u i| ≤ 1) : |hForm θ u| ≤ a + 2 := by
  unfold hForm
  have B : 1 ≤ Real.sqrt (1 + ‖θ‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖θ‖])
  have nB : ‖θ‖ ≤ Real.sqrt (1 + ‖θ‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have bp : 0 < Real.sqrt (1 + ‖θ‖ ^ 2) := by linarith
  rw [abs_div, abs_of_pos bp, div_le_iff₀ bp]
  have hi := abs_real_inner_le_norm θ (vecH u)
  have nv := norm_vecH_le u hu
  have h1 := hu (Fin.last a)
  calc |⟪θ, vecH u⟫_ℝ + u (Fin.last a)| ≤ |⟪θ, vecH u⟫_ℝ| + |u (Fin.last a)| := abs_add _ _
    _ ≤ ‖θ‖ * (a + 1) + 1 := by
      have := mul_le_mul_of_nonneg_left nv (norm_nonneg θ)
      linarith
    _ ≤ (a + 2) * Real.sqrt (1 + ‖θ‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right nB (show (0:ℝ) ≤ a + 1 by positivity)
      nlinarith

/-- Output cell index of a projected observation. -/
def hOutputIndex (θ : HSpace a) (k : ℕ) (u : Fin (a+1) → ℝ) : ℤ := ⌊(2:ℝ) ^ k * hForm θ u⌋

/-- The normalized projection of a translated dyadic cube meets at most
`2a+5` candidate cells of the output grid, uniformly over directions. -/
theorem h_translated_output_candidates (θ : HSpace a) (u o : Fin (a+1) → ℝ) (k : ℕ) :
    let cell := translatedCell o u k
    let j := ⌊hForm θ (fun i => (cell i : ℝ)) + (2:ℝ) ^ k * hForm θ o⌋
    ∃ i : Fin (2*a+5), j + i.val - (a+2 : ℕ) = ⌊(2:ℝ) ^ k * hForm θ u⌋ := by
  intro cell j
  let r (i : Fin (a+1)) := Int.fract ((2:ℝ) ^ k * (u i - o i))
  have decomp : (2:ℝ) ^ k • u = r + (fun i => (cell i : ℝ)) + (2:ℝ) ^ k • o := by
    funext i
    have := (Int.fract_add_floor ((2:ℝ) ^ k * (u i - o i))).symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r, cell, translatedCell]
    linarith
  let x := hForm θ (fun i => (cell i : ℝ)) + (2:ℝ) ^ k * hForm θ o
  let y := (2:ℝ) ^ k * hForm θ u
  have eq : y - x = hForm θ r := by
    dsimp only [x, y]
    rw [← hForm_smul, decomp, hForm_add, hForm_add, hForm_smul]; ring
  have absr i : |r i| ≤ 1 := by rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  have close : |y - x| ≤ a + 2 := by rw [eq]; exact abs_hForm_le θ r absr
  have lo : x ≤ y + (a+2 : ℕ) := by push_cast; linarith [(abs_le.mp close).1]
  have hi : y ≤ x + (a+2 : ℕ) := by push_cast; linarith [(abs_le.mp close).2]
  have lf := Int.floor_le_floor lo
  have uf := Int.floor_le_floor hi
  rw [Int.floor_add_natCast] at lf uf
  let i := (⌊y⌋ - ⌊x⌋ + (a+2 : ℕ)).toNat
  have lt : i < 2*a+5 := by dsimp [i]; push_cast at lf uf ⊢; omega
  exact ⟨⟨i, lt⟩, by change ⌊x⌋ + (i:ℤ) - (a+2 : ℕ) = ⌊y⌋; dsimp [i]; push_cast at lf uf ⊢; omega⟩

private def hCellOffset (θ : HSpace a) (c : Fin (a+1) → ℤ) := hForm θ (fun i => (c i : ℝ))

private theorem h_output_recenter (θ : HSpace a) (u o : Fin (a+1) → ℝ) (k l : ℕ) :
    hOutputIndex θ (k+l) u = ⌊(2:ℝ) ^ l * ((hCellOffset θ (translatedCell o u k) + (2:ℝ) ^ k * hForm θ o) +
      hScalarProjection θ (translatedCellPoint o u k))⌋ := by
  unfold hOutputIndex
  apply congrArg Int.floor
  have E : (2:ℝ) ^ k • u = (fun i => (translatedCell o u k i : ℝ)) +
      (fun i => (translatedCellPoint o u k i : ℝ)) + (2:ℝ) ^ k • o := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, translatedCell, translatedCellPoint]
    have := (Int.fract_add_floor ((2:ℝ) ^ k * (u i - o i)))
    linarith
  have F : (2:ℝ) ^ k * hForm θ u = hCellOffset θ (translatedCell o u k) +
      hScalarProjection θ (translatedCellPoint o u k) + (2:ℝ) ^ k * hForm θ o := by
    rw [← hForm_smul, E, hForm_add, hForm_add, hForm_smul]; rfl
  rw [pow_add, mul_comm ((2:ℝ) ^ k), mul_assoc, F]; ring

private theorem close_of_index' (L x y d : ℝ) (pos : 0 < L) (e : ⌊L*(d+x)⌋ = ⌊L*(d+y)⌋) : dist x y < L⁻¹ := by
  have a := Int.floor_le (L*(d+x))
  have b := Int.lt_floor_add_one (L*(d+x))
  have c := Int.floor_le (L*(d+y))
  have f := Int.lt_floor_add_one (L*(d+y))
  rw [e] at a b
  rw [Real.dist_eq, abs_lt, ← one_div, ← neg_div]
  exact ⟨(div_lt_iff₀ pos).2 (by nlinarith), (lt_div_iff₀ pos).2 (by nlinarith)⟩

/-- The expected clipped ball information in the projected actual cell,
in nats, is at most the scalar output entropy increment plus `2a+5`.
The cell law conditions on the full supplied state and the input cell. -/
theorem h_state_projected_cell_increment {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {u : Ω → Fin (a+1) → ℝ}
    (ms : Measurable s) (mu : Measurable u) (o : S → Fin (a+1) → ℝ) (mo : Measurable o)
    (θ : S → HSpace a) (mθ : Measurable θ) (k l : ℕ)
    (prior : Kernel S ℝ) [IsMarkovKernel prior]
    (nz : ∀ i, ∀ᵐ x ∂μ, prior (s x) (scalarAddress i ⁻¹' {hOutputIndex (θ (s x)) i (u x)}) ≠ 0)
    (it : ∀ i, Integrable (fun x => scalarCellInfo (prior (s x)) i (hForm (θ (s x)) (u x))) μ) :
    let Y := cellWindowPair μ s (o ∘ s) u k
    let J (i : ℕ) := ∫ x, scalarCellInfo (prior (s x)) i (hForm (θ (s x)) (u x)) ∂μ
    let L := -Real.log (((2:ℝ)⁻¹) ^ (l+1))
    (∫ x, hProjectedInformation l (θ (s x)) (Y x).1 * L ∂μ) ≤ J (k+(l+1)) - J k + (2*a+5 : ℕ) := by
  intro Y J L
  let c (x : Ω) := translatedCell (o (s x)) (u x) k
  let v (x : Ω) := translatedCellPoint (o (s x)) (u x) k
  let data x := (s x, c x)
  let K := condDistrib v data μ
  let law (z : S × (Fin (a+1) → ℤ)) : HLaw a := ⟨K z, inferInstance⟩
  let out (i : ℕ) (x : Ω) := hOutputIndex (θ (s x)) i (u x)
  let j := out (k+(l+1))
  let r := ((2:ℝ)⁻¹) ^ (l+1)
  let F (z : (S × (Fin (a+1) → ℤ)) × ObservationCube (a+1)) :=
    ⌊(2:ℝ) ^ (l+1) * ((hCellOffset (θ z.1.1) z.1.2 + (2:ℝ) ^ k * hForm (θ z.1.1) (o z.1.1)) +
      hScalarProjection (θ z.1.1) z.2)⌋
  have cf := translated_cell_measurable (mo.comp ms) mu k
  have md : Measurable data := ms.prodMk cf.1
  have pi (t : S) : Measurable (hScalarProjection (θ t)) :=
    measurable_hScalarProjection_gen measurable_const measurable_id
  have mp : Measurable (fun z : (S × (Fin (a+1) → ℤ)) × ObservationCube (a+1) => hScalarProjection (θ z.1.1) z.2) :=
    measurable_hScalarProjection_gen (mθ.comp measurable_fst.fst) measurable_snd
  have output : Measurable (fun x => hForm (θ (s x)) (u x)) := measurable_hForm_gen (mθ.comp ms) mu
  have ofm : Measurable (fun z : S × (Fin (a+1) → ℤ) => hCellOffset (θ z.1) z.2) :=
    measurable_hForm_gen (mθ.comp measurable_fst)
      ((measurable_of_countable (f := fun z : Fin (a+1) → ℤ => fun j => (z j : ℝ))).comp measurable_snd)
  have offs : Measurable (fun z : S × (Fin (a+1) → ℤ) =>
      hCellOffset (θ z.1) z.2 + (2:ℝ) ^ k * hForm (θ z.1) (o z.1)) :=
    ofm.add (measurable_const.mul (measurable_hForm_gen (mθ.comp measurable_fst) (mo.comp measurable_fst)))
  have mf : Measurable F := Int.measurable_floor.comp (measurable_const.mul ((offs.comp measurable_fst).add mp))
  have mout i : Measurable (out i) := Int.measurable_floor.comp (measurable_const.mul output)
  have jeq : (fun x => F (data x, v x)) = j :=
    funext fun x => (h_output_recenter (θ (s x)) (u x) (o (s x)) k (l+1)).symm
  have joint := observableKernel_joint μ (μ.map data) K data v md cf.2
    (compProd_map_condDistrib cf.2.aemeasurable).symm F mf
  rw [show (fun x => (data x, F (data x, v x))) = (fun x => (data x, j x)) from
    funext (fun x => congrArg (Prod.mk _) (congrFun jeq x))] at joint
  have eq := condDistrib_ae_eq_of_measure_eq_compProd md (mout _) _ joint
  let nu (z : S × (Fin (a+1) → ℤ)) := hProjectionKernel (θ z.1, law z)
  let G (p : (S × (Fin (a+1) → ℤ)) × ObservationCube (a+1)) :=
    clippedBallInfo (nu p.1) r (hScalarProjection (θ p.1.1) p.2)
  have rp : 0 < r := by positivity
  have r1 : r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have lpos : 0 < L := neg_pos.mpr (Real.log_neg rp r1)
  have mnu : Measurable (fun z : S × (Fin (a+1) → ℤ) => (θ z.1, law z)) :=
    (mθ.comp measurable_fst).prodMk (kernelLaw_measurable K)
  let source := hProjectionKernel.comap (fun z : S × (Fin (a+1) → ℤ) => (θ z.1, law z)) mnu
  let K' : Kernel ((S × (Fin (a+1) → ℤ)) × ObservationCube (a+1)) ℝ := source.comap Prod.fst measurable_fst
  have ballset : MeasurableSet {q : ((S × (Fin (a+1) → ℤ)) × ObservationCube (a+1)) × ℝ |
      dist q.2 (hScalarProjection (θ q.1.1.1) q.1.2) < r} :=
    measurableSet_lt (measurable_snd.dist (mp.comp measurable_fst)) measurable_const
  have mass : Measurable (fun p : (S × (Fin (a+1) → ℤ)) × ObservationCube (a+1) =>
      nu p.1 (ball (hScalarProjection (θ p.1.1) p.2) r)) :=
    Kernel.measurable_kernel_prodMk_left (κ := K') ballset
  have mG : Measurable G := measurable_const.min (Real.measurable_log.comp mass.ennreal_toReal).neg
  have intG : Integrable G (μ.map (fun x => (data x, v x))) := by
    apply (integrable_const L).mono' mG.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      have h := clippedBallInfo_bounds (nu p.1) rp r1.le (hScalarProjection (θ p.1.1) p.2)
      simpa only [G, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have itf := (integrable_map_measure mG.aestronglyMeasurable (md.prodMk cf.2).aemeasurable).1 intG
  let candidate (i : Fin (2*a+5)) (z : S × (Fin (a+1) → ℤ)) :=
    ⌊hCellOffset (θ z.1) z.2 + (2:ℝ) ^ k * hForm (θ z.1) (o z.1)⌋ + i.val - (a+2 : ℕ)
  have mcand i : Measurable (candidate i) := ((Int.measurable_floor.comp offs).add_const _).sub_const _
  have bound := reference_output_cell_bound μ md output (measurable_scalarAddress (k+(l+1)))
    (measurable_scalarAddress k) (prior.comap Prod.fst measurable_fst)
    (parent := fun z => z / (2:ℤ) ^ (l+1)) (fun x => by
      have H := translatedCell_parent (Nat.le_add_right k (l+1)) (0 : Fin 1 → ℝ) (fun _ => x) (0:Fin 1)
      simpa only [translatedCell, Pi.zero_apply, sub_zero, Nat.add_sub_cancel_left] using H)
    candidate mcand (Eventually.of_forall fun x => h_translated_output_candidates (θ (s x)) (u x) (o (s x)) k)
    (nz _) (it _) (it _) itf
  have score : ∀ᵐ x ∂μ, G (data x, v x) ≤ -Real.log ((condDistrib j data μ (data x)).real {j x}) := by
    filter_upwards [ae_of_ae_map md.aemeasurable eq, conditional_atom_positive μ md (mout (k+(l+1)))] with x hx nz
    let D := (fun z => F (data x, z)) ⁻¹' {j x}
    have massEq : (condDistrib j data μ (data x)) {j x} = K (data x) D := by
      rw [← hx]; exact Measure.map_apply (mf.comp measurable_prodMk_left) (measurableSet_singleton _)
    have into : D ⊆ hScalarProjection (θ (s x)) ⁻¹' ball (hScalarProjection (θ (s x)) (v x)) r := by
      intro z hz
      have he : F (data x, z) = F (data x, v x) := (show F (data x, z) = j x from hz).trans (congrFun jeq x).symm
      simpa only [r, inv_pow] using close_of_index' ((2:ℝ) ^ (l+1)) _ _ _ (by positivity) he
    have le : (condDistrib j data μ (data x)).real {j x} ≤
        (nu (data x)).real (ball (hScalarProjection (θ (s x)) (v x)) r) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _); rw [massEq]
      change _ ≤ hProjectionKernel (θ (s x), law (data x)) _
      rw [hProjectionKernel]
      change _ ≤ (Measure.map (fun y => hScalarProjection (θ (s x)) y) (K (data x))) _
      rw [Measure.map_apply (pi _) measurableSet_ball]; exact measure_mono into
    apply (min_le_right ..).trans
    apply neg_le_neg; apply Real.log_le_log _ le
    exact ENNReal.toReal_pos nz (measure_ne_top _ _)
  have result := bound score
  refine le_trans (le_of_eq ?_) result
  have CE := condExp_prod_ae_eq_integral_condDistrib' md cf.2.aemeasurable intG
  have intEq := (integral_condExp md.comap_le (f := fun x => G (data x, v x)) (μ := μ)).symm.trans
    (integral_congr_ae CE)
  change _ = ∫ x, G (data x, v x) ∂μ
  rw [intEq]; apply integral_congr_ae; apply Eventually.of_forall; intro x
  change (∫ y, clippedBallInfo (nu (data x)) r y / L ∂nu (data x)) * L = _
  rw [integral_div, div_mul_cancel₀ _ lpos.ne']
  change (∫ y, clippedBallInfo (nu (data x)) r y ∂(K (data x)).map (hScalarProjection (θ (s x)))) = _
  exact integral_map (μ := K (data x)) (pi _).aemeasurable
    (clippedBallInfo_integrable (nu (data x)) rp r1.le).aestronglyMeasurable

/-- Telescoping through the quadratic windows with any constant per window. -/
theorem projected_window_of_increments_const (J : ℕ → ℝ) (score : ℕ → ℕ → ℕ → ℝ) {v c : ℝ}
    (rate : Tendsto (fun n : ℕ => J n / n) atTop (𝓝 v))
    (step : ∀ n i l, score n i l * (-Real.log (((2:ℝ)⁻¹) ^ (l+1))) ≤ J (n+i+(l+1)) - J (n+i) + c) :
    ∀ l : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range (n*n), score n i l) / (n:ℝ)^2 ≤ v / Real.log 2 + c / (((l+1:ℕ):ℝ) * Real.log 2) + ε := by
  intro l ε hp
  let L := ((l+1:ℕ):ℝ) * Real.log 2
  have Lp : 0 < L := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have Lval : -Real.log (((2:ℝ)⁻¹) ^ (l+1)) = L := by simp [L, Real.log_pow, Real.log_inv]
  let T (n i : ℕ) := score n i l
  have each n i : T n i * L ≤ J (n+i+(l+1)) - J (n+i) + c := by simpa only [Lval] using step n i l
  have lim := quadratic_endpoints J rate (l+1)
  have cut := lim.eventually_lt_const (show ((l+1:ℕ):ℝ)*v < ((l+1:ℕ):ℝ)*v + ε*L by linarith [mul_pos hp Lp])
  filter_upwards [cut, eventually_gt_atTop (0:ℕ)] with n H hn
  have npos : 0 < (n:ℝ)^2 := by positivity
  have sum := Finset.sum_le_sum (s := Finset.range (n*n)) (fun i _ => each n i)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_mul] at sum
  have H' := (div_lt_iff₀ npos).mp H
  change (∑ i ∈ Finset.range (n*n), T n i) / (n:ℝ)^2 ≤ v / Real.log 2 + c / L + ε
  apply (div_le_iff₀ npos).2; apply (mul_le_mul_right Lp).1
  have E : ((v / Real.log 2 + c / L + ε) * (n:ℝ)^2) * L = (((l+1:ℕ):ℝ)*v + ε*L) * (n:ℝ)^2 + (n:ℝ)^2 * c := by
    have nz := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    dsimp [L]; field_simp [nz]; ring
  rw [E]; simpa only [pow_two] using sum.trans (add_le_add_right H'.le ((n:ℝ)*(n:ℝ)*c))

/-- An exact-dimensional scalar image at a recorded direction bounds the
projected information of the actual prefix-conditioned cells at that
direction throughout the quadratic windows. -/
theorem h_recorded_direction_window_upper {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Ω → S} {o u : Ω → Fin (a+1) → ℝ} {w : ℕ → Ω → W}
    (ms : Measurable s) (mo : Measurable o) (mu : Measurable u) (mw : ∀ n, Measurable (w n))
    {θ : S → HSpace a} (mθ : Measurable θ) (κ : Kernel S ℝ) [IsMarkovKernel κ]
    (joint : μ.map (fun x => (s x, hForm (θ (s x)) (u x))) = μ.map s ⊗ₘ κ)
    {R : ℝ} (hR : 0 ≤ R) (supp : ∀ v, ∀ᵐ y ∂κ v, y ∈ Icc (-R) R)
    {t : ℝ} (t1 : t ≤ 1) (rate : ∀ᵐ x ∂μ, Tendsto (fun r : ℝ =>
      Real.log ((κ (s x)).real (ball (hForm (θ (s x)) (u x)) r)) / Real.log r) (𝓝[>] 0) (𝓝 t)) :
    let len (n : ℕ) := n*n - 1
    let M := (windowDepthLaw len).prod μ
    let Y n := sampledWindowPair μ len s o u (w n) n
    ∀ l : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ p, hProjectedInformation l (θ (s p.2)) (Y n p).1 ∂M) ≤
        t + (2*a+5 : ℕ) / (((l+1:ℕ):ℝ) * Real.log 2) + ε := by
  intro len M Y
  let y x := hForm (θ (s x)) (u x)
  have my : Measurable y := measurable_hForm_gen (mθ.comp ms) mu
  obtain ⟨nz, it, rates⟩ := scalar_address_information_rate μ κ ms my joint hR supp t1 rate
  let data n (x : Ω) := ((s x, o x), w n x)
  have md n : Measurable (data n) := (ms.prodMk mo).prodMk (mw n)
  let cell n j := cellWindowPair μ (data n) o u (n+j)
  let score n j l := ∫ x, hProjectedInformation l (θ (s x)) (cell n j x).1 ∂μ
  let J (i : ℕ) := ∫ x, scalarCellInfo (κ (s x)) i (y x) ∂μ
  have indexed := projected_window_of_increments_const J score rates (by
    intro n j l
    let source : Kernel ((S × (Fin (a+1) → ℝ)) × W) ℝ :=
      κ.comap (fun z : (S × (Fin (a+1) → ℝ)) × W => z.1.1) measurable_fst.fst
    simpa only [integral_mul_const] using h_state_projected_cell_increment μ (md n) mu
      (fun z => z.1.2) measurable_fst.snd (fun z => θ z.1.1) (mθ.comp measurable_fst.fst)
      (n+j) l source nz it)
  intro l ε hε
  filter_upwards [indexed l ε hε, eventually_gt_atTop (0:ℕ)] with n hn hp
  let g (j : ℕ) (x : Ω) := hProjectedInformation l (θ (s x)) (cell n j x).1
  have mg j : Measurable (g j) :=
    measurable_hProjectedInformation_gen l (mθ.comp ms) (measurable_cell_pair μ (md n) mo mu (n+j)).fst
  have cap j x : ‖g j x‖ ≤ 1 := by
    have H := hProjectedInformation_bounds l (θ (s x)) (cell n j x).1
    simpa only [g, Real.norm_eq_abs, abs_of_nonneg H.1] using H.2
  have size : len n + 1 = n*n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne' hp.ne'))
  have avg := integral_uniform_window_depth μ len n g mg 1 cap
  have eq : (∫ p, hProjectedInformation l (θ (s p.2)) (Y n p).1 ∂M) = ∫ p, g (p.1 n) p.2 ∂M := by
    apply integral_congr_ae
    filter_upwards [(selected_cell_pair μ len ms mo mu (mw n) n).2] with p e
    exact congrArg (fun q : HPair a => hProjectedInformation l (θ (s p.2)) q.1) e
  rw [eq, avg]
  simpa only [size, ← div_eq_inv_mul, Nat.cast_mul, pow_two, div_eq_mul_inv, mul_assoc,
    mul_inv_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', mul_one] using hn

end Takagi
