import Takagi.MarkedFlip

/-! Measurable affine pieces at typical centers can be selected using
two rational inputs. No measurable choice of an open neighborhood or of
a partition of the graph is required. -/
noncomputable section
namespace Takagi
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

private theorem first_measurable_witness {X : Type*} [MeasurableSpace X] (B : ℕ → Set X) (mB : ∀ i, MeasurableSet (B i)) :
    ∃ i : X → ℕ, Measurable i ∧ ∀ x, (∃ j, x ∈ B j) → x ∈ B (i x) := by
  classical
  let i x := if h : ∃ j, x ∈ B j then Nat.find h else 0
  refine ⟨i,measurable_to_countable' (fun k => ?_),?_⟩
  · have eq : i ⁻¹' {k} = (B k ∩ ⋂ n ∈ Iio k, (B n)ᶜ) ∪
        (if k=0 then (⋃ n, B n)ᶜ else ∅) := by
      ext x
      by_cases h : ∃ j, x ∈ B j
      · have mem : x ∈ ⋃ n, B n := mem_iUnion.2 h
        by_cases k0 : k=0 <;> simp [i,h,k0,Nat.find_eq_iff,mem,Set.mem_Iio]
      · have all := not_exists.1 h
        by_cases k0 : k=0 <;> simp [i,h,k0,all,Ne.symm]
    rw [eq]
    exact ((mB k).inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (mB n).compl)).union
      (by split <;> first | exact (MeasurableSet.iUnion mB).compl | exact MeasurableSet.empty)
  · intro x h; simpa only [i,dif_pos h] using Nat.find_spec h

/-- Two rational evaluations determine the slope and intercept of each
local affine difference. At every center admitting such a neighborhood,
the selected countable label recovers both quantities there. -/
theorem measurable_affine_piece_selection {Z S : Type*} [MeasurableSpace Z] [MeasurableSpace S]
    {s : Z → S} (ms : Measurable s) {x : Z → ℝ} (mx : Measurable x)
    {d : S × ℝ → ℝ} (md : Measurable d) {a : Z → ℝ} (ma : Measurable a) :
    ∃ (label : Z → ℕ) (slope intercept : S × ℕ → ℝ), Measurable label ∧ Measurable slope ∧ Measurable intercept ∧
      ∀ z, (∃ r : ℝ, 0<r ∧ ∀ h : ℝ, |h|<r → d (s z,x z+h)-d (s z,x z)=a z*h) →
        a z = slope (s z,label z) ∧ d (s z,x z) = slope (s z,label z)*x z+intercept (s z,label z) := by
  classical
  obtain ⟨q,hq⟩ := exists_surjective_nat (ℚ × ℚ)
  let l (n : ℕ) := ((q n).1 : ℝ)
  let u (n : ℕ) := ((q n).2 : ℝ)
  let slope (p : S × ℕ) := (d (p.1,u p.2)-d (p.1,l p.2))/(u p.2-l p.2)
  let c (p : S × ℕ) := d (p.1,l p.2)-slope p*l p.2
  have ml : Measurable (fun p : S × ℕ => l p.2) := (measurable_of_countable (f := l)).comp (measurable_snd (α := S))
  have mu : Measurable (fun p : S × ℕ => u p.2) := (measurable_of_countable (f := u)).comp (measurable_snd (α := S))
  have mS : Measurable slope := ((md.comp (measurable_fst.prodMk mu)).sub (md.comp (measurable_fst.prodMk ml))).div (mu.sub ml)
  have mC : Measurable c := (md.comp (measurable_fst.prodMk ml)).sub (mS.mul ml)
  let B (n : ℕ) := {z | a z = slope (s z,n) ∧ d (s z,x z) = slope (s z,n)*x z + c (s z,n)}
  have mB (n : ℕ) : MeasurableSet (B n) := (measurableSet_eq_fun ma (mS.comp (ms.prodMk measurable_const))).inter
    (measurableSet_eq_fun (md.comp (ms.prodMk mx)) (((mS.comp (ms.prodMk measurable_const)).mul mx).add (mC.comp (ms.prodMk measurable_const))))
  obtain ⟨label,mi,ok⟩ := first_measurable_witness B mB
  refine ⟨label,slope,c,mi,mS,mC,?_⟩
  rintro z ⟨r,rp,aff⟩
  apply ok z
  obtain ⟨v,xv,vx⟩ := exists_rat_btwn (show x z-r < x z by linarith)
  obtain ⟨w,xw,wx⟩ := exists_rat_btwn (show x z < x z+r by linarith)
  obtain ⟨n,en⟩ := hq (v,w)
  have LV := aff ((v:ℝ)-x z) (abs_lt.2 ⟨by linarith,by linarith⟩)
  have UV := aff ((w:ℝ)-x z) (abs_lt.2 ⟨by linarith,by linarith⟩)
  rw [show x z + ((v:ℝ)-x z) = (v:ℝ) by ring] at LV
  rw [show x z + ((w:ℝ)-x z) = (w:ℝ) by ring] at UV
  have sl : a z = slope (s z,n) := by
    dsimp [slope,u,l]; rw [en]
    apply (eq_div_iff (by dsimp; linarith : ((v,w).2:ℝ)-((v,w).1:ℝ) ≠ 0)).2
    dsimp; linarith only [LV,UV]
  refine ⟨n,sl,?_⟩
  dsimp only [c]; rw [←sl]; dsimp [l]; rw [en]; dsimp
  linarith only [LV]

end Takagi
