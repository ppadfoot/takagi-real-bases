import Takagi.Prof.OrbitHarmonic
import Takagi.Prof.ComplexCantorGeometry
import Takagi.CantorMass

/-! A uniformly positive fraction of the mass in every small Euclidean
ball escapes every thin affine slab. The rotation and slope of a child
are pulled back together along its address. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Takagi.Prof
variable [PLProfile]
open Set Filter MeasureTheory
open scoped ENNReal Topology

def fourLaw : Measure FourAddress :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Fin 4)).toMeasure)

instance : IsProbabilityMeasure fourLaw := by unfold fourLaw; infer_instance

theorem fourLaw_cylinder (v : FourAddress) (k : ℕ) :
    fourLaw (PiNat.cylinder v k)=ENNReal.ofReal ((1/4:ℝ)^k) := by
  rw [PiNat.cylinder_eq_pi,fourLaw,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have one (j : Fin 4) : (PMF.uniformOfFintype (Fin 4)).toMeasure {j} =
      ENNReal.ofReal (1/4:ℝ) := by
    rw [PMF.toMeasure_apply_singleton _ j (measurableSet_singleton _),PMF.uniformOfFintype_apply]
    norm_num [ENNReal.ofReal_div_of_pos]
  simp only [one,Finset.prod_const,Finset.card_range,ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/4)]

def jointBall (z : ℂ × ℝ) (r : ℝ) : Set (ℂ × ℝ) :=
  {p | ‖p.1-z.1‖^2+(p.2-z.2)^2 < r^2}

def outsidePlane (A : ℂ) (B C e : ℝ) : Set (ℂ × ℝ) :=
  {p | e < |(A*p.1).re+B*p.2+C|}

namespace ComplexSlopeBlocks
variable {c : ℂ} {q : ℝ} (D : ComplexSlopeBlocks c q)

def jointCode (U : ℕ → ℝ) (a m : ℂ) (b H : ℝ) (v : FourAddress) : ℂ × ℝ :=
  (a+m*D.tailPoint U v 0,b+H*D.tailHeight U v 0)

private lemma height_bound (hq : 0<q) (h1 : q<1) (U) (v) (k) :
    |D.tailHeight U v k| ≤ 1/(1-q) := by
  let V := D.phaseAt U v k
  let x := D.tailPoint U v k
  simpa [tailHeight,complexSlopeSeries,realSlopeSeries,V,x] using
    realSlopeSeries_abs_le hq.le h1 1 (fun i => V i+(x/c^i).re) 0

private lemma planeChild {A : ℂ} {B : ℝ} {M : ℂ} {h : ℝ} (hp : 0<h)
    (unit : ‖A‖^2+B^2=1) (scale : A=0 ∨ ‖M‖=h) (C : ℝ) :
    let l : Fin 4 → ℝ := ![(A*M).re,-(A*M).im,B*h,C]
    h ≤ 3*‖l‖ := by
  intro l
  have one : 1 ≤ ‖A‖+|B| := by
    by_contra! less
    nlinarith [sq_abs B,mul_nonneg (norm_nonneg A) (abs_nonneg B),
      mul_self_lt_mul_self (add_nonneg (norm_nonneg A) (abs_nonneg B)) less]
  have x := norm_le_pi_norm l (0:Fin 4)
  have y := norm_le_pi_norm l (1:Fin 4)
  have z := norm_le_pi_norm l (2:Fin 4)
  change |(A*M).re| ≤ ‖l‖ at x
  change |-(A*M).im| ≤ ‖l‖ at y
  change |B*h| ≤ ‖l‖ at z
  rw [abs_neg] at y
  rw [abs_mul,abs_of_pos hp] at z
  have eq : ‖A*M‖=‖A‖*h := by rcases scale with rfl|e <;> simp_all [norm_mul]
  have ab := Complex.norm_le_abs_re_add_abs_im (A*M)
  rw [eq] at ab
  linarith [mul_le_mul_of_nonneg_right one hp.le]

/-- Joint ball and plane tests on a rotated and translated code. In the
scalar specialization the horizontal coefficient vanishes. -/
theorem jointCode_escape (nz : c≠0) (hc : ‖c‖<1) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (a m : ℂ) (b H : ℝ) (hp : 0<H) (mode : m=0 ∨ (‖m‖=H ∧ ‖c‖=q)) :
    ∃ ε>0, ∀ v r, 0<r → r ≤ H*D.δ → ∀ A : ℂ, ∀ B C : ℝ, ‖A‖^2+B^2=1 → (m=0 → A=0) →
      let f := D.jointCode U a m b H
      let S := f ⁻¹' jointBall (f v) r
      ENNReal.ofReal ε * fourLaw S ≤ fourLaw (S ∩ f ⁻¹' outsidePlane A B C (ε*r)) := by
  let s := q^D.n
  have sp : 0<s := pow_pos hq _
  have small : s<1 := pow_lt_one₀ hq.le h1 D.depth_pos.ne'
  let X := D.tailPoint U
  let Y := D.tailHeight U
  let f := D.jointCode U a m b H
  let L := {l : ℂ × ℝ × ℝ // ‖l.1‖^2+l.2.1^2=1 ∧ (m=0 → l.1=0)}
  have rot (k : ℕ) : ‖m*(c^D.n)^k‖ ≤ H*s^k := by
    rcases mode with zero|⟨hm,eq⟩
    · simp [zero,(mul_pos hp (pow_pos sp k)).le]
    · simp [norm_mul,norm_pow,hm,eq,s]
  obtain ⟨ε,ep,est⟩ := address_relative_escape fourLaw (by norm_num : (0:ℝ)<1/4) fourLaw_cylinder
    (fun v r => f ⁻¹' jointBall (f v) r) (fun (l : L) e => f ⁻¹' outsidePlane l.1.1 l.1.2.1 l.1.2.2 e)
    (cap := H*(2*D.κ+2/(1-q))) sp small (mul_pos hp D.width_pos) (div_pos (mul_pos hp D.width_pos) (by norm_num : (0:ℝ)<3))
    (by
      intro v k r hr bound w near
      by_contra miss
      have ne : w≠v := by rintro rfl; exact miss (PiNat.self_mem_cylinder _ _)
      have diff : PiNat.firstDiff w v < k := lt_of_not_ge (fun h => miss ((PiNat.mem_cylinder_iff_le_firstDiff ne k).2 h))
      have sep := D.height_first_difference nz hc hq h1 U ne
      have cmp := pow_le_pow_of_le_one sp.le small.le diff.le
      have far : r < H*|Y w 0-Y v 0| := by
        apply bound.trans_lt
        calc
          _ ≤ H*(s^(PiNat.firstDiff w v)*D.δ) := by nlinarith [mul_le_mul_of_nonneg_right cmp (mul_pos hp D.width_pos).le]
          _ < _ := mul_lt_mul_of_pos_left sep hp
      change ‖_‖^2+((b+H*Y w 0)-(b+H*Y v 0))^2 < r^2 at near
      rw [add_sub_add_left_eq_sub,←mul_sub,mul_pow] at near
      nlinarith only [near,sq_nonneg ((f w).1-(f v).1).re, sq_nonneg ‖(f w).1-(f v).1‖,
        mul_self_lt_mul_self hr.le far,congrArg (H^2 * ·) (sq_abs (Y w 0-Y v 0))])
    (by
      intro v k r bound w wv
      obtain ⟨x,y⟩ := D.prefix_differences nz hc hq.le h1 U v w k wv
      have bx : ‖X w k-X v k‖ ≤ 2*D.κ := by
        exact (norm_sub_le _ _).trans ((add_le_add (D.tailPoint_bound hc U w k) (D.tailPoint_bound hc U v k)).trans_eq (by ring))
      have by' : |Y w k-Y v k| ≤ 2/(1-q) := by
        calc
          _ ≤ _ := abs_sub (Y w k) (Y v k)
          _ ≤ _ := add_le_add (D.height_bound hq h1 U w k) (D.height_bound hq h1 U v k)
          _ = _ := by ring
      have hx : ‖(f w).1-(f v).1‖ ≤ (H*s^k)*(2*D.κ) := by
        change ‖(a+m*X w 0)-(a+m*X v 0)‖ ≤ _
        rw [add_sub_add_left_eq_sub,←mul_sub,x,←mul_assoc,norm_mul]
        exact mul_le_mul (rot k) bx (norm_nonneg _) (mul_pos hp (pow_pos sp _)).le
      have hy : |(f w).2-(f v).2| ≤ (H*s^k)*(2/(1-q)) := by
        change |(b+H*Y w 0)-(b+H*Y v 0)| ≤ _
        rw [add_sub_add_left_eq_sub,←mul_sub,y,←mul_assoc,abs_mul,abs_of_pos (mul_pos hp (pow_pos sp _))]
        exact mul_le_mul_of_nonneg_left by' (mul_pos hp (pow_pos sp _)).le
      have sum : ‖(f w).1-(f v).1‖+|(f w).2-(f v).2| < r := by linarith [hx,hy]
      change ‖(f w).1-(f v).1‖^2+((f w).2-(f v).2)^2 < r^2
      nlinarith only [mul_self_lt_mul_self (add_nonneg (norm_nonneg _) (abs_nonneg _)) sum,
        sq_abs ((f w).2-(f v).2),mul_nonneg (norm_nonneg ((f w).1-(f v).1)) (abs_nonneg ((f w).2-(f v).2))])
    (fun _ _ _ ab _ hx => lt_of_le_of_lt ab hx)
    (by
      rintro v k ⟨⟨A,B,C⟩,unit,ok⟩
      let M := m*(c^D.n)^k
      let h := H*s^k
      have hpos : 0<h := mul_pos hp (pow_pos sp k)
      let C' := (A*((f v).1-M*X v k)).re+B*((f v).2-h*Y v k)+C
      let l : Fin 4 → ℝ := ![(A*M).re,-(A*M).im,B*h,C']
      have size : h ≤ 3*‖l‖ := planeChild hpos unit (by
        rcases mode with zero|⟨hm,eq⟩
        · exact Or.inl (ok zero)
        · exact Or.inr (by simp [M,h,norm_mul,norm_pow,hm,eq,s])) C'
      have nonzero : l ≠ 0 := by intro e; rw [e,norm_zero,mul_zero] at size; linarith
      obtain ⟨j,escape⟩ := D.escape (D.phaseAt U v k) l nonzero
      let w := Function.update v k j
      have wv : w ∈ PiNat.cylinder v k := fun i hi => by simp [w,hi.ne]
      refine ⟨w,wv,?_⟩
      intro u hu
      have uv : u ∈ PiNat.cylinder v k := fun i hi => (hu i (by omega)).trans (wv i hi)
      have ph := D.phaseAt_eq U u v k uv
      have digit : u k=j := (hu k (by omega)).trans (by simp [w])
      have mem := D.tailPoint_mem hc U u k
      change X u k ∈ Metric.closedBall (D.center (D.phaseAt U u k) (u k)) _ at mem
      rw [ph,digit] at mem
      have out := escape _ mem
      have hy : Y u k=complexSlopeSeries c q (D.phaseAt U v k) (X u k) := by simp [X,Y,tailHeight,ph]
      rw [←hy] at out
      obtain ⟨dx,dy⟩ := D.prefix_differences nz hc hq.le h1 U v u k uv
      have xeq : (f u).1=((f v).1-M*X v k)+M*X u k := by
        change a+m*X u 0=(a+m*X v 0-M*X v k)+M*X u k
        dsimp only [M]; linear_combination m*dx
      have yeq : (f u).2=((f v).2-h*Y v k)+h*Y u k := by
        change b+H*Y u 0=(b+H*Y v 0-h*Y v k)+h*Y u k
        dsimp only [h,s]; linear_combination H*dy
      change H*D.δ/3*s^k < |(A*(f u).1).re+B*(f u).2+C|
      have id : (A*(f u).1).re+B*(f u).2+C=complexPlaneValue l (X u k) (Y u k) := by
        rw [xeq,yeq,mul_add,Complex.add_re,←mul_assoc]
        simp [complexPlaneValue,l,C',Complex.mul_re]; ring
      rw [id]
      apply lt_of_le_of_lt _ out
      change H*D.δ/3*s^k ≤ D.δ*‖l‖
      dsimp only [h] at size
      nlinarith [mul_le_mul_of_nonneg_left size D.width_pos.le])
  exact ⟨ε,ep,fun v r hr small A B C unit ok => est v r hr small ⟨(A,B,C),unit,ok⟩⟩

end ComplexSlopeBlocks
end Takagi.Prof