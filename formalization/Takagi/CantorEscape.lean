import Takagi.CantorMass

/-! Relative strip escape for the coded slope, and for the joint horizontal
and slope coordinates at equal scales. Squared Euclidean distance is used. -/
noncomputable section
namespace Takagi
open Set MeasureTheory Filter
open scoped ENNReal

def openDisc (z : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1-z.1)^2+(p.2-z.2)^2 < r^2}

def outsideLine (A B C d : ℝ) : Set (ℝ × ℝ) := {p | d < |A*p.1+B*p.2+C|}

namespace RealSlopeBlocks
variable {c q : ℝ} (D : RealSlopeBlocks c q)

/-- m = 0 gives the scalar height. At equal scales m = ±1 also includes the
orientation of the physical horizontal coordinate. -/
def directionCode (U : ℕ → ℝ) (m : ℝ) (v : TernaryAddress) : ℝ × ℝ :=
  (m*D.tailPoint U v 0,D.tailHeight U v 0)

private lemma outerDisc (hc0 : c ≠ 0) (hc : |c|<1) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (m : ℝ) (v : TernaryAddress) (k : ℕ) {r : ℝ} (hr : 0<r)
    (bound : r ≤ D.gap*(q^D.n)^k) :
    (D.directionCode U m) ⁻¹' openDisc (D.directionCode U m v) r ⊆ PiNat.cylinder v k := by
  intro w near
  by_contra miss
  have ne : w ≠ v := by rintro rfl; exact miss (PiNat.self_mem_cylinder _ _)
  have diff : PiNat.firstDiff w v < k := lt_of_not_ge (fun h => miss ((PiNat.mem_cylinder_iff_le_firstDiff ne k).2 h))
  have small := pow_lt_one₀ hq.le h1 D.depth_pos.ne'
  have cmp := pow_le_pow_of_le_one (pow_nonneg hq.le _) small.le diff.le
  have sep := D.height_first_difference hc0 hc hq h1 U ne
  have far : r < |D.tailHeight U w 0-D.tailHeight U v 0| := by
    have H := mul_le_mul_of_nonneg_left cmp D.gap_pos.le
    exact (bound.trans H).trans_lt (by simpa only [mul_comm D.gap] using sep)
  change (m*D.tailPoint U w 0-m*D.tailPoint U v 0)^2+(D.tailHeight U w 0-D.tailHeight U v 0)^2 < r^2 at near
  nlinarith [sq_abs (D.tailHeight U w 0-D.tailHeight U v 0),
    sq_nonneg (m*D.tailPoint U w 0-m*D.tailPoint U v 0),
    mul_self_lt_mul_self hr.le far]

private lemma scaled_factor {m : ℝ} (model : m=0 ∨ (|m|=1 ∧ |c|=q)) (k : ℕ) :
    |m| * |(c^D.n)^k| = |m| * (q^D.n)^k := by
  rcases model with rfl | ⟨_,eq⟩
  · simp
  · rw [abs_pow,abs_pow,eq]

private lemma innerDisc (hc0 : c ≠ 0) (hc : |c|<1) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (m : ℝ) (model : m=0 ∨ (|m|=1 ∧ |c|=q)) (v : TernaryAddress)
    (k : ℕ) {r : ℝ} (bound : ((2*D.κ)+2/(1-q))*(q^D.n)^k < r) :
    PiNat.cylinder v k ⊆ (D.directionCode U m) ⁻¹' openDisc (D.directionCode U m v) r := by
  intro w hw
  obtain ⟨X,Y⟩ := D.prefix_differences hc0 hc hq.le h1 U v w k hw
  have scale := pow_pos (pow_pos hq D.n) k
  have m1 : |m| ≤ 1 := by rcases model with rfl | ⟨eq,_⟩ <;> simp [*]
  have smallx : |D.tailPoint U w k-D.tailPoint U v k| ≤ 2*D.κ := by
    linarith [abs_sub (D.tailPoint U w k) (D.tailPoint U v k),D.tailPoint_bound hc U v k,D.tailPoint_bound hc U w k]
  have smally : |D.tailHeight U w k-D.tailHeight U v k| ≤ 2/(1-q) := by
    have H (t : TernaryAddress) : |D.tailHeight U t k| ≤ 1/(1-q) := realSlopeSeries_abs_le hq.le h1 ..
    calc
      _ ≤ _ := abs_sub (D.tailHeight U w k) (D.tailHeight U v k)
      _ ≤ _ := add_le_add (H w) (H v)
      _ = _ := by ring
  let a := m*D.tailPoint U w 0-m*D.tailPoint U v 0
  let b := D.tailHeight U w 0-D.tailHeight U v 0
  have xbound : |a| ≤ (q^D.n)^k*(2*D.κ) := by
    dsimp [a]; rw [←mul_sub,X,abs_mul,abs_mul,←mul_assoc,D.scaled_factor model]
    exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_right m1 scale.le) smallx (abs_nonneg _) scale.le
  have ybound : |b| ≤ (q^D.n)^k*(2/(1-q)) := by
    dsimp [b]; rw [Y,abs_mul,abs_of_pos scale]; gcongr
  change a^2+b^2 < r^2
  have sum : |a|+|b| < r := by linarith
  nlinarith [mul_self_lt_mul_self (add_nonneg (abs_nonneg a) (abs_nonneg b)) sum,
    mul_nonneg (abs_nonneg a) (abs_nonneg b),sq_abs a,sq_abs b]

private lemma escapingCylinder (hc0 : c ≠ 0) (hc : |c|<1) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (m : ℝ) (model : m=0 ∨ (|m|=1 ∧ |c|=q)) (v : TernaryAddress)
    (k : ℕ) (A B C : ℝ) (norm : |A|+|B|=1) (scalar : m=0 → A=0) :
    ∃ w ∈ PiNat.cylinder v k, PiNat.cylinder w (k+1) ⊆
      (D.directionCode U m) ⁻¹' outsideLine A B C (D.δ*(q^D.n)^k) := by
  classical
  let Q := (q^D.n)^k
  let P := (c^D.n)^k
  have hQ : 0<Q := pow_pos (pow_pos hq _) _
  let a := A*m*P/Q
  let d := (A*m*D.tailPoint U v 0+B*D.tailHeight U v 0+C)/Q
             -a*D.tailPoint U v k-B*D.tailHeight U v k
  have unit : |a|+|B|=1 := by
    rcases model with z | ⟨hm,eq⟩
    · simpa [a,z,scalar z] using norm
    · have hP : |P|=Q := by simp [P,Q,abs_pow,eq]
      simp only [a,abs_div,abs_mul,hP,abs_of_pos hQ,hm,mul_one,mul_div_cancel_right₀ _ hQ.ne',norm]
  let V := D.phaseAt U v k
  obtain ⟨j,escape⟩ := D.escape V a B d unit
  let w := Function.update v k j
  have wv : w ∈ PiNat.cylinder v k := fun i hi => by simp [w,hi.ne]
  refine ⟨w,wv,?_⟩
  intro u hu
  have uv : u ∈ PiNat.cylinder v k := fun i hi => (hu i (by omega)).trans (wv i hi)
  have ph := D.phaseAt_eq U u v k uv
  have sym : u k=j := (hu k (by omega)).trans (by simp [w])
  have mem := D.tailPoint_mem hc U u k
  change _ ∈ Metric.closedBall (D.center (D.phaseAt U u k) (u k)) _ at mem
  rw [ph,sym] at mem
  have out := escape _ mem
  change D.δ < |a*D.tailPoint U u k+B*realSlopeSeries c q V (D.tailPoint U u k)+d| at out
  have hy : D.tailHeight U u k = realSlopeSeries c q V (D.tailPoint U u k) := by simp [tailHeight,ph,V]
  rw [←hy] at out
  obtain ⟨X,Y⟩ := D.prefix_differences hc0 hc hq.le h1 U v u k uv
  change _=P*_ at X
  change _=Q*_ at Y
  have id : A*(m*D.tailPoint U u 0)+B*D.tailHeight U u 0+C =
      (a*D.tailPoint U u k+B*D.tailHeight U u k+d)*Q := by
    dsimp [d,a]; field_simp [hQ.ne']; linear_combination (A*m)*X + B*Y
  change D.δ*Q < |A*(m*D.tailPoint U u 0)+B*D.tailHeight U u 0+C|
  rw [id,abs_mul,abs_of_pos hQ]; exact mul_lt_mul_of_pos_right out hQ

/-- For the normalized code, the probability of escaping an arbitrary strip
inside a ball is bounded below relative to that ball's own probability. -/
theorem directionCode_escape (hc0 : c ≠ 0) (hc : |c|<1) (hq : 0<q) (h1 : q<1)
    (U : ℕ → ℝ) (m : ℝ) (model : m=0 ∨ (|m|=1 ∧ |c|=q)) :
    ∃ ε > 0, ∀ v r, 0<r → r ≤ D.gap → ∀ A B C : ℝ,
      |A|+|B|=1 → (m=0 → A=0) →
      let f := D.directionCode U m
      let S := f ⁻¹' openDisc (f v) r
      ENNReal.ofReal ε * ternaryLaw S ≤ ternaryLaw (S ∩ f ⁻¹' outsideLine A B C (ε*r)) := by
  let L := {l : ℝ × ℝ × ℝ // |l.1|+|l.2.1|=1 ∧ (m=0 → l.1=0)}
  let f := D.directionCode U m
  let ball (v : TernaryAddress) (r : ℝ) := f ⁻¹' openDisc (f v) r
  let out (l : L) (e : ℝ) := f ⁻¹' outsideLine l.val.1 l.val.2.1 l.val.2.2 e
  obtain ⟨ε,hε,H⟩ := ternary_relative_escape ball out (pow_pos hq D.n)
    (pow_lt_one₀ hq.le h1 D.depth_pos.ne') D.gap_pos D.width_pos
    (fun v k _ hr h => D.outerDisc hc0 hc hq h1 U m v k hr h)
    (fun v k _ h => D.innerDisc hc0 hc hq h1 U m model v k h)
    (fun _ _ _ ab _ hx => lt_of_le_of_lt ab hx)
    (fun v k l => D.escapingCylinder hc0 hc hq h1 U m model v k l.val.1 l.val.2.1 l.val.2.2 l.2.1 l.2.2)
  exact ⟨ε,hε,fun v r hr small A B C unit ok => H v r hr small ⟨(A,B,C),unit,ok⟩⟩

end RealSlopeBlocks
end Takagi
