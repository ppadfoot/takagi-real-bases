import Takagi.ComplexSimplex

/-! A nondegenerate slope tetrahedron misses every affine plane at one
of its four vertices. The normal is expressed in physical coordinates. -/
noncomputable section
namespace Takagi
open Set

theorem slopeTetrahedron_spans (f : ℂ → ℝ) (p : Fin 4 → ℂ) (diff : p 1 ≠ p 0)
    (det : slopeTetrahedron f (p 0) (p 1) (p 2) (p 3) ≠ 0)
    {A B C D : ℝ} (onPlane : ∀ i, A*(p i).re+B*(p i).im+C*f (p i)+D=0) :
    A=0 ∧ B=0 ∧ C=0 ∧ D=0 := by
  let a := p 0
  let h := p 1-a
  have nh : h ≠ 0 := sub_ne_zero.mpr diff
  let Z (z : ℂ) := (z-a)/h
  let L := A*h.re+B*h.im
  let M := -A*h.im+B*h.re
  have coords (z : ℂ) :
      A*(z.re-a.re)+B*(z.im-a.im)=L*(Z z).re+M*(Z z).im := by
    have H : Z z*h = z-a := div_mul_cancel₀ _ nh
    have re := congrArg Complex.re H
    have im := congrArg Complex.im H
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] at re im
    dsimp [L,M]; linear_combination -A*re-B*im
  have linear (i : Fin 4) : L*(Z (p i)).re+M*(Z (p i)).im+C*(f (p i)-f a)=0 := by
    rw [←coords]; dsimp [a]; linear_combination onPlane i-onPlane 0
  have first := linear 1
  have z1 : Z (p 1)=1 := div_self nh
  simp only [z1,Complex.one_re,Complex.one_im,mul_one,mul_zero,add_zero] at first
  have u := linear 2
  have v := linear 3
  have CD : C*slopeTetrahedron f (p 0) (p 1) (p 2) (p 3) = 0 := by
    change C*((Z (p 2)).im*(f (p 3)-f a-(f (p 1)-f a)*(Z (p 3)).re)-
      (Z (p 3)).im*(f (p 2)-f a-(f (p 1)-f a)*(Z (p 2)).re))=0
    linear_combination (Z (p 2)).im*v-(Z (p 3)).im*u+
      ((Z (p 3)).im*(Z (p 2)).re-(Z (p 2)).im*(Z (p 3)).re)*first
  have cz : C=0 := (mul_eq_zero.mp CD).resolve_right det
  rw [cz,zero_mul,add_zero] at first
  have mz : M=0 := by
    by_contra mn
    have flat (i : Fin 4) : (Z (p i)).im=0 := by
      have eq := linear i
      rw [first,cz,zero_mul,zero_mul,zero_add,add_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left mn
    apply det
    change (Z (p 2)).im*(_ : ℝ)-(Z (p 3)).im*_ = 0
    rw [flat 2,flat 3]; ring
  have normpos : h.re^2+h.im^2 ≠ 0 := by
    have := Complex.normSq_pos.mpr nh
    rw [Complex.normSq_apply] at this; nlinarith
  have az : A=0 := by
    apply (mul_eq_zero.mp (show A*(h.re^2+h.im^2)=0 by
      dsimp [L,M] at first mz; linear_combination h.re*first-h.im*mz)).resolve_right normpos
  have bz : B=0 := by
    apply (mul_eq_zero.mp (show B*(h.re^2+h.im^2)=0 by
      dsimp [L,M] at first mz; linear_combination h.im*first+h.re*mz)).resolve_right normpos
  exact ⟨az,bz,cz,by simpa [az,bz,cz] using onPlane 0⟩

end Takagi
