import Takagi.TransferCount

/-! A residue class of the true window with enough good parents after its
last visit is discarded. The weighted count loses at most (2p+1)m, uniformly
in the window length and in the starting index. -/
noncomputable section
namespace Takagi
open Finset

lemma residue_grid {M m : ℕ} (hm : 0<m) (hM : m≤M) {r : ℕ} (hr : r<m) :
    let L := (M-1-r)/m
    let atIndex (j : ℕ) := r+j*m
    ((range M).filter (fun t => t%m=r)) = (range (L+1)).image atIndex ∧
    (∀ j≤L, atIndex j<M) ∧ m*L ≤ M ∧ M ≤ m*L+2*m := by
  intro L atIndex
  have residual : M-1-r + (1+r)=M := by omega
  have step (j : ℕ) : j≤L ↔ j*m≤M-1-r := Nat.le_div_iff_mul_le hm
  have bound (j : ℕ) : j≤L ↔ atIndex j<M := by
    rw [step]; dsimp [atIndex]; omega
  refine ⟨?_,fun j hj => (bound j).1 hj,?_,?_⟩
  · ext t
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨ht,mod⟩
      have eq : atIndex (t/m)=t := by
        dsimp [atIndex]; rw [←mod,mul_comm (t/m),Nat.mod_add_div]
      exact ⟨t/m,Nat.lt_succ_iff.mpr ((bound _).2 (by rw [eq]; exact ht)),eq⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(bound _).1 (by omega),by simp [atIndex,Nat.mod_eq_of_lt hr]⟩
  · have := (step L).1 le_rfl
    rw [mul_comm]; omega
  · have rem := Nat.mod_lt (M-1-r) hm
    have eq := Nat.mod_add_div (M-1-r) m
    change (M-1-r)%m + m*L = M-1-r at eq
    omega

open scoped Classical in
/-- At fixed m, a window whose good fraction exceeds p contains a residue
class with a quantified count of actual good parents. The guaranteed integer
count is common to all inputs that pass this same window test. -/
theorem good_window_progression {l r m : ℕ} (hm : 0<m) (fits : m≤r-l)
    (P : ℕ → Prop) {p : ℝ} (hp : 0≤p)
    (visits : p*((r-l:ℕ):ℝ) < (((Ico l r).filter P).card:ℝ)) :
    ∃ d<m, let L := (r-l-1-d)/m
      (∀ j≤L, l+d+j*m ∈ Ico l r) ∧ m*L≤r-l ∧ r-l≤m*L+2*m ∧
      ⌈(p*((r-l:ℕ):ℝ)-(2*p+1)*m)/m⌉₊ ≤
        ((range L).filter (fun j => P (l+d+j*m))).card := by
  classical
  let M := r-l
  have image : Ico l r = (range M).image (fun t => l+t) := by
    ext j
    simp only [mem_Ico,mem_image,mem_range]
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨j-l,by dsimp [M]; omega,by omega⟩
    · rintro ⟨t,ht,rfl⟩; dsimp [M] at ht; omega
  let g (t : ℕ) := decide (P (l+t))
  have windowCount : p*((range M).card:ℝ)<(((range M).filter (fun t => g t)).card:ℝ) := by
    rw [image,filter_image,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)] at visits
    simpa [g,M] using visits
  obtain ⟨d,hd,good⟩ := good_residue_in_window (range M) g m hm p windowCount
  let L := (M-1-d)/m
  let atIndex (j : ℕ) := d+j*m
  obtain ⟨grid,inWindow,upper,lower⟩ := residue_grid hm fits hd
  refine ⟨d,hd,fun j hj => ?_,upper,lower,?_⟩
  · have h := inWindow j hj
    have hl : l≤r := by omega
    exact mem_Ico.mpr ⟨by omega,by dsimp [M] at h; omega⟩
  · change p*((((range M).filter (fun t => t%m=d)).card):ℝ) <
      (((((range M).filter (fun t => t%m=d)).filter (fun j => g j)).card):ℝ) at good
    have inj : Function.Injective atIndex := by
      intro i j h
      exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel h)
    rw [grid,filter_image,card_image_of_injective _ inj,card_image_of_injective _ inj,card_range] at good
    let c := ((range L).filter (fun j => P (l+d+j*m))).card
    have cut : ((range (L+1)).filter (fun j => g (atIndex j))).card ≤ c+1 := by
      rw [range_succ]
      by_cases last : P (l+(d+L*m))
      · simp [c,filter_insert,atIndex,g,last,add_assoc]
      · simp [c,filter_insert,atIndex,g,last,add_assoc]
    have cutR : (((range (L+1)).filter (fun j => g (atIndex j))).card:ℝ) ≤ c+1 := by exact_mod_cast cut
    have mass : (M:ℝ) ≤ m*L+2*m := by exact_mod_cast lower
    have mp : 0<(m:ℝ) := by exact_mod_cast hm
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ mp).2
    change _ ≤ (c:ℝ)*m
    change p*((L+1:ℕ):ℝ) < (((range (L+1)).filter (fun j => g (atIndex j))).card:ℝ) at good
    push_cast at good
    have loss : p*L-(1:ℝ) ≤ c := by linarith
    have H := mul_le_mul_of_nonneg_right loss mp.le
    change p*(M:ℝ)-(2*p+1)*m ≤ _
    nlinarith [mul_le_mul_of_nonneg_left mass hp]

end Takagi
