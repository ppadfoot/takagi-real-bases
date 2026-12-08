p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/Oscillation.lean'
s=open(p).read()
i=s.index('/-- Every phase has a detectable height')
j=s.index('private theorem scaled_increment')
new='''/-- Every phase has a detectable height within the same bounded real window,
when no phase cancels. -/
theorem tent_uniform_height_witness {b lam : ℝ} (hb : 1 < b) (hs : b⁻¹ < lam) (h1 : lam < 1)
    [NoCancel b lam] :
    ∃ d R : ℝ, 0 < d ∧ 1 ≤ R ∧ ∀ V : ℤ → ℝ, ∃ t : ℝ, |t| ≤ R ∧
      d < |height tent b lam V t| := by
  classical
  let U (p : ℝ × ℕ) := {w : PhaseCube | ((p.2:ℝ)+1)⁻¹ < |height tent b lam (fun j => (w j:ℝ)) p.1|}
  have hU (p : ℝ × ℕ) : IsOpen (U p) :=
    isOpen_lt continuous_const (((continuous_tent_height_phase hb hs h1 p.1).comp
      (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))).abs)
  have covers : (univ : Set PhaseCube) ⊆ ⋃ p, U p := by
    intro w _
    obtain ⟨t,ht⟩ := NoCancel.out (b := b) (lam := lam) (fun j => (w j:ℝ))
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr ht)
    exact mem_iUnion.mpr ⟨(t,n),by simpa [U,one_div] using hn⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U hU covers
  let N := ∑ p ∈ T, p.2
  refine ⟨((N:ℝ)+1)⁻¹, 1 + ∑ p ∈ T, |p.1|, by positivity,
    by linarith [Finset.sum_nonneg (s:=T) (fun p _ => abs_nonneg p.1)], ?_⟩
  intro V
  let w : PhaseCube := fun j => ⟨Int.fract (V j),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hT (mem_univ w))
  obtain ⟨hm,hgt⟩ := mem_iUnion.mp hp
  have hle := Finset.single_le_sum (f:=fun p : ℝ × ℕ => |p.1|) (fun p _ => abs_nonneg p.1) hm
  have hN : (p.2:ℝ) ≤ N := by exact_mod_cast Finset.single_le_sum (f:=fun p : ℝ × ℕ => p.2) (fun p _ => Nat.zero_le _) hm
  refine ⟨p.1,by linarith,?_⟩
  change ((p.2:ℝ)+1)⁻¹ < |height tent b lam (fun j => Int.fract (V j)) p.1| at hgt
  rw [frac_height] at hgt
  exact lt_of_le_of_lt (inv_anti₀ (by positivity) (by linarith)) hgt

'''
s=s[:i]+new+s[j:]
s=s.replace('''  obtain ⟨R,hR,hw⟩ := tent_uniform_height_witness hb hs h1
  have hR0 := zero_lt_one.trans_le hR
  let d := (Real.pi^2)⁻¹ / 4
  have hd : 0 < d := by dsimp [d]; positivity''','''  obtain ⟨d,R,hd,hR,hw⟩ := tent_uniform_height_witness hb hs h1
  have hR0 := zero_lt_one.trans_le hR''')
open(p,'w').write(s)
