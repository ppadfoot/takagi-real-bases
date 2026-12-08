p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/ComplexConjugateHeightOne.lean'
s=open(p).read()
R=[("""  have unit (i : ℕ) : |tentSlope (U i+(w/c^i).re)| = 1 := by
    simp [tentSlope, ← Real.norm_eq_abs, norm_zpow]
  have S := summable_geometric_of_lt_one hq h1
  have bound (i : ℕ) : ‖q^i*tentSlope (U i+(w/c^i).re)‖ ≤ q^i := by
    rw [Real.norm_eq_abs, abs_mul, unit, mul_one, abs_of_nonneg (pow_nonneg hq _)]""","""  have S := summable_geometric_of_lt_one hq h1
  have bound (i : ℕ) : ‖q^i*tentSlope (U i+(w/c^i).re)‖ ≤ q^i := norm_mul_tentSlope_le hq i _"""),
("""        obtain ⟨m,hm⟩ := hit
        apply D.tailPoint_regular nz hc W v j 0
        refine ⟨m,?_⟩
        change 2*(complexTailPhase c V l a j+(t v/c^j).re) = m""","""        obtain ⟨a',m,hm⟩ := hit
        apply D.tailPoint_regular nz hc W v j 0
        refine ⟨a',m,?_⟩
        change complexTailPhase c V l a j+(t v/c^j).re = PLProfile.knot a' + m"""),
("""    have me : Measurable (fun V : PhaseSpace => pidx (phaseLift (V (j:ℤ)))) := Int.measurable_floor.comp (measurable_const.mul m)
    exact (measurableSet_eq_fun (Int.measurable_floor.comp (measurable_const.mul (m.sub_const _))) me).inter
      (measurableSet_eq_fun (Int.measurable_floor.comp (measurable_const.mul (m.add_const _))) me)""","""    have me : Measurable (fun V : PhaseSpace => pidx (phaseLift (V (j:ℤ)))) := measurable_pidx.comp m
    exact (measurableSet_eq_fun (measurable_pidx.comp (m.sub_const _)) me).inter
      (measurableSet_eq_fun (measurable_pidx.comp (m.add_const _)) me)"""),
("""  have lb : 2*(U j-‖c‖^j) ≤ 2*(U j+(c^j*w).re) := by linarith [(abs_le.1 width).1]
  have ub : 2*(U j+(c^j*w).re) ≤ 2*(U j+‖c‖^j) := by linarith [(abs_le.1 width).2]
  have eq : pidx (U j+(c^j*w).re)=pidx (U j) := le_antisymm ((Int.floor_le_floor ub).trans_eq high)
    (low.symm.trans_le (Int.floor_le_floor lb))""","""  have lb : U j-‖c‖^j ≤ U j+(c^j*w).re := by linarith [(abs_le.1 width).1]
  have ub : U j+(c^j*w).re ≤ U j+‖c‖^j := by linarith [(abs_le.1 width).2]
  have eq : pidx (U j+(c^j*w).re)=pidx (U j) := le_antisymm ((pidx_mono ub).trans_eq high)
    (low.symm.trans_le (pidx_mono lb))"""),
("""    split_ifs at C with same
    rw [slopes]; dsimp only [U]; simp only [tentSlope,same]""","""    split_ifs at C with same
    rw [slopes]; dsimp only [U]; exact tentSlope_eq_of_half_index same.symm"""),
("""    (fun i => by simp [g,tentSlope,norm_mul,norm_zpow,pow_succ,Real.norm_eq_abs,abs_of_nonneg q0])""","""    (fun i => by
      have := norm_mul_tentSlope_le q0 (i+1) (p.1 (i+1)+(p.2/c^(i+1)).re)
      simpa [g, pow_succ, mul_comm] using this)"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:60])
    s=s.replace(a,b)
open(p,'w').write(s)
s=open(p).read()
a="""          have H := clear _ bound j
          rw [mul_div_cancel₀ _ zero] at H
          simp only [tentSlope, H]"""
b="""          have H := clear _ bound j
          rw [mul_div_cancel₀ _ zero] at H
          exact tentSlope_eq_of_half_index H"""
if a in s: s=s.replace(a,b)
open(p,'w').write(s)
