p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/LiftedColumns.lean'
s=open(p).read()
R=[("""  ∑ i ∈ Finset.range N, ((lam:ℂ)*c)^i * (((-1:ℝ)^(timePiece b i z) : ℝ) : ℂ)""",
"""  ∑ i ∈ Finset.range N, ((lam:ℂ)*c)^i * ((slopeOfPiece (timePiece b i z) : ℝ) : ℂ)"""),
("""    ((measurable_of_countable (fun j : ℤ => (-1:ℝ)^j)).comp mp))""",
"""    ((measurable_of_countable (fun j : ℤ => slopeOfPiece j)).comp mp))"""),
("""theorem tentSlope_circle {x y : ℝ} (h : (x : PhaseCircle) = (y : PhaseCircle)) : tentSlope x = tentSlope y := by
  obtain ⟨k, hk⟩ := circle_lifts_int h
  unfold tentSlope
  rw [hk, floor_two_add_int, zpow_add₀ (by norm_num), zpow_mul]
  norm_num""","""theorem tentSlope_circle {x y : ℝ} (h : (x : PhaseCircle) = (y : PhaseCircle)) : tentSlope x = tentSlope y :=
  slope_circle h"""),
("""    rw [tentSlope_circle (e1.trans e2.symm)]
    rfl""","""    rw [tentSlope_circle (e1.trans e2.symm)]
    exact slope_eq_slopeOfPiece _"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:50])
    s=s.replace(a,b)
open(p,'w').write(s)
