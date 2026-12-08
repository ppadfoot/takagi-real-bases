p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/IntervalTrajectory.lean'
s=open(p).read()
R=[("""theorem timePiece_measurable (b : ℝ) (j : ℤ) : Measurable (timePiece b j) :=
  Int.measurable_floor.comp (measurable_const.mul
    ((unitRep_preserving.measurable.comp ((measurable_pi_apply 0).comp (timePhase_measurable b j))).add (timeInput_measurable j)))""",
"""theorem timePiece_measurable (b : ℝ) (j : ℤ) : Measurable (timePiece b j) :=
  measurable_pidx.comp
    ((unitRep_preserving.measurable.comp ((measurable_pi_apply 0).comp (timePhase_measurable b j))).add (timeInput_measurable j))"""),
("""    0≤timeDigit b j z ∧ timeDigit b j z≤⌈b⌉ ∧ 0≤timePiece b j z ∧ timePiece b j z<4 := by""",
"""    0≤timeDigit b j z ∧ timeDigit b j z≤⌈b⌉ ∧ -(PLProfile.N:ℤ)≤timePiece b j z ∧ timePiece b j z≤PLProfile.N := by"""),
("""  refine ⟨Int.floor_nonneg.2 (add_nonneg (mul_nonneg (zero_lt_one.trans hb).le hx.1) ha.1),?_,
    Int.floor_nonneg.2 (mul_nonneg (by norm_num) (add_nonneg hv.1 hx.1)),?_⟩""",
"""  have pb := pidx_bounds (add_nonneg hv.1 hx.1) (by linarith [hv.2, hx.2])
  refine ⟨Int.floor_nonneg.2 (add_nonneg (mul_nonneg (zero_lt_one.trans hb).le hx.1) ha.1),?_,
    pb.1,?_⟩"""),
("""  · apply Int.floor_lt.mpr; push_cast
    linarith [hv.2]""","""  · exact pb.2"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:50])
    s=s.replace(a,b)
open(p,'w').write(s)
