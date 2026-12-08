p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/LiftedPieces.lean'
s=open(p).read()
R=[("""  have fl {f : PieceArg → ℝ} (hf : Measurable f) : Measurable (fun p => pidx (f p)) :=
    Int.measurable_floor.comp (measurable_const.mul hf)""","""  have fl {f : PieceArg → ℝ} (hf : Measurable f) : Measurable (fun p => pidx (f p)) :=
    measurable_pidx.comp hf"""),
("""    (fun k => by simp [g, tentSlope, norm_mul, norm_zpow, pow_succ, Real.norm_eq_abs, abs_of_nonneg q0, mul_comm])""",
"""    (fun k => by
      have := norm_mul_tentSlope_le q0 (k+1) (P x (Int.negSucc k))
      simpa [g, pow_succ, mul_comm] using this)"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:50])
    s=s.replace(a,b)
open(p,'w').write(s)
