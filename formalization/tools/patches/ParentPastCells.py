p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/ParentPastCells.lean'
s=open(p).read()
R=[("""theorem floor_two_add_int (x : ℝ) (k : ℤ) : pidx (x+k) = pidx (x) + 2*k := by
  have e : 2*(x+(k:ℝ)) = 2*x + ((2*k:ℤ):ℝ) := by push_cast; ring
  rw [e, Int.floor_add_intCast]""","""theorem floor_two_add_int (x : ℝ) (k : ℤ) : pidx (x+k) = pidx (x) + PLProfile.N*k :=
  pidx_add_int x k"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:50])
    s=s.replace(a,b)
open(p,'w').write(s)
