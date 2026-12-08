p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/PastWindowMass.lean'
s=open(p).read()
i=s.find('private theorem floor_half_agree')
if i>=0:
    j=s.index('/-- At each fixed time almost every point is interior')
    s=s[:i]+s[j:]
R=[("""  have A := past_affine_cuts_stable P (fun h (_ : Fin 5) => a h) (fun _ i => (i.val:ℝ)/2)""",
"""  have A := past_affine_cuts_stable P (fun h (_ : Fin PLProfile.N ⊕ Fin PLProfile.N ⊕ Fin 2) => a h) (fun _ c => cutPoint2 c)"""),
("""    have H := floor_half_agree ok (fun i => (piece t (small.trans_le (min_le_right _ _)) h i).1)""",
"""    have H := pidx_eq_of_cuts2 ok (fun i => (piece t (small.trans_le (min_le_right _ _)) h i).1)"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:50])
    s=s.replace(a,b)
open(p,'w').write(s)
