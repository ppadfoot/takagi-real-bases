p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/JointDirectionLaw.lean'
s=open(p).read()
R=[("""        obtain ⟨m,hm⟩ := hit
        apply D.tailPoint_regular nz hc W v j 0
        refine ⟨m,?_⟩
        change 2*(complexTailPhase c V l a j+(t v/c^j).re) = m""","""        obtain ⟨a',m,hm⟩ := hit
        apply D.tailPoint_regular nz hc W v j 0
        refine ⟨a',m,?_⟩
        change complexTailPhase c V l a j+(t v/c^j).re = PLProfile.knot a' + m"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:50])
    s=s.replace(a,b)
open(p,'w').write(s)
