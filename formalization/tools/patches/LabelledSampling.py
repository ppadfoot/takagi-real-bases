p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/LabelledSampling.lean'
s=open(p).read()
R=[("""def labelSet (b : ℝ) := (Finset.Icc (0:ℤ) ⌈b⌉).product (Finset.Icc (0:ℤ) 3)""",
"""def labelSet (b : ℝ) := (Finset.Icc (0:ℤ) ⌈b⌉).product (Finset.Icc (-(PLProfile.N:ℤ)) PLProfile.N)"""),
("""    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨d,D⟩,Finset.mem_Icc.2 ⟨k,by change timePiece b j z≤3; omega⟩⟩⟩""",
"""    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨d,D⟩,Finset.mem_Icc.2 ⟨k,K⟩⟩⟩"""),
("""  exact (((measurable_const.mul measurable_snd).add C).floor).prodMk
    ((measurable_const.mul ((unitRep_preserving.measurable.comp P).add measurable_snd)).floor)""",
"""  exact (((measurable_const.mul measurable_snd).add C).floor).prodMk
    (measurable_pidx.comp ((unitRep_preserving.measurable.comp P).add measurable_snd))"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:50])
    s=s.replace(a,b)
open(p,'w').write(s)
