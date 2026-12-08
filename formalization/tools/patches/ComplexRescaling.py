p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/ComplexRescaling.lean'
s=open(p).read()
s=s.replace("""(fun i => by simp [f,tentSlope,norm_mul,norm_zpow,abs_of_nonneg hq,Real.norm_of_nonneg])""","""(fun i => norm_mul_tentSlope_le hq i _)""")
s=s.replace("""(fun s hs k eq => Set.disjoint_left.mp (clear i (Finset.mem_range.mp hi)) hs ⟨k,eq⟩)""","""(fun s hs m k eq => Set.disjoint_left.mp (clear i (Finset.mem_range.mp hi)) hs ⟨m,k,eq⟩)""")
open(p,'w').write(s)
