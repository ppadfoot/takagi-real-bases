p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/ComplexCantorGeometry.lean'
s=open(p).read()
s=s.replace("""      obtain ⟨m,hm⟩ := hit
      apply ih j less (k+1)
      refine ⟨m,?_⟩
      change 2*(complexTailPhase c (D.phaseAt U v k) D.n (D.digitCenter U v k) j
          + (D.tailPoint U v (k+1)/c^j).re) = m""","""      obtain ⟨a,m,hm⟩ := hit
      apply ih j less (k+1)
      refine ⟨a,m,?_⟩
      change complexTailPhase c (D.phaseAt U v k) D.n (D.digitCenter U v k) j
          + (D.tailPoint U v (k+1)/c^j).re = PLProfile.knot a + m""")
open(p,'w').write(s)
