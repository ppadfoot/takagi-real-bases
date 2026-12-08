p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/WordDisintegration.lean'
s=open(p).read()
R=[("""    have second : Measurable (fun z => 2*(v z+x z)) := measurable_const.mul (mv.add mx)
    exact ⟨first.fract,mE.inter ((measurableSet_eq_fun first.floor measurable_const).inter
      (measurableSet_eq_fun second.floor measurable_const)),
      measurable_const.max ((measurable_const.mul (mL.max ((measurable_const (a := ((d n).2:ℝ)/2)).sub mv))).sub mo),
      measurable_const.min ((measurable_const.mul (mR.min ((measurable_const (a := (((d n).2:ℝ)+1)/2)).sub mv))).sub mo)⟩""",
"""    have second : Measurable (fun z => pidx (v z+x z)) := measurable_pidx.comp (mv.add mx)
    exact ⟨first.fract,mE.inter ((measurableSet_eq_fun first.floor measurable_const).inter
      (measurableSet_eq_fun second measurable_const)),
      measurable_const.max ((measurable_const.mul (mL.max ((measurable_const (a := pieceStart (d n).2)).sub mv))).sub mo),
      measurable_const.min ((measurable_const.mul (mR.min ((measurable_const (a := pieceStart ((d n).2+1))).sub mv))).sub mo)⟩"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:50])
    s=s.replace(a,b)
open(p,'w').write(s)
