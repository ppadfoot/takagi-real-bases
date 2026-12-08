p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/ConjugateSampling.lean'
s=open(p).read()
s=s.replace("""theorem measurable_tent_slope : Measurable tentSlope :=
  (measurable_of_countable (f := fun k : ℤ => (-1:ℝ)^k)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))""","""theorem measurable_tent_slope : Measurable tentSlope := measurable_tentSlope""")
open(p,'w').write(s)
