import re
p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/ComplexHeightPieces.lean'
s=open(p).read()
add=open('/home/claude/tools/patches/ComplexHeightPieces.add').read()
# replace the copied complex_future_crossings_finite by the profile versions
if 'theorem conjugate_future_crossings_finite' not in s:
    if 'theorem complex_future_crossings_finite' in s:
        i=s.index('theorem complex_future_crossings_finite')
        j=s.index('\n\n',i)
        # find end of the theorem: next line starting with '/--' or 'theorem' or 'end'
        m=re.search(r'\n(/--|theorem |def |end Takagi)',s[i+10:])
        j=i+10+m.start()
        s=s[:i]+add.strip()+'\n\n'+s[j+1:]
    else:
        s=s.replace("\nend Takagi.Prof", add+"\nend Takagi.Prof")
s=s.replace("""  intro j
  simp [tentSlope,norm_mul,norm_pow,norm_zpow]""","""  intro j
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg a) _) (abs_tentSlope_le _)""")
s=s.replace("""  have mi : Measurable i := Int.measurable_floor.comp (measurable_const.mul mz)
  have mk : Measurable k := Int.measurable_floor.comp (measurable_const.mul
    (mz.add (Complex.continuous_re.measurable.comp (measurable_const.mul measurable_snd.snd))))""","""  have mi : Measurable i := measurable_pidx.comp mz
  have mk : Measurable k := measurable_pidx.comp
    (mz.add (Complex.continuous_re.measurable.comp (measurable_const.mul measurable_snd.snd)))""")
open(p,'w').write(s)
