p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/Bounds.lean'
s=open(p).read()
s=s.replace('''    · rw [tent_eq_round, tent_eq_round, abs_le]
      constructor <;> linarith [abs_nonneg (x-(round x:ℝ)), abs_nonneg (y-(round y:ℝ)),
        abs_sub_round x, abs_sub_round y]''','''    · linarith [abs_tent_sub_le_half x y]''')
if 'import Takagi.Prof.OrbitHarmonic' not in s:
    s='import Takagi.Prof.OrbitHarmonic\n'+s
open(p,'w').write(s)
