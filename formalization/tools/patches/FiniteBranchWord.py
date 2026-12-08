p='/home/claude/takagi-real-bases/formalization/Takagi/Prof/FiniteBranchWord.lean'
s=open(p).read()
R=[("""    (max 0 (b*max P.1 ((c.piece:ℝ)/2-v)-c.offset),
     min 1 (b*min P.2 (((c.piece:ℝ)+1)/2-v)-c.offset))""","""    (max 0 (b*max P.1 (pieceStart c.piece-v)-c.offset),
     min 1 (b*min P.2 (pieceStart (c.piece+1)-v)-c.offset))"""),
("""      b*x-c.offset ∈ Ico (max 0 (b*max L ((c.piece:ℝ)/2-v)-c.offset))
        (min 1 (b*min R (((c.piece:ℝ)+1)/2-v)-c.offset)) := by
  simp only [mem_Ico,Int.floor_eq_iff,max_le_iff,lt_min_iff,""","""      b*x-c.offset ∈ Ico (max 0 (b*max L (pieceStart c.piece-v)-c.offset))
        (min 1 (b*min R (pieceStart (c.piece+1)-v)-c.offset)) := by
  rw [pidx_eq_iff]
  simp only [mem_Ico,Int.floor_eq_iff,max_le_iff,lt_min_iff,"""),
("""    exact (measurableSet_eq_fun ((measurable_const.mul H).add_const c.cut).floor measurable_const).inter
      (measurableSet_eq_fun (measurable_const.mul (measurable_const.add H)).floor measurable_const)""","""    exact (measurableSet_eq_fun ((measurable_const.mul H).add_const c.cut).floor measurable_const).inter
      (measurableSet_eq_fun (measurable_pidx.comp (measurable_const.add H)) measurable_const)"""),
]
for a,b in R:
    if a not in s: print('MISSING',a[:50])
    s=s.replace(a,b)
open(p,'w').write(s)
