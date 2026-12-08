#!/usr/bin/env python3
"""Add [NoCancel b lam] to the named declarations of a Prof file.
usage: addnc.py File name1 name2 ..."""
import sys,re
root='/home/claude/takagi-real-bases/formalization/Takagi/Prof/'
f=sys.argv[1]; names=sys.argv[2:]
s=open(root+f+'.lean').read()
for n in names:
    m=re.search(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def)\s+'+re.escape(n)+r'\b',s,re.M)
    if not m: print('not found',n); continue
    k=m.end()
    # header ends at ':=' at top level; find first '(h1 : lam' / '(hl : lam' / '(h1 : lam<1)'
    end=s.find(':=',k)
    hdr=s[k:end]
    mm=re.search(r'\((?:h1|hl|hl1|hlam) : lam ?< ?1\)',hdr)
    if not mm:
        mm=re.search(r'\{b lam[^}]*\}',hdr)
    if not mm: print('no anchor',n); continue
    if '[NoCancel' in hdr: continue
    pos=k+mm.end()
    s=s[:pos]+' [NoCancel b lam]'+s[pos:]
open(root+f+'.lean','w').write(s)
