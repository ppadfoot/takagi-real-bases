#!/usr/bin/env python3
"""Replace ⌊2*E⌋ by pidx (E) in a Prof file."""
import sys,re
p=sys.argv[1]
s=open(p).read()
out=[];i=0
while True:
    m=re.compile(r'⌊2\s*\*\s*').search(s,i)
    if not m: out.append(s[i:]); break
    j=m.start()
    out.append(s[i:j])
    k=s.find('⌋',j)
    e=s[m.end():k]
    if e.startswith('(') and e.endswith(')'):
        out.append('pidx '+e)
    else:
        out.append('pidx ('+e+')')
    i=k+1
open(p,'w').write(''.join(out))
