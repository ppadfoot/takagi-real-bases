#!/usr/bin/env python3
"""Compute the dep declarations transitively needed (by proof references) for target names.
usage: needed.py TopModule target1,target2,...  -> prints files and per-file needed names; writes /tmp/needed.json"""
import sys,json,re
sys.path.insert(0,'/home/claude/tools')
import declinfo as D
top=sys.argv[1]; targets=sys.argv[2].split(',')
d=json.load(open('/tmp/declinfo.json'))
dep=set(d['dep'])
order=D.closure([top])
alld={m:D.decls_of(m) for m in order}
byname={}
for m in order:
    for x in alld[m]:
        byname.setdefault(x['name'],[]).append((m,x))
need=set(); stack=list(targets)
for m in order:
    for x in alld[m]:
        if x['kind']=='instance' and x['name'] in dep: stack.append(x['name'])
while stack:
    n=stack.pop()
    if n in need: continue
    need.add(n)
    for (m,x) in byname.get(n,[]):
        toks=set(D.tok.findall(x['body']))
        # also split dotted tokens
        more=set()
        for t in toks:
            for part in t.split('.'): more.add(part)
        for t in toks|more:
            if t in byname and t not in need and (t in dep or any(y['body'].lstrip().startswith('private') for (_,y) in byname[t])):
                stack.append(t)
files=[m for m in order if any(x['name'] in need and x['name'] in dep for x in alld[m])]
per={m:[x['name'] for x in alld[m] if x['name'] in need and x['name'] in dep] for m in files}
json.dump(dict(need=sorted(need),files=files,per=per),open('/tmp/needed.json','w'))
for m in files: print(m[7:],len(per[m]),'/',len(alld[m]))
