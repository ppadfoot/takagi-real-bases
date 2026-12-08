#!/usr/bin/env python3
"""Analyse declarations of Takagi files: which are tent dependent (import-aware)."""
import re,json,sys
root='/home/claude/takagi-real-bases/formalization'
def imports(m):
    return re.findall(r'^import (Takagi\.\w+)',open(root+'/'+m.replace('.','/')+'.lean').read(),re.M)
def closure(tops):
    seen=set();order=[]
    def go(m):
        if m in seen: return
        seen.add(m)
        for i in imports(m): go(i)
        order.append(m)
    for t in tops: go(t)
    return order
DECL=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|scoped)\s+)*(def|abbrev|theorem|lemma|structure|class|instance|inductive)\b\s*([^\s:({\[]*)',re.M)
tok=re.compile(r"[A-Za-z_][A-Za-z_0-9'.]*")
def strip_comments(s):
    s=re.sub(r'/-.*?-/','',s,flags=re.S)
    s=re.sub(r'--[^\n]*','',s)
    return s
def decls_of(m):
    s=strip_comments(open(root+'/'+m.replace('.','/')+'.lean').read())
    res=[]
    ms=list(DECL.finditer(s))
    for i,mm in enumerate(ms):
        end=ms[i+1].start() if i+1<len(ms) else len(s)
        body=s[mm.start():end]
        kind=mm.group(1); name=mm.group(2)
        stmt=body
        if kind in('theorem','lemma','instance'):
            stmt=body
            for mt in re.finditer(r':=',body):
                k=mt.start()
                line=body[body.rfind('\n',0,k)+1:k]
                if re.search(r'\b(let|have|set)\s+[^:=]*(:[^=]*)?$',line): continue
                stmt=body[:k]; break
        res.append(dict(name=name,kind=kind,body=body,stmt=stmt))
    return res
if __name__=='__main__':
    tops=sys.argv[1].split(',')
    base=sys.argv[2].split(',')  # names defined in Series/OrbitHarmonic/KinkJump
    order=closure(tops)
    clo={}
    for m in order:
        c={m}
        for i in imports(m): c|=clo[i]
        clo[m]=c
    alld={m:decls_of(m) for m in order}
    definers={}  # dep name -> set of files
    for m in order:
        for d in alld[m]:
            if d['name'] in base: definers.setdefault(d['name'],set()).add(m)
    changed=True
    depset=set()
    while changed:
        changed=False
        for m in order:
            for d in alld[m]:
                key=(m,d['name'])
                if key in depset or not d['name']: continue
                text=d['body'] if d['kind'] in ('def','abbrev','structure','class','inductive') else d['stmt']
                toks=set(tok.findall(text))-{d['name']}
                if '⌊2*' in text or any(t in definers and definers[t]&clo[m] for t in toks):
                    depset.add(key); definers.setdefault(d['name'],set()).add(m); changed=True
    dep=sorted(set(n for (_,n) in depset)|set(base))
    files=[m for m in order if any((m,d['name']) in depset for d in alld[m])]
    perfile={m:[d['name'] for d in alld[m] if (m,d['name']) in depset] for m in files}
    json.dump(dict(dep=dep,files=files,perfile=perfile),open('/tmp/declinfo.json','w'))
    for f in files:
        print(f[7:],len(perfile[f]),'/',len(alld[f]))
