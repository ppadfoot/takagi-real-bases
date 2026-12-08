#!/usr/bin/env python3
"""Copy Takagi/X.lean to Takagi/Prof/X.lean, generalizing to a profile.
With --prune, drop declarations that do not depend on the profile (by /tmp/declinfo.json)."""
import sys,re,os,json
root='/home/claude/takagi-real-bases/formalization'
copied=set(open(root+'/Takagi/Prof/COPIED').read().split())
DECLKW=('theorem','lemma','def','abbrev','structure','class','instance','inductive','example','irreducible_def')
TOP=re.compile(r'^(theorem|lemma|def|abbrev|structure|class|instance|inductive|example|private|protected|noncomputable|nonrec|@\[|/--|/-!|set_option|open|section|namespace|end|variable|attribute|local|scoped|#|universe|omit|include|irreducible_def|macro|syntax|notation|alias|--|/-)')
tok=re.compile(r"[A-Za-z_][A-Za-z_0-9'.]*")
def chunks(s):
    lines=s.split('\n')
    starts=[i for i,l in enumerate(lines) if TOP.match(l)]
    if not starts or starts[0]!=0: starts=[0]+starts
    res=[]
    for k,i in enumerate(starts):
        j=starts[k+1] if k+1<len(starts) else len(lines)
        res.append('\n'.join(lines[i:j]))
    return res
def kindname(c):
    # strip leading modifiers
    m=re.match(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|scoped)\s+)*(theorem|lemma|def|abbrev|structure|class|instance|inductive|example|irreducible_def)\b\s*([^\s:({\[]*)',c)
    if not m: return None
    return m.group(1),m.group(2),bool(re.match(r'^(?:@\[[^\]]*\]\s*)?(?:\w+\s+)*private\b',c))
def prune(s,dep):
    cs=chunks(s)
    # group prefix chunks (doc comments, set_option ... in, attributes alone) with following decl
    groups=[];pending=[]
    for c in cs:
        first=c.split('\n',1)[0]
        is_prefix=c.startswith('/--') or (first.startswith('set_option') and first.rstrip().endswith(' in')) or (c.startswith('@[') and kindname(c) is None)
        if is_prefix:
            pending.append(c); continue
        groups.append((pending,c)); pending=[]
    if pending: groups.append((pending,''))
    out=[]
    for pre,c in groups:
        kn=kindname(c)
        if kn is None:
            out.extend(pre); out.append(c); continue
        kind,name,priv=kn
        keep=False
        if kind=='example': keep=False
        elif kind=='instance' and DEPALL is not None and (name in DEPALL or name.split('.')[-1] in DEPALL): keep=True
        elif name in dep or name.split('.')[-1] in dep: keep=True
        elif priv and (NEEDSET is None or name.split('.')[-1] in NEEDSET or name in NEEDSET): keep=True
        elif kind=='instance' and (name=='' or name.startswith('[')):
            k=c.find(':=');stmt=c[:k] if k>=0 else c
            keep=bool(set(tok.findall(stmt))&(DEPALL if DEPALL is not None else dep))
        if keep:
            out.extend(pre); out.append(c)
    return '\n'.join(out)
def convert(name,dep=None):
    src=open(f'{root}/Takagi/{name}.lean').read()
    out=[]
    for ln in src.split('\n'):
        m=re.match(r'^import Takagi\.(\w+)\s*$',ln)
        if m and m.group(1) in copied:
            out.append(f'import Takagi.Prof.{m.group(1)}'); continue
        out.append(ln)
    s='\n'.join(out)
    if dep is not None:
        s=prune(s,dep)
    sys.path.insert(0,'/home/claude/tools')
    import declinfo
    clo=declinfo.closure(['Takagi.'+name])
    extra=[m[7:] for m in clo if m[7:] in copied and m[7:]!=name and f'import Takagi.Prof.{m[7:]}\n' not in s]
    s=''.join(f'import Takagi.Prof.{e}\n' for e in extra)+s
    if dep is not None:
        s=f'import Takagi.{name}\n'+s
    if 'import Takagi.Prof.OrbitHarmonic' not in s and name not in ('Series','OrbitHarmonic'):
        s='import Takagi.Prof.OrbitHarmonic\n'+s
    if 'import Takagi.Prof.PLBasic' not in s:
        s='import Takagi.Prof.PLBasic\n'+s
    s=re.sub(r'^namespace Takagi\s*$','namespace Takagi.Prof\nvariable [PLProfile]',s,flags=re.M)
    s=re.sub(r'^end Takagi\s*$','end Takagi.Prof',s,flags=re.M)
    if 'namespace Takagi.Prof' not in s:
        s=re.sub(r'^namespace Takagi\.(\w+)\s*$',r'namespace Takagi.Prof.\1\nvariable [PLProfile]',s,count=1,flags=re.M)
        s=re.sub(r'^end Takagi\.(\w+)\s*$',r'end Takagi.Prof.\1',s,flags=re.M)
    if 'noncomputable section' in s:
        s=s.replace('noncomputable section','noncomputable section\nset_option linter.unusedSectionVars false',1)
    open(f'{root}/Takagi/Prof/{name}.lean','w').write(s)
args=sys.argv[1:]
dep=None
NEEDSET=None
DEPALL=None
if args and args[0]=='--prune':
    dep=set(json.load(open('/tmp/declinfo.json'))['dep']); args=args[1:]
elif args and args[0]=='--need':
    NEEDSET=set(json.load(open('/tmp/needed.json'))['need'])
    DEPALL=set(json.load(open('/tmp/declinfo.json'))['dep'])
    dep=DEPALL&NEEDSET; args=args[1:]
for n in args:
    copied.add(n)
for n in args:
    convert(n,dep)
    print('copied',n)
open(root+'/Takagi/Prof/COPIED','w').write(' '.join(sorted(copied)))
