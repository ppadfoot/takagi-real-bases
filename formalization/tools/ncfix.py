#!/usr/bin/env python3
"""Given lake output on stdin, add [NoCancel b lam] to declarations containing
'failed to synthesize' errors, in any Prof file. Prints the names fixed."""
import sys,re,subprocess,collections
root='/home/claude/takagi-real-bases/formalization/Takagi/Prof/'
out=sys.stdin.read()
byfile=collections.defaultdict(set)
for m in re.finditer(r'Prof/(\w+)\.lean:(\d+):\d+: failed to synthesize\s*\n\s*NoCancel',out):
    f=m.group(1); ln=int(m.group(2))-1
    lines=open(root+f+'.lean').read().split('\n')
    for i in range(ln,-1,-1):
        mm=re.match(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def)\s+(\S+)',lines[i])
        if mm: byfile[f].add(mm.group(1)); break
res=[]
for f,names in byfile.items():
    subprocess.run(['python3','/home/claude/tools/addnc.py',f]+sorted(names))
    res.append(f+':'+','.join(sorted(names)))
    with open('/home/claude/tools/nc_annotations.txt','a') as fh:
        for n in sorted(names): fh.write(f+' '+n+'\n')
print(' '.join(res))
