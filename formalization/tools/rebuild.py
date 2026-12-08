#!/usr/bin/env python3
"""Regenerate all automatically copied Prof files."""
import sys,json,subprocess,os
sys.path.insert(0,'/home/claude/tools')
import declinfo as D
root='/home/claude/takagi-real-bases/formalization'
os.chdir(root)
MANUAL={'Basic','Series','OrbitHarmonic','PLBasic','PL','RealKinks','KinkJump','ComplexKinks','ComplexSlope','KinkPlacement','ComplexPlacement','Transcendental'}
FULL={'ComplexCantorCoding','ComplexCantorGeometry','ComplexCantorEscape','ComplexConjugateHeightOne','JointDirectionLaw','JointTreeMoments'}
FORCE={'JointTreeMoments'}
SKIP={'Fourier','Resonance','Lacunary','CantorCoding','CantorGeometry','RealSimplex','UniformSimplex','PastResampling','ResampledHeight','ConjugatePieces','KinkRescaling','PhaseMarginals','ConjugateHeight','NonunitHeightOne','NonunitDirections','PLBasic'}
base='tent,tentSlope,torusHeight,kinkLattice,complexKinkLevel,pastD,timePiece,labelTest,wordEvent,wordBounds,wordInterval,labelSet'
subprocess.run(['python3','/home/claude/tools/declinfo.py','Takagi.UnitSlowCase',base],stdout=subprocess.DEVNULL,check=True)
targets='prescribed_phase_graph_dimension,sharp_graph_of_stationary_height,height_lower_of_ergodic_laws,height_one_of_supported_perturbations,complexConj_ergodic_height_one,height_one_of_contracting_conjugate'
subprocess.run(['python3','/home/claude/tools/needed.py','Takagi.UnitSlowCase',targets],stdout=subprocess.DEVNULL,check=True)
d=json.load(open('/tmp/needed.json'))
order=[m[7:] for m in D.closure(['Takagi.UnitSlowCase'])]
files=[m[7:] for m in d['files']]
copies=[f for f in order if (f in files or f in FORCE) and f not in MANUAL and f not in SKIP]
copied=set(copies)|(MANUAL-{'Basic','PLBasic','PL','Transcendental'})
open('Takagi/Prof/COPIED','w').write(' '.join(sorted(copied)))
for f in copies:
    mode=[] if f in FULL else ['--need']
    subprocess.run(['python3','/home/claude/tools/profcopy.py']+mode+[f],stdout=subprocess.DEVNULL,check=True)
    subprocess.run(['python3','/home/claude/tools/floor2pidx.py',f'Takagi/Prof/{f}.lean'],check=True)
    subprocess.run(['python3','/home/claude/tools/generic_patch.py',f'Takagi/Prof/{f}.lean'],check=True)
    pp=f'/home/claude/tools/patches/{f}.py'
    if os.path.exists(pp): subprocess.run(['python3',pp],check=True)
# re-apply NoCancel annotations
import collections
ann=collections.defaultdict(set)
if os.path.exists('/home/claude/tools/nc_annotations.txt'):
    for line in open('/home/claude/tools/nc_annotations.txt'):
        a=line.split()
        if len(a)==2 and a[0] in copies: ann[a[0]].add(a[1])
for f,names in ann.items():
    subprocess.run(['python3','/home/claude/tools/addnc.py',f]+sorted(names),stdout=subprocess.DEVNULL)
# remove stale
for fn in os.listdir('Takagi/Prof'):
    if fn.endswith('.lean'):
        n=fn[:-5]
        if n not in MANUAL and n not in copies:
            print('stale',n); os.remove('Takagi/Prof/'+fn)
open('/tmp/copies.txt','w').write(' '.join(copies))
print(len(copies),'copies')
