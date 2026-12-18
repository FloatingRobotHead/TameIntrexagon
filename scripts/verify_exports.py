#!/usr/bin/env python3
"""Audit freshly rebuilt proof exports in a host that cannot start the sandbox.

Run only after scripts/rebuild.py succeeds:
  lake env python3 scripts/verify_exports.py --allow-unsandboxed-export-check

This explicitly limited export-only check is NOT a protected Comparator build.
For registration, run `lake comparator` on a sandbox-capable host. Palomar runs
its own checks. Export files are generated from the current local object files.
"""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, time

root=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--allow-unsandboxed-export-check',action='store_true')
args=parser.parse_args()
if not args.allow_unsandboxed_export_check:
    parser.error('Explicit flag required for the limited export-only check')
work=root/'.lake/palomar-check'
objects=work/'objects'
exports=work/'exports'
exports.mkdir(exist_ok=True)
records=json.loads((work/'build.json').read_text())
source_files=[p for p in root.rglob('*.lean') if '.lake' not in p.relative_to(root).parts]
by_name={r['module']:r for r in records}
for p in source_files:
    m=str(p.relative_to(root).with_suffix('')).replace('/','.')
    record=by_name[m]
    assert record['exit']==0
    assert hashlib.sha256(p.read_bytes()).hexdigest()==record['source_sha256'], f'Source changed: {m}'
    obj=objects/(m.replace('.','/')+'.olean')
    assert hashlib.sha256(obj.read_bytes()).hexdigest()==record['olean_sha256'], f'Object changed: {m}'
env=os.environ.copy()
env['LEAN_PATH']=str(objects)+os.pathsep+env.get('LEAN_PATH','')
env['LEAN_NUM_THREADS']='1'
env['MIMALLOC_PURGE_DELAY']='0'
cfg=json.loads((root/'comparator.json').read_text())
primitives=['Nat.add','Nat.sub','Nat.mul','Nat.pow','Nat.gcd','Nat.div','Nat.mod',
 'Nat.beq','Nat.ble','Nat.land','Nat.lor','Nat.xor','Nat.shiftLeft','Nat.shiftRight',
 'String.ofList','Char.ofNat','List','eagerReduce','Nat','String','String.mk','Char',
 'optParam','autoParam','semiOutParam','outParam','Quot','Quot.mk','Quot.lift','Quot.ind']
targets=cfg['theorem_names']+cfg['permitted_axioms']+primitives
runs=[]
def run(label,argv,output=None):
    start=time.monotonic()
    with (work/(label+'.log')).open('w') as log:
        if output:
            with output.open('w') as out:
                p=subprocess.run(argv,cwd=root,env=env,stdout=out,stderr=log)
        else:
            p=subprocess.run(argv,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT)
    runs.append({'label':label,'command':argv,'exit':p.returncode,'seconds':round(time.monotonic()-start,3)})
    (work/'verification-runs.json').write_text(json.dumps(runs,indent=2)+'\n')
    print(label,p.returncode,flush=True)
    return p.returncode

audit=work/'AxiomAudit.lean'
audit.write_text('module\nimport Solution\n\n'+'\n'.join('#print axioms '+n for n in cfg['theorem_names'])+'\n')
assert run('axiom-audit',['lean',str(audit)])==0
assert 'sorryAx' not in (work/'axiom-audit.log').read_text()
for module in ['Challenge','Solution']:
    assert run(module.lower()+'-export',['leanexport',module,'--']+targets,exports/(module.lower()+'.ndjson'))==0
base=['lake','comparator','--inadvisably-no-sandbox','--config',str(root/'comparator.json'),
      '--solution-from-export',str(exports/'solution.ndjson'),'--challenge-from-export']
assert run('comparator',base+[str(exports/'challenge.ndjson')])==0

# Keep every signature; change just the total-curvature definition as a control.
s=(root/'Challenge.lean').read_text();old='ENNReal.ofReal (turning (K.curve ∘ t))'
assert s.count(old)==1
negative=objects/'Negative.lean'
negative.write_text(s.replace(old,'ENNReal.ofReal (turning (K.curve ∘ t) + 1)'))
assert run('negative-build',['lean','-R',str(objects),str(negative),'-o',str(objects/'Negative.olean')])==0
assert run('negative-export',['leanexport','Negative','--']+targets,exports/'negative.ndjson')==0
assert run('negative-comparator',base+[str(exports/'negative.ndjson')])==1
assert 'PalomarTame.Curvature.totalCurvature' in (work/'negative-comparator.log').read_text()

assert run('con-ron',['con-ron','--verified','--jobs=2',str(exports/'solution.ndjson')])==0
manifest=[]
for p in [root/'Challenge.lean',root/'Solution.lean',root/'comparator.json',*exports.glob('*.ndjson')]:
    with p.open('rb') as f:digest=hashlib.file_digest(f,'sha256').hexdigest()
    manifest.append({'path':str(p.relative_to(root)),'bytes':p.stat().st_size,'sha256':digest})
for name in ['lean','lake','leanexport','leanchecker','con-ron']:
    p=Path(shutil.which(name))
    with p.open('rb') as f:digest=hashlib.file_digest(f,'sha256').hexdigest()
    manifest.append({'kind':'tool','name':name,'bytes':p.stat().st_size,'sha256':digest})
(work/'verification-hashes.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('Export-only comparison, negative control and con-ron checks passed. Sandbox build NOT tested.',flush=True)
