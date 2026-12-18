#!/usr/bin/env python3
"""Compile every packaged Lean module with bounded parallelism.

Run: lake env python3 scripts/rebuild.py --jobs 4
This is an additional reproducibility check, not a replacement for Comparator.
Outputs and logs stay under .lake/palomar-check. No historical objects are used.
"""
from pathlib import Path
import argparse, concurrent.futures, graphlib, hashlib, json, os, re
import subprocess, time

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs', type=int, default=4)
parser.add_argument('--resume', action='store_true', help='reuse only objects with matching source and dependency hashes')
args = parser.parse_args()
if args.jobs < 1:
    parser.error('--jobs must be positive')
dest = root / '.lake/palomar-check'
objects = dest / 'objects'
logs = dest / 'logs'
objects.mkdir(parents=True, exist_ok=True)
logs.mkdir(parents=True, exist_ok=True)
sources = {str(p.relative_to(root).with_suffix('')).replace('/', '.'): p
           for p in root.rglob('*.lean') if '.lake' not in p.relative_to(root).parts}
graph = {m: [d for d in re.findall(r'^(?:public )?import\s+([\w.]+)', p.read_text(), re.M)
             if d in sources] for m, p in sources.items()}
topo = graphlib.TopologicalSorter(graph)
topo.prepare()
env = os.environ.copy()
env['LEAN_PATH'] = str(objects) + os.pathsep + env.get('LEAN_PATH', '')
env['LEAN_NUM_THREADS'] = '1'
results = {}
cached = {}
record_path = dest / 'build.json'
if args.resume and record_path.exists():
    cached = {r['module']: r for r in json.loads(record_path.read_text())}
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def build(m):
    source = sources[m]
    obj = objects / (m.replace('.', '/') + '.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    signature = {'source_sha256': sha(source),
                 'dependencies': {d: results[d]['olean_sha256'] for d in graph[m]}}
    old = cached.get(m, {})
    if (old.get('exit') == 0 and all(old.get(k) == v for k,v in signature.items())
            and obj.exists() and old.get('olean_sha256') == sha(obj)):
        return old
    argv = ['lean', '-j1', '-Dbackward.isDefEq.respectTransparency=false',
            '-Dbackward.defeqAttrib.useBackward=true', '-R', '.',
            str(source.relative_to(root)), '-o', str(obj)]
    log = logs / (m + '.log')
    start = time.monotonic()
    with log.open('w') as f:
        p = subprocess.run(argv, cwd=root, env=env, stdout=f, stderr=subprocess.STDOUT)
    text = log.read_text()
    if p.returncode or (m != 'Challenge' and re.search(r"declaration uses ['`]sorry['`]", text)):
        raise RuntimeError(f'{m}: exit {p.returncode}\n{text[-8000:]}')
    return {'module': m, 'exit': p.returncode, 'seconds': round(time.monotonic()-start, 3),
            **signature, 'olean_sha256': sha(obj), 'log_sha256': sha(log)}
start = time.monotonic()
pending=set()
running={}
failures={}
print(f'Compiling {len(sources)} modules with {args.jobs} workers.', flush=True)
try:
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while topo.is_active():
            pending.update(topo.get_ready())
            while pending and len(running) < args.jobs:
                m = sorted(pending)[0]
                pending.remove(m)
                running[pool.submit(build,m)] = m
            if not running:
                if failures:
                    break
                raise RuntimeError('No runnable module')
            done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for job in done:
                m=running.pop(job)
                try:
                    results[m]=job.result()
                except Exception as error:
                    failures[m]=str(error)
                    print(str(error), flush=True)
                    continue
                topo.done(m)
                record_path.write_text(json.dumps(list(results.values()), indent=2)+'\n')
                if len(results)%25==0 or len(results)==len(sources):
                    print(f'{len(results)}/{len(sources)}; {m}; {time.monotonic()-start:.1f}s', flush=True)
except Exception:
    record_path.write_text(json.dumps(list(results.values()), indent=2)+'\n')
    raise
if failures:
    (dest/'failures.json').write_text(json.dumps(failures,indent=2)+'\n')
    raise SystemExit(f'{len(failures)} failed modules; {len(sources)-len(results)-len(failures)} blocked by dependencies. See per-module logs.')
(dest/'failures.json').write_text('{}\n')
print('All packaged Lean modules compiled successfully.', flush=True)
