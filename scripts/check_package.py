#!/usr/bin/env python3
"""Static source-package checks. Lean and Comparator must be run separately."""
from pathlib import Path
import hashlib, json, re, tomllib

root=Path(__file__).resolve().parents[1]
errors=[]
def require(ok, message):
    if not ok:
        errors.append(message)
def strip_comments_strings(s):
    # Lean block comments nest. Keep newlines, remove quoted strings as well.
    result=[];i=0;depth=0
    while i<len(s):
        if depth:
            if s.startswith('/-',i):depth+=1;i+=2
            elif s.startswith('-/',i):depth-=1;i+=2
            else:
                result.append('\n' if s[i]=='\n' else ' ');i+=1
        elif s.startswith('/-',i):depth=1;i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        elif s[i]=='"':
            i+=1
            while i<len(s):
                if s[i]=='\\':i+=2
                elif s[i]=='"':i+=1;break
                else:i+=1
            result.append(' ')
        else:result.append(s[i]);i+=1
    return ''.join(result)
files=[p for p in root.rglob('*') if not any(part in {'.lake','.git','__pycache__'} for part in p.relative_to(root).parts)]
lean=[p for p in files if p.suffix=='.lean']
admissions={};graph={};max_lines=0
for p in lean:
    rel=str(p.relative_to(root));s=p.read_text();code=strip_comments_strings(s)
    require(not p.is_symlink(),f'Lean symlink: {rel}')
    require(code.lstrip().startswith('module'),f'Missing module header: {rel}')
    lines=len(s.splitlines());max_lines=max(max_lines,lines)
    require(lines<=10000,f'Over source line limit: {rel}')
    holes=len(re.findall(r'\bsorry\b|\bby\s+admit\b|^\s*admit(?:\s|$)',code,re.M))
    if holes:admissions[rel]=holes
    require(p.name=='Challenge.lean' or holes==0,f'Proof admission outside Challenge: {rel}')
    require(not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',code,re.M),f'Project axiom: {rel}')
    require(not re.search(r'\b(?:sorryAx|native_decide|ofReduceBool)\b',code),f'Forbidden proof primitive: {rel}')
    graph[str(p.relative_to(root).with_suffix('')).replace('/','.')]=re.findall(r'^(?:public )?import\s+([\w.]+)',code,re.M)
challenge=(root/'Challenge.lean').read_text();solution=(root/'Solution.lean').read_text()
require(len(challenge.encode())<=100*1024 and len(challenge.splitlines())<=1000,'Challenge exceeds hard size limit')
require(all(x.startswith('Mathlib.') for x in graph['Challenge']),'Challenge imports a project-specific module')
seen=set()
def visit(m):
    if m in seen:return
    seen.add(m)
    for d in graph.get(m,[]):visit(d)
visit('Solution');require('Challenge' not in seen,'Solution depends on Challenge')
def definitions(s):
    a=s.index('namespace PalomarTame\n')
    b=s.index('end PalomarTame.Direct',a)+len('end PalomarTame.Direct')
    return s[a:b]
require(definitions(challenge)==definitions(solution),'Challenge and Solution statement definitions differ')
cfg=json.loads((root/'comparator.json').read_text())
require(cfg['challenge_module']=='Challenge' and cfg['solution_module']=='Solution','Unexpected module configuration')
require(len(cfg['theorem_names'])==8,'Expected eight compared declarations')
require(cfg.get('definition_names',[])==[],'Unexpected definition holes')
require(set(cfg['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'},'Unexpected axiom policy')
require(admissions=={'Challenge.lean':8},f'Unexpected admissions inventory: {admissions}')
lake=tomllib.loads((root/'lakefile.toml').read_text())
backward=lake.get('leanOptions',{}).get('backward',{})
require(backward.get('isDefEq',{}).get('respectTransparency') is False,
        'Lake transparency option must use an unquoted dotted TOML key')
require(backward.get('defeqAttrib',{}).get('useBackward') is True,
        'Lake backward-defeq option must use an unquoted dotted TOML key')
manifest=json.loads((root/'lake-manifest.json').read_text())
pin='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
require(lake['require'][0]['rev']==pin,'Mathlib Lakefile pin changed')
require(next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']==pin,'Mathlib manifest pin changed')
require((root/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0','Unexpected Lean toolchain')
for p in files:
    if p.is_file():
        require(p.suffix not in {'.olean','.ilean','.a','.bc','.dll','.dylib','.o','.obj','.so','.trace'},f'Compiled artifact: {p.relative_to(root)}')
licenses=[p for p in files if p.parent==root and p.name.lower().split('.')[0] in {'license','licence','copying','unlicense','ofl'}]
require(len(licenses)==1,'Expected exactly one root license')
require((root/'LICENSE').is_file() and (root/'LICENSE').stat().st_size>1000,'Missing full license text')
metadata=(root/'formalization.yaml').read_text()
require('TEMPLATE' not in metadata,'Unfilled metadata template')
require('license: "Apache-2.0"' in metadata,'License metadata requires review')
report={'static_checks':'PASS' if not errors else 'FAIL','lean_modules':len(lean),
        'max_source_lines':max_lines,'challenge_lines':len(challenge.splitlines()),
        'challenge_bytes':len(challenge.encode()),'compared_theorems':cfg['theorem_names'],
        'admissions':admissions,'solution_local_dependency_modules':len(seen & graph.keys()),
        'license_sha256':hashlib.sha256((root/'LICENSE').read_bytes()).hexdigest(),'errors':errors,
        'limitation':'Static checks only; not the full Palomar intake validator or a proof check.'}
print(json.dumps(report,indent=2))
raise SystemExit(bool(errors))
