"""Compile every project module against an already built matching Mathlib."""
import concurrent.futures as cf
import os, re, subprocess, sys
from pathlib import Path
src={p.stem:p for p in Path('.').glob('*.lean')}
files={n:p.read_text(encoding="utf-8") for n,p in src.items()}
deps={n:{s for s in re.findall(r"^import\s+(\w+)",v,re.M) if s in files} for n,v in files.items()}
if any(re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|sorryAx)\b',s) for s in files.values()):
    raise SystemExit('A banned declaration or tactic was found, inspect the sources')
exe=os.environ.get('PENG_LEAN','lean')
subprocess.run([exe,'--version'],check=True)
print('Project modules:',len(src),flush=True)
def build(module):
    p=src[module]
    r=subprocess.run([exe,'-j2','-o',p.stem+'.olean',str(p)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    return module,r.returncode,r.stdout
done=set()
with cf.ThreadPoolExecutor(max_workers=2) as pool:
    while len(done)<len(src):
        ready=sorted(k for k in deps if k not in done and deps[k]<=done)
        if not ready:raise SystemExit('cyclic dependency')
        for module,status,output in pool.map(build,ready):
            if output:print(output,flush=True)
            print('PASS' if status==0 else 'FAIL',module,flush=True)
            if status:raise SystemExit(status)
            if module=='Audit':
                aud=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",output)
                if len(aud)!=28 or any(set(x.replace(' ','').split(','))-{'Classical.choice','propext','Quot.sound'} for x in aud):
                    raise SystemExit('Unexpected axiom output')
                print('Axiom lists checked:',len(aud),flush=True)
            done.add(module)
print('PASS all modules')
