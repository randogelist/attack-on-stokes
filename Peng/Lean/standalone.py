"""Create the single-file exact proof from the modular sources."""
from pathlib import Path
import re
root=Path(__file__).parent.resolve()
visited=set()
imports=set()
body=[]
def visit(name):
    if name in visited:return
    visited.add(name)
    src=(root/(name+'.lean')).read_text(encoding="utf-8-sig")
    for imp in re.findall(r"^import (\S+)",src,re.M):
        if imp.startswith('Mathlib.'): imports.add(imp)
        else: visit(imp)
    rest=re.sub(r'^import .*\n','',src,flags=re.M).strip()
    if rest.count('noncomputable section')!=1: raise ValueError(name)
    body.append(f'/- {name}.lean -/\n'+rest+'\nend\n')
visit('Strict')
visit('Dilate')
audit='\n'.join(line for line in (root/'Audit.lean').read_text(encoding="utf-8").splitlines()
                 if line.startswith('#') and 'Peng.Critical.' in line)
single='\n'.join('import '+x for x in sorted(imports))+'\n\n'+'\n'.join(body)+'\n'+audit+'\n'
(root/'standalone').mkdir(exist_ok=True)
(root/'standalone'/'PengCritical.lean').write_text(single,encoding='utf-8',newline='\n')
print('Standalone critical-power proof from',len(visited),'modules')
