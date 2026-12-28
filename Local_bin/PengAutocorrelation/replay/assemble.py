"""Extract a standalone proof of the analytic implication, omitting the two alternate meshes."""
import re
from pathlib import Path
root = Path(__file__).resolve().parent.parent
parts = []
seen = set()
def add(name):
    if name in seen or name == 'Partition':
        return
    seen.add(name)
    body = (root/(name+'.lean')).read_text(encoding='utf-8')
    for imp in re.findall(r'^import (\w+)',body,flags=re.M):
        if imp != 'Mathlib':
            add(imp)
    body = re.sub(r'^import .*\n','',body,flags=re.M)
    if name in ('Young','Peng'):
        # These optional corollaries only concern the first mesh.
        body=body.split('theorem bound_of_')[0]+'end Peng.Cert\n'
    scope = len(re.findall(r'^(?:noncomputable )?(?:section|namespace)\b',body,flags=re.M))
    scope -= len(re.findall(r'^end\b',body,flags=re.M))
    if scope not in [0,1]:
        raise ValueError(name,scope)
    parts.append('\n-- '+name+'.lean\n'+body.strip()+'\n'+'end\n'*scope)

for name in ['Peng','Square','Reciprocal','Near']:
    add(name)
single = (root/'Single.lean').read_text(encoding='utf-8')
last = single[single.index('theorem bound_of_scalar'):single.index('theorem bound_of_samples')]
payload='import Mathlib\n\n/-! Peng 3.4, analytic reduction. ScalarTest is an explicit hypothesis. -/\n'
payload+=''.join(parts)
payload+="""
namespace Peng.Cert
open OMA.S_arxiv_2606_27606
"""+ last +"""end Peng.Cert

#check Peng.Cert.bound_of_scalar
#print axioms Peng.Cert.positive_shifts
#print axioms Peng.Cert.bound_of_scalar
"""
dest=root/'Analytic.lean'
if dest.exists() and dest.read_text(encoding='utf-8')!=payload:
    raise ValueError('Analytic.lean differs from the module sources')
dest.write_text(payload,encoding='utf-8',newline='\n')
print('Assembled',len(parts),'modules into Analytic.lean')
