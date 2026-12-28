"""Verify the encoded rows and integer arrays against the replay inputs."""
from pathlib import Path
from fractions import Fraction
import hashlib, json, re

here = Path(__file__).parent
root = here.parent
def require(p, message):
    if not p:
        raise ValueError(message)

raw = (here / 'certificate.json').read_bytes()
data = json.loads(raw)
require(hashlib.sha256(raw).hexdigest() == 'c1152a6e744103fa632c2f92ca0bec3605ef86218a6767555be6a04b5cd4e8e9', 'certificate identity')
require(Fraction(data['bound']) == Fraction(2002927,1000000), 'bound')
rows = (root/'Certificate.lean').read_text(encoding="utf-8")
for k, row in enumerate(data['rows'],1):
    values = re.search(r'def row'+str(k)+r' : Row := ⟨(.*?)⟩',rows)[1]
    rationals = [Fraction(int(a),int(b)) for a,b in re.findall(r'\((-?\d+) / (\d+)\)',values)]
    require(rationals == list(map(Fraction,row)), 'row '+str(k))
require('def gamma : ℝ := 324761 / 1000000' in rows, 'gamma')
src=(root/'Ordinates.lean').read_text(encoding='utf-8')
chunks=re.findall(r'private def row(\d+) : Array Nat := #\[(.*?)\]',src,re.S)
H=[]
for i,(k,block) in enumerate(chunks):
    require(int(k)==i and len(H)==64*i, 'knot blocks')
    H.extend(map(int,re.findall(r'\d+',block)))
require(H==data['H'] and len(H)==8346, 'numerators')
ref=json.loads((root/'explore-audit'/'young-reference.json').read_text())
src=(root/'RampsCheck.lean').read_text(encoding='utf-8')
for key,bits in [('G',40),('D',57)]:
    packed = [int(x,16) for x in re.findall(r'private def '+key+r'\d+ : Nat := (0x[\da-fA-F]+)',src)]
    for i,x in enumerate(ref[key]):
        require(x == ((packed[i//256] >> (bits*(i%256))) % (1<<bits)),key+str(i))
print("PASS",len(data['rows']),"rows,",len(H),"knots,",len(ref['G']),"reference terms,",len(ref['D']),"convolution bounds")
