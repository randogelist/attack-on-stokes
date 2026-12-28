"""Transcribe the exact Fourier rows and knots from the supplied certificate."""
from fractions import Fraction as Q
import hashlib, json
from pathlib import Path
import sys

source = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
raw = source.read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'd67c4c8e0997bf9aa4094f93384bad09aa1537586ee08fb06b4fa358eb136bae'
data = json.loads(raw)
assert Q(data['bound'])==Q(200069,100000)
assert len(data['H'])==12706 and len(data['rows'])==36
assert all(type(x) is int and 400000000000<=x<=1100000000000 for x in data['H'])
assert data['H'][-1]==10**12
def rat(s):
    v=Q(s)
    return str(v.numerator) if v.denominator==1 else f'({v.numerator} / {v.denominator})'

header = f"""import FourierBase

/-! Generated from the Fourier certificate.
SHA256 {hashlib.sha256(raw).hexdigest()} -/
noncomputable section
namespace Peng.Fourier
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
"""
weights=',\n   '.join('('+', '.join(map(rat,row))+')' for row in data['rows'])
table=',\n   '.join('#['+', '.join(map(str,data['H'][i:i+100]))+']' for i in range(0,len(data['H']),100))
Path('FourierTable.lean').write_text(header+f"""
def ordinates : Array (Array ℕ) :=
  #[{table}]

def ordinate (n : ℕ) := (ordinates.getD (n / 100) #[]).getD (n % 100) 0

theorem ordinate_at_two : ordinate 1200 = 726058455421 := by rfl

end Peng.Fourier
""",encoding="utf-8")
Path('FourierRows.lean').write_text(header+f"""
def rows : Rows :=
  [{weights}]

theorem rows_pos : ∀ w ∈ rows, 0 ≤ w.1 := by
  norm_num [rows,List.forall_mem_cons]

theorem rows_total : F rows 0 0 = 15239222091/100000000000 := by
  norm_num [F,S,rows]

end Peng.Fourier
""",encoding="utf-8")
