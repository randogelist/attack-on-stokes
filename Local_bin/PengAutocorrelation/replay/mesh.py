"""Reproduce the exact packed grid used by Lean."""
from fractions import Fraction
from pathlib import Path
import hashlib

root = Path(__file__).resolve().parent
raw = (root / "cells.txt").read_bytes()
assert hashlib.sha256(raw).hexdigest() == "ea21a72ee50d281fa124ece068ce83193dcfc1f2799a66118dcb2b2eee5156dc"
points = [Fraction(x) for x in raw.decode().split()]
assert len(points) == 51644
assert all(0 < x.numerator < 2**24 and 0 < x.denominator < 2**24 for x in points)
assert all(x < y for x,y in zip(points,points[1:]))
rows = []
for k in range(0,len(points),128):
    w = 0
    for x in reversed(points[k:k+128]):
        w = (w << 48) + (x.numerator << 24) + x.denominator
    rows.append("0x%x" % w)
src = """/-! All rational endpoints of the single-test subdivision. -/
namespace Peng.Mesh

private def packed : Array Nat := #[
  """ + ",\n  ".join(rows) + """
]

def word (i : Nat) := (packed[i/128]?).getD 0 >>> (48 * (i%128))
def num (i : Nat) := (word i >>> 24) % 16777216
def den (i : Nat) := word i % 16777216

theorem endpoints : num 0 = 1 ∧ den 0 = 1 ∧ num 51643 = 640 ∧ den 51643 = 1 := by decide +kernel

end Peng.Mesh
"""
dest = root.parent / 'Mesh.lean'
if dest.exists():
    if dest.read_text(encoding="utf-8") != src:
        raise ValueError("Mesh.lean mismatch")
else:
    dest.write_text(src,encoding="utf-8",newline="\n")
print("Checked",len(points),"rational endpoints in Mesh.lean")
