"""Exact arithmetic checks for the frontier instantiation and the older finite pairing table.
Run beside Prime-transfer-pairing.csv with Python 3. No Lean execution.
"""
import csv
from fractions import Fraction as F
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active.")

def geom(k, q):
    return 2**k * factorial(k) / q / (1 - q)**k

rate = (3**40 + 1) * 50 * 101**3
# Historical PrimeTransfer.Front.budget and Front.cutoff, exponent 2286.
assert 3**25 < 10**12
total = 128**10 * (4 * geom(10, F(3, 4)) + 6 * 2**2286)
cost = rate * (total + geom(8, F(99, 100)))
cutoff = 369213486801262911761629765840566929584568981671580936215757974025968768323154502869097762409553419881531830225321415744217
assert 25 * (cutoff - 1)**6 < cost <= 25 * cutoff**6
assert 3**128 <= cutoff
T = 100 * cutoff
R = T // 2
assert 2 * 10**123 < R <= 2 * 10**124
assert 12 * R < 25 * 89 * 10**122
print("Front.cutoff", cutoff)
print("Front median rank", R)
# Sufficient precision j_N via 5^(3P) < 2^(7P) and e_0 < 2^-47.
base = F(445,10**17)
assert F(1,2**48)<base<F(1,2**47) and 5**3 < 2**7
# Small proxy periods test ceiling arithmetic without expanding actual towers.
for period in range(2, 128):
    for limit in (1, 2, 3, 5, 16, 999, 2**64+1):
        need = 7*period + 5 + (limit-1).bit_length()
        jN = (need+46)//47 - 1
        assert 47*jN < need <= 47*(jN+1)
        assert base**(jN+1) < F(1, 32*limit*5**(3*period))
# Central-density instance and the independent split-window proof.
dc = 2**336
rc = 50*dc
ac = F(16 + 18*6*11**8*2**1546, 2**322)
wc = rate*(ac + geom(6, F(99, 100)))
assert wc <= 25*dc**4
assert 2*10**102 < rc <= 2*10**103 and 12*rc < 25*336*10**100
print("Center.cutoff", dc)
print("Center median rank", rc)
print("Central fixed tail ceiling (display only)",float(wc/(100*dc**4)))
# Rational inequalities for every n >= d1. Log n / n decreases there.
d1 = 3*2**332
R1 = 50*d1
assert 500 < d1 < dc < cutoff and 12*R1 < 25*63*10**100
assert 3**40 > 1000 * 2**40
assert 3**3 * 4**5 > 2**3 * 5**5
assert sum(F(7,10)**i/factorial(i) for i in range(5))>2   # log 2 < .7
u, v = F(3,10*2**161), F(6,10*2**161)
assert F(4,5)+F(1,d1) < F(801,1000)
assert F(1,2)+u+v+F(1,d1) <= F(503,1000)
assert 3**503 < 2**800 and F(1,10)-u > F(10,101)
assert (2+1/(d1*u))*(2+1/(d1*v)) <= F(41,10)
for width, proportion in [(u,F(1,5)),(v,F(801,1000))]:
    assert 2*width**2*d1/proportion > 2761 > 11*334*F(7,10)
assert 2**322 <= d1**3
a1 = F(16, 2**322) + F(41,10)*u*v*6*F(101,10)**8*2**1546
w1 = rate*(a1 + geom(6,F(99,100)))
loss = w1/(100*d1**4)*(F(1,4)+F(1,d1))
assert loss < F(46,100)
residual = F(3,2) * (F(1,2) - F(1,1000)) - F(1,2**11) - F(46,100)
assert 100*d1 >= 10 and residual > F(1,4)
assert 16==4*4 and 20==5*4 and 20*F(7,10)<16
assert dc*3==d1*16
print("Split-window paper cutoff", d1)
print("Reduced rank", R1)
print("Total tail upper estimate (display only)", float(loss))
print("Unit average after tail, lower bound", residual)
for p in range(2,128):
    for limit in (1,2,3,17,100,2**64+1):
        need = p+4+(limit-1).bit_length()
        jN = (need+46)//47-1
        assert base**(jN+1) < F(1,16*limit*2**p) < F(p,14*limit*(2**p-1))
# Exact scalar identities on a rational grid. General proofs are in the note.
for k in range(101):
    b = F(k, 100)
    delta = 1 - b
    late = 2 * b * delta
    central = (1 - b**2) / 2
    assert 2 * central - late / 2 == delta
    assert late / 2 + b**2 == b
    for i in range(51):
        g = F(i, 100)
        assert late - 2 * g * (1 - g) == 2 * (b - g) * (delta - g)
        if g <= min(b, delta):
            assert late >= 2 * g * (1 - g)

# Injection into the positive multiples of five. Each tuple (j, e1, ...)
# applies A exactly j times and then the odd inverse branches in order.
routes = {
    2:(0,3), 4:(0,2), 7:(1,1,2), 9:(1,2,2), 12:(1,2), 14:(2,2),
    17:(0,3), 19:(0,2), 22:(0,6,2), 24:(2,1,2), 27:(1,2), 29:(0,1,2),
    32:(0,3), 34:(0,2), 37:(0,2,2), 39:(1,6,2), 42:(1,2), 44:(0,5,2),
}
assert set(routes) == {r for r in range(45) if r%5 in (2,4)}
def H(x):
    return x//2 if x%2==0 else (3*x+1)//2

def image(x):
    if x%5==0: return 4*x
    if x%5==1: return 4*(4*x+1)
    if x%5==3: return 4*(3*x+1)
    j, *es = routes[x%45]
    z = x
    for _ in range(j): z = 4*z+1
    for e in es:
        q, r = divmod(2**e*z-1, 3)
        assert r==0 and q>0 and q%2==1
        z=q
    return 2**(2-len(es))*z

def decode(y):
    twos = (y & -y).bit_length()-1
    if twos>=3: return (y//4-1)//3
    y >>= twos
    for _ in range(2-twos):
        y = 3*y+1
        y //= y & -y
    while y%8==5: y=(y-1)//4
    return y

# On the 360-residue system all routes are affine. Check both slope
# and intercept, as well as divisibility on a complete period.
for r in range(1,361,2):
    if r%8==5: continue
    y=image(r)
    step=image(r+360)-y
    assert y%5==step%5==0
    assert 0<9*step<=1024*360 and 9*y-1024*r<=249
    assert decode(y)==r
for x in range(1,100001,2):
    if x%8!=5:
        y=image(x)
        assert decode(y)==x and y%5==0 and 0<9*y<=1024*x+249
assert F(3,8)*F(45,1024)==F(135,8192)
print("All 135 reduced residues checked, progression factor 135/8192.")

def trail(n, time):
    out={n}
    for _ in range(time):
        n=H(n)
        out.add(n)
    return out

for time,expected in [(9,14),(10,4)]:
    trails=[trail(5*i,time) for i in range(1,9)]
    apart=sum(a.isdisjoint(b) for a in trails for b in trails)
    assert apart==expected
    print("X=8, T=",time,"apart=",apart,"k=8 pass",8*apart<64)

# Recover integers uniquely from the old eight-place audit. Reuse the observed
# counts, never infer a natural density or an asymptotic error from them.
def count(row, key):
    x = F(row[key]) * N
    tol = F(N, 2 * 10**8)
    assert abs(x - round(x)) <= tol < F(1, 2)
    return round(x)

out = []
with Path(__file__).with_name("Prime-transfer-pairing.csv").open(encoding="utf-8-sig", newline="") as src:
    for row in csv.DictReader(src):
        N, late, both = (int(row[a]) for a in ("N", "late", "both_late"))
        d = count(row, "disagree")
        d0 = count(row, "central_diff")
        assert 0 <= both <= late <= N and d == 2 * (late - both)
        assert d0 % 2 == d % 2 == 0
        assert d // 2 + both == late
        v = 2 * d0 - d // 2
        out.append((row["m"], row["D"], N, d0, d, both, v, f"{v/N:.9f}"))
assert len(out) == 12
print("m,stride,size,central_diff_count,late_diff_count,both_late,combined_numerator,combined_value")
for line in out:
    print(*line, sep=",")
print("All arithmetic checks passed.")
