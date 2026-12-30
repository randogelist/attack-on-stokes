"""Finite audit for Collatz-r7-paper.md. Standard Python 3, no imports from Lean.
Exact comparisons use integers/Fraction. A few diagnostic Fourier checks use complex floats.
"""
from fractions import Fraction as F
from math import comb, factorial
from cmath import exp, pi
from itertools import product
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
def pow_lt(x,p,q,y):
    # x**(p/q) < y for positive rationals
    assert x>0 and y>0 and F(x)**p < F(y)**q, (x,p,q,y)
def exp_gt(x,y):
    assert x>0 and sum(F(x)**j/factorial(j) for j in range(40)) > y
N=2**16
# Short indices, sizes and one-bit case
assert (F(99,100)/F(999,1000))**25 < (1-F(102,N))**128
assert (1-F(1024,N))**-6 < F(11,10)
assert F(966,1000)**48 < F(1,4)
assert (4*F(966,1000)**2-2)**2>3 and 4*F(966,1000)**2>2
assert 2*F(966,1000)**99 < F(7,100)
pow_lt(3,1000,1,2**1585)
assert F(1585,1000)+F(21,N) < F(1586,1000)
assert F(13,1024)<F(2,100)
# Bound G*l^(3/4) using m>=a*l, g<=log2(l)+3 at l>=2^b
for b,a,C,A,B,J in [(10,F(1,2),4,F(121,100),F(257,100),F(2,100)),
                     (16,F(98,100),F(14,10),F(74,100),F(56,100),F(1,100))]:
    assert 48*b+1 <= (1-a)*2**b
    assert (2*a*A*A-F(1,2**(b//2)))>0
    assert (2*a*A*A-F(1,2**(b//2)))**2>1/a
    assert B**4*a**4*2**b > 16*(b+3)**2
    assert J**4*2**(3*b)>16
    assert A+B+J<C
# Induction across the kink and exceptional tails
pow_lt(F(100,74),32,1,2**15)   # -log2(.74)<15/32
pow_lt(F(5,2),3,1,2**4)
pow_lt(F(400,79),32,1,2**75)
pow_lt(2,23,10,F(400,79))
pow_lt(F(16,9),2500,1,2**2116)
assert 4**300*2**450*3**300 < 2**(16*97)  # .75 - .32*(4/3)=97/300
assert (F(14,10)*F(9,16)+F(18,100))<1
assert 2*F(95,10000)**2/F(1586,1000)>F(1,9000)
assert F(N,9000)>F(32,100)*16
exp_gt(F(N,9000),F(25600,18))
# Energy, cutoff and total loss
T=2**39
assert T//10>=2**35
assert 16*35*1100**2 < 2**35
assert F(1,10)-F(1,2*2**35)-F(1,1100)>F(99,1000)
assert F(99,1000)*(F(1,10)-F(1,T))>F(1,102)
assert F(1,2)+F(2,1100)+F(1,2**35)<F(5019,10000)
pow_lt(3,5019,8000,2)
assert (F(31,32)*2)**5 > 3**3
assert 3**2*9**3*512 < 2**22
pow_lt(102,100,1,2**668)
assert 8+F(4,25)*(F(3232,100)**2-256)>134
assert F(8,25)*F(3232,100)>10
assert 4**4<10**3 and 39**5<128**4
assert 11-2+7-134==-118
assert 2**(4*(8-28*35+118)) < T**3
assert T//1000>20000*200
assert 13<16
assert T**11 < (7*2**(113-8))**4
pow_lt(3,101,200,F(7,4))
assert F(101,200)+F(101,899)+F(2,T)<F(5,8)
assert 3**5<2**8
assert F(1,2)*(1-F(25,26))>F(1,64)
assert F(1,64)-F(1,256)>F(1,128)
# Fixed-depth residue coverage, exact power bookkeeping
b=2**28
E=48*b
k=32*b
h=T//2
assert E==3*2**32 and k==2**33 and h==1024*b
assert E+22*46*b>=h+k and b//2**22==64
assert 4<=3**2 and 62*k>h+k
assert 2*k==2**34 and E<2**34 and 2*k<2**40
print("Rational comparisons passed. New depth = 2^34 * 3^(3 * 2^32).")

def off(w):
    # affine constant in 2^len H^len(n)=3^wt n + offset
    c=0
    for j,d in enumerate(w):
        if d: c=3*c+2**j
    return c

def words(n):
    return product((0,1), repeat=n)

# The sign pairing and the exact sum of squares 1/8 for small blocks
for g in range(3,11):
    P=2**g
    xx=[]
    for v in words(g-1):
        a,b1=[off(v+(c,))*pow(3,-sum(v)-c,P)%P for c in (0,1)]
        assert (b1-a)%P==P//2
        xx.append(a)
    assert len(set(z%(P//2) for z in xx))==P//2
    assert len({pow(3,j,P) for j in range(P//4)})==P//4
    roots=[exp(2j*pi*j/P) for j in range(P)]
    vals=[sum(roots[(pow(3,j,P)*z)%P] for z in xx)/P for j in range(P//4)]
    assert abs(sum(abs(v)**2 for v in vals)-.125)<1.e-10
# Direct validation of the ideal signed convolution, independently of Parseval
for g in range(3,7):
    for m in (3,6):
        P=2**g
        def p(j): return F(comb(m,j),2**m) if 0<=j<=m else F(0)
        for K in range(g+m+1):
            direct=sum(exp(2j*pi*(5*off(w)%P)/P) for w in words(g+m) if sum(w)==K)/2**(g+m)
            via=sum(exp(2j*pi*(5*pow(3,K-sum(v),P)*off(v)%P)/P)*
                    (p(K-sum(v))-p(K-1-sum(v))) for v in words(g-1))/P
            assert abs(direct-via)<1.e-10
# Test forward/inverse positions in miniature window constructions
for k0,N0 in ((2,9),(3,3),(3,9)):
    for xs in product(range(N0),repeat=k0):
        pos=[2*(N0*(k0-1-j)+xs[j]) for j in range(k0)]
        w=tuple(int(i in pos) for i in range(2*k0*N0))
        assert off(w)==sum(3**j*2**pos[j] for j in range(k0))
        z=4*2**len(w)-off(w)
        if z%3**k0==0:
            y=z//3**k0
            assert y>0
            for bit in w:
                assert bit==y%2
                y=(3*y+1)//2 if bit else y//2
            assert y==4
print("Small block, sign pairing, Fourier and word-position tests passed.")

# Verify the exact real/modular split (5) with both signs of the centered
# representative. Sum exponents as rationals, with no numerical tolerance.
checked=0
for ell in range(1,7):
    for g0 in range(1,5):
        length=ell+g0
        D=3**(ell+3)
        for odd in (-5,-1,1,5):
            Z=odd*2**ell
            assert 2*abs(Z)<D
            inv=pow(2**length,-1,D)
            for w in words(length):
                offset=off(w)
                old=F((Z*inv*offset)%D,D)
                new=F(Z*offset,D*2**length)-F(odd*pow(D,-1,2**g0)*offset,2**g0)
                assert (old-new).denominator==1
                checked+=1
print("Exact modular phase splits checked:",checked)

# Small exact tests of the mass-to-layer projection, including the 3^k factor.
def inverse_layer(y,steps):
    layer={y:1}
    for _ in range(steps):
        nxt={}
        for endpoint,mass in layer.items():
            nxt[2*endpoint]=mass
            if endpoint%3==2:
                nxt[(2*endpoint-1)//3]=3*mass
        layer=nxt
    return layer
for a in range(1,10):
    for y,mult in inverse_layer(4,a).items():
        for q in range(1,9):
            joint=inverse_layer(4,a+q)
            for n,mass in inverse_layer(y,q).items():
                assert joint[n]==mult*mass
print("Exact inverse-layer projections passed.")
