"""Numerical audit for Collatz-optimized.md. Run with Python 3.11+.
Scalar bounds use Decimal with 60 significant figures and slack.
These are numerical checks, not directed interval arithmetic or a Lean proof.
Integer identities use exact arithmetic. Fourier spot checks use complex doubles.
"""
from decimal import Decimal as D, getcontext
from itertools import product
from math import comb, factorial, pi
from cmath import exp
from fractions import Fraction as F
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active")
getcontext().prec=60
two=D(2)
P=D(22)/7
ln2=two.ln()
def log2(n): return D(n).ln()/ln2
def sqrt(n): return D(n).sqrt()
def B(x): return x/2 if x<=10 else 5+D(".165")*(x*x-100)
def C(v):
    y=log2(v)
    m=v-43*y-1
    g=y/2+6
    return v**D(".75")*(sqrt((1/(8*sqrt(v))+1/sqrt(D("1.5")*m))/(2*m))*
           (1+sqrt(2)*g/sqrt(m))+sqrt(P*(v+g)/2)*D(".966")**(43*y))

# Section 1. All binomial tails here are one-sided.
assert log2(3)<D("1.585") and (1+sqrt(3))/(2*sqrt(2))<D(".966")
assert D(".30")**2 / D("3.4") > D(".026") > D("3.3")/1024
assert 5*ln2 < D(".026")*1024
assert (1+sqrt((2+sqrt(2))/4))/2 < D(".962")
assert D(".962")*(1-two/1024)**D("-3.3") < 1
assert D(".5")+P/16 < D(".697")
assert D(".5")+sqrt(P)*D(".966")**99 < D(".57")
assert 1/D(7)+sqrt(33*P/2)*D(".966")**168 < D(".165")
X=log2(1536)
for length,sq,sg in [(100,'.08','.697'),(200,'.135','.57'),(512,'.35','.165')]:
    q,G,n=D(sq),D(sg),D(length)/1024
    z=G*(1-q)**(-D(".33")*X)+two**B(X)*(-2048*(q-n/2)**2/n).exp()
    w=G*(1-D(length)/1536)**(-D(".33")*X)
    assert q>n/2 and z<D(".947") and w<D(".929")
    print(f"Small block up to {length} bits: {z:.9f}, {w:.9f}")
assert C(D(512)) < D('4.5') and 43*log2('.966')<D('-1.25')
assert D('10.5')/512 < D('.021') and D('1.021')*D('1.585')*1025/1024 < D('1.7')
assert D('4.5')*D(512)**D('-.75')*D('.489')**D('-3.3') < D('.45')
rows="""10 11 0.6 0.845 0.89
11 12 0.6 0.82 0.865
12 12.5 0.6 0.8 0.846
12.5 13 0.6 0.8 0.837
13 14 0.6 0.8 0.832
14 15 0.6 0.78 0.823
15 16 0.6 0.78 0.816
16 17 0.6 0.78 0.811
17 18 0.6 0.78 0.806
18 20 0.6 0.78 0.803
20 22 0.6 0.78 0.799
22 25 0.6 0.78 0.796
25 30 0.6 0.78 0.794
30 inf 0.6 0.78 0.793"""
bands=[('.5','1'),('1','1.5'),('1.5','1.585')]
bounds=[]
for row in rows.splitlines():
    a,b,*caps=map(D,row.split())
    I=two**a
    for (low,high),q in zip(bands,caps):
        L,H=D(low),D(high)
        n=H+(D('1.6')+(a+1)/2+6)/I
        lam=-log2(1-q)
        rate=2*I*(q-n/2)**2/n
        assert q>n/2 and rate>D('.33')*a
        points=[a]
        if b.is_finite(): points.append(b)
        else: assert D('.33')*lam<D('.75')
        if a<10+lam<b: points.append(10+lam)
        gain=max(B(x)-B(x-lam)-D('.75')*x for x in points)
        # For a very large rate use a larger exponential to avoid underflow.
        tail=two**B(a)*(-min(rate,D(10000))).exp()
        val=C(L*I)*L**D('-.75')*two**gain+tail
        bounds.append((val,a,b,L))
        assert val<D('.834'), (val,a,b,L)
assert len(bounds)==42
v,a,b,L=max(bounds)
print(f"42 long-block bounds: worst {v:.10f} on [{a},{b}] at lower band edge {L}")

# Sections 2-3. Use monotone lower or upper bounds, including floor losses.
T=two**26
h=35000000
E=2**21
k=2**21
assert 16*sqrt(log2(T+1)/T)<D('.01') and T/2+16*sqrt(T*log2(T+1))<34223000<h
assert 3/(2-D(3)**D('.56'))<21 and D('.63')*log2(3)<1
assert D('.812')*D('.63')>D('.51')
assert 22*(32*sqrt(D('.831'))+1/sqrt(T*26))<700
assert D('.17')*T-1>D('.1699')*(T+1)>2**23
assert D('.018')*T-1>D('.0179')*(T+1)
assert D('.83')*T+2<D('.831')*(T+1)
r0=two**23
assert (D('.1')-D('.5')/r0-sqrt(D('.2')*23/r0))*D('.1699')>1/D(60)
assert sqrt(D('.2'))+sqrt(D('.8'))<D('1.35')
assert D('.5')+D('1.35')*sqrt(23/r0)+1/r0<D('.503')
assert D('.503')*log2(3)<D('.8')
assert 2*sqrt(D('.2')*D('.17'))+1/sqrt(T*23)<D('.37')
assert 8*D('.1699')>D('1.3')>D('1.35')*sqrt(D('.17'))+1/sqrt(T*26)
gamma=D('.75')*log2(3)-1
assert gamma>D('.188') and 1+(3*23+D('.585'))/(2*gamma)<9*23
assert D('.185')*3*sqrt(700)<15
assert B(26-log2(60))>55 and D('.33')*(26-log2(60))>D('6.6')
assert log2('.83')>D('-.3')
assert D(128)*D('.0179')/D('.831')*(1-D('.3')/26)>D('2.6')
assert D('.0072')*D('.0179')*T>26*D('2.6')
assert D(26)**D('1.25')<64 and D('1.25')/26/ln2<D('.1') and D('.5')/26/ln2<D('.05')
assert 2/ln2-D('.55')>D('2.3') and 3-D('.55')>D('2.3')
e_total=15*64*two**(-55)*T**D('1.75')/D('4.75')
b_total=700*sqrt(T*26)*T*(8*D(-46).exp()+2*two**(-69)+3*D('-67.6').exp())/D('1.3')
assert e_total<D('.28') and b_total<D('.005')
assert 2*(two**(-512)+two**(-511)/511)<D('.001')
assert 1-D('-.48').exp()-D('.001')>D('.38')
assert D('.38')-D('.005')-D('.28')>1/D(16)
print(f"Persistence: sum e <= {e_total:.10f}, sum b <= {b_total:.10f}")

# Sections 4-6. None of the large path lengths needs to be expanded.
assert 3**32*(1/D(6*E)-1/D(3**20))>4*24**3
assert 21*24+E*D(-10).exp()<768
for r in range(2,25):
    K=r*(r+1)//2
    assert 24*r**3*2**r*factorial(r)<3**200
    assert 2*12*r*r < 3**(32*(r-1))
    assert 768*K+10*r*200<280000
    assert (2*r*r)**2<3**768 and 2*r*r>=2*K
assert 4*(h+k)-E<=24*3*E and 3*E//8-1>E//4+25
for d in range(2,25):
    r=d-1
    assert d+sum(r//3**i for i in range(1,5))<50
    s=12*r*r
    assert s**(r-1)*3**50*(3**20+s)<3**300
    assert E//4-280300 > 19*2*s
assert 3**2+2 < 3**3
assert h+k-18*k==-651584 and E*k==2**42
assert 2*k==2**22 and (3*2**32)//E==6144
print(f"Window check: 3^({h+k-18*k}) tail, depth 2^22 * 3^(2^21)")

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

# Orthogonality after splitting by weight, and the second differences.
for g in range(3,10):
    M=2**g
    for j in range(g):
        xs=[off(v)*pow(3,-j,M)%M for v in words(g-1) if sum(v)==j]
        A=[sum(exp(2j*pi*(z*pow(3,i,M)%M)/M) for z in xs)/M for i in range(M//4)]
        assert abs(sum(abs(v)**2 for v in A)-comb(g-1,j)/2**(g-1)/8)<1e-10
for m in range(1,51):
    def pm(n,t): return F(comb(n,t),2**n) if 0<=t<=n else F(0)
    for t in range(m+3):
        lhs=pm(m,t)-2*pm(m,t-1)+pm(m,t-2)
        rhs=4*((m+2-2*t)**2-(m+2))*pm(m+2,t)/((m+2)*(m+1))
        assert lhs==rhs

# Check (15) against direct legality, with and without restricting the words.
checked=0
for d in range(1,7):
    for w in range(d+1):
        layer=[v for v in words(d) if sum(v)==w]
        for group in (layer,layer[::2]):
            Q=3**(w+1)
            hist=Counter(off(v)%Q for v in group)
            def mass(z,group):
                return sum(3**sum(v) for v in group if (pow(2,len(v))*z-off(v))%3**sum(v)==0)
            ext=[(c,)+v for v in group for c in (0,1)]
            for z in range(1,Q+1):
                old=mass(z,group)
                new=mass(z,ext)
                v=(2**d*z+3**w)%Q
                rhs=3**w*(2*hist[v]-hist[(v+3**w)%Q]-hist[(v+2*3**w)%Q])
                assert new-2*old==rhs
                checked+=1
print("Exact signed increment tests:", checked)

# Conditional tilt of the suffix martingale on short fair words.
for b in range(1,11):
    for barrier in (1,2,4,8):
        total=F()
        tilt=F()
        for w in words(b):
            hit=next((v for v in range(1,b+1) if 3**sum(w[-v:])>barrier*2**v),b+1)
            if hit>b: total+=F(off(w),4**b)
            tilt+=F(3**sum(w)*min(hit,b),4**b)
        assert total<=tilt/4
print("Stopped fair-word offset checks passed.")

# Small binomial expansions modulo 3^D including leading denominators.
for a in range(2,7):
    for degree in range(2,10):
        for v in range(1,a):
            D0=degree*a+v
            M=3**D0
            A=pow(4,3**(a-1),M)-1
            coeff=[]
            for j in range(degree+1):
                num=A**j
                den=factorial(j)
                while den%3==0:
                    assert num%3==0
                    num//=3
                    den//=3
                coeff.append(num*pow(den,-1,M)%M)
            den=F(degree*coeff[-1],M).denominator
            assert den==3**(v+sum((degree-1)//3**k0 for k0 in range(1,4)))
            for n in range(20):
                acc=0
                falling=1
                for j,c in enumerate(coeff):
                    acc+=falling*c
                    falling*=n-j
                assert (acc-pow(4,n*3**(a-1),M))%M==0
print("Polynomial reductions and exact denominators passed.")

# Count matches over all parity choices. For h <= E the character identity
# gives the exact answer for every residue. Check fixed-length words are unique.
for E0,h0,k0 in ((1,1,2),(2,2,3),(3,2,3)):
    L=3**E0
    freq=Counter()
    seen=set()
    for tail in words(k0-1):
        eps=(0,)+tail
        single=Counter()
        for xs in product(range(L),repeat=k0):
            pos=tuple(2*(L*(k0-1-j)+xs[j])+eps[j] for j in range(k0))
            assert pos not in seen and all(0<=i<2*L*k0 for i in pos)
            seen.add(pos)
            c=sum(3**j*2**pos[j] for j in range(k0))
            v=4**(k0*L+1)-c
            if v%3**k0==0:
                assert v>0
                start=v//3**k0
                single[start%3**h0]+=1
                freq[start%3**h0]+=1
                for bit in range(2*L*k0):
                    assert start%2 == (bit in pos)
                    start=(3*start+1)//2 if start%2 else start//2
                assert start==4
        expected=3**(1+E0*k0-h0-k0)
        assert len(single)==3**h0 and set(single.values())=={expected}
    assert len(freq)==3**h0 and set(freq.values())=={2**(k0-1)*expected}
    print("Window words enumerated:",len(seen),"matches per class:",freq[0])
print("All miniature window counts and terminal paths passed.")
