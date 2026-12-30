"""Audit of the shortened-window Collatz bound. Python 3.11+ with NumPy.
Integer / rational Fourier bounds, outward-rounded induction, scalar cross-checks.
These computations do not check the analytic deductions in Lean.
Run with: python Collatz-windows-check.py
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt, log2, log, exp, sqrt, pi
import numpy as np
if not __debug__:
    raise RuntimeError("Enable assertions, run without -O")

def unit_root(g,R):
    # cos and sin at 2*pi/2^g for g>=2. Rational Taylor to degree 32.
    # Error in each coordinate <1/R before rounding.
    x=F(3141592653589793,10**15)*2/2**g
    c=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(17))
    s=sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(16))
    assert F(2,10**15)+F(2**33,factorial(33))<F(1,10*R)
    return round(R*c),round(R*s)

def upper_norm(re,im):
    v=re*re+im*im
    # sqrt only proposes an integer, its upper bound is checked exactly
    z=np.sqrt(v).astype(np.int64)+1
    assert np.all((0<z)&(z<2**31)) and np.all(z*z>=v)
    return z

def arc_scan(v,R,b,c):
    # Every circular interval of any length, including repeated wraps
    drift=v*10**6-R*b
    assert sum(map(int,drift))<0
    now=peak=0
    for _ in range(2):
        for x in drift:
            now=max(0,now+int(x))
            peak=max(peak,now)
    assert peak<R*c
    print("Circular excess at slope", b/10**6, "at most", peak/(R*10**6))

def fourier():
    R=2**30
    W=np.array([[R,0],[-R,0]],dtype=np.int64)
    A=np.array([[[R//2,0]]],dtype=np.int64)
    for g in range(2,21):
        c,s=unit_root(g,R)
        x,y=W.T
        B=np.empty((2**g,2),dtype=np.int64)
        B[::2]=W
        B[1::2,0]=(c*x-s*y)//R
        B[1::2,1]=(s*x+c*y)//R
        W=B
        # A[row, j] is the rounded coefficient for k=2*row+1 and weight j.
        M=2**g
        k=np.arange(1,M,2,dtype=np.int64)
        h=k*pow(3,-1,M)%M
        out=np.zeros((M//2,g,2),dtype=np.int64)
        out[:,:-1]=A[k%(M//2)//2]
        C=W[h,0]; S=W[h,1]
        idx=h%(M//2)//2
        for j in range(g-1):
            X=A[idx,j,0]; Y=A[idx,j,1]
            out[:,j+1,0]+= (X*C-Y*S)//R
            out[:,j+1,1]+= (X*S+Y*C)//R
        A=out//2
    # k=3^j mod 2^20. Conjugation covers the other coset.
    Q=2**18
    order=np.fromiter((pow(3,j,2**20)//2 for j in range(Q)),dtype=np.int64)
    assert len(set(map(int,order)))==Q and pow(3,Q,2**20)==1
    X,Y=A.sum(axis=1).T
    V=upper_norm(X,Y)+1200
    B=sum(abs(j-10)*upper_norm(A[:,j,0],A[:,j,1]) for j in range(20))+12000
    arc_scan(V[order],R,563,177000)
    arc_scan(B[order],R,5020,1065000)
    print("Full period covered:",Q)
# Outward-rounded proof of the primitive coefficient envelope
R=2**60
def ceildiv(n,d):return (n+d-1)//d
def up(t):return ceildiv(t.numerator*R,t.denominator)
def root(t):return F(isqrt(t.numerator*R*R//t.denominator)+1,R)
def ends(J,div):
    a=1
    while a<=J:
        b=min(J,a+a//div)
        yield a,b
        a=b+1
def charge(l):
    rho=F(966,1000)
    cost=[(F(697,1000),1)]
    if l<221:
        cost.append((F(1,2)+F(314,1000)*rho**(l-1),1))
        for m in range(2,31,2):
            if l<m:continue
            r=l-m
            num=sum(comb(r,t)*min(2000*2**r,786*(m+1)*3**t) for t in range(r+1))
            cost.append((F(comb(m,m//2),2**m)+F(num,1000*4**r),1))
    # Float scores select a witness only. Recompute the price as a rational upper bound.
    for g in (1,20):
        cand=[]
        for r in range(10,min(l-1,520),5):
            m=l-r
            if g==20 and m<32:continue
            main=1/sqrt(1.5*m) if g==1 else .30/m+.0018/sqrt(m)+4/m**1.5
            cand.append((main+sqrt(1.572*(m+g))*.966**r,r))
        if not cand:continue
        r=min(cand)[1]
        m=l-r
        A=root(F(2,3*m)) if g==1 else F(3,10*m)+(F(18,10000)+F(4,m))*root(F(1,m))
        cost.append((A+root(F(1572*(m+g),1000))*rho**r,g))
    v,g=min(cost)
    return up(v),g

def U(i,upper):
    # floor or upper round at grid 2^-60
    if i==0:return R
    return min(isqrt(R*R//(3*i+1)),R*(5*2**24)//i**4,R*2**49//i**6)+upper

def induction():
    J=65536
    # exp(-1/8) < 0.882497 by even Taylor through degree 6
    rho=F(882497,10**6)
    assert sum(F((-1)**j,8**j*factorial(j)) for j in range(7))<rho
    tail=[up(rho**(j*j)) for j in range(1,20)]
    assert tail[-1]==1
    l0=[]; indexes=[]; masses=[]; sizes=[]
    for l,h in ends(2*J,400):
        l0.append(l);indexes.append(len(masses))
        G,g=charge(l)
        N=h+g
        for j,L in enumerate(tail,1):
            if G>L:
                masses.append(G-L)
                sizes.append(min(N,ceildiv(2*N+isqrt(j*j*N)+1,4)))
                G=L
        assert G==1
    # Price the residual tail separately by one grid unit.
    M=np.array(masses,dtype=np.int64)
    S=np.array(sizes,dtype=np.int64)
    base=2**30
    H,L=M>>30,M%base
    start=np.array(indexes,dtype=np.int64)
    UU=np.array([U(i,1) for i in range(J+1)],dtype=np.int64)
    worst=0;count=0
    for a,b in ends(J,600):
        if b**8<=(3*b+1)*(25*2**48):continue
        idx=int(np.searchsorted(l0,(1585*(b+1))//1000-1,side='right'))
        n=indexes[idx] if idx<len(l0) else len(M)
        F1=UU[np.maximum(0,a-S[:n])]
        A,B=F1>>30,F1%base
        # product rounded up after division by 2^60. Low-low term <1.
        costs=H[:n]*A+((H[:n]*B+L[:n]*A)>>30)+2
        bound=int(np.add.reduceat(costs,start[:idx]).max())+1
        den=U(b,0)
        assert 100*bound<99*den,(a,b,bound/den)
        if bound/den>worst:worst=bound/den;witness=(a,b,l0[np.add.reduceat(costs,start[:idx]).argmax()])
        count+=idx
    print("Induction rectangles:",count,"largest ratio",worst,witness)
def scalar_checks():
    # Basic trigonometric and scalar bounds. Use generous margins.
    # Rational enclosure of pi from Machin's formula and alternating series.
    def atan_bounds(v):
        a=sum(F((-1)**j,(2*j+1)*v**(2*j+1)) for j in range(16))
        return a,a+F(1,33*v**33)
    a,b=atan_bounds(5); c,d=atan_bounds(239)
    assert F(3141592653589793,10**15)<16*a-4*d<16*b-4*c<F(3141592653589794,10**15)
    assert (1+sqrt(3))/(2*sqrt(2))<.966 and pi/2<1.572
    assert (1+sqrt((2+sqrt(2))/4))/2<.962 and .5+pi/16<.697
    assert sqrt(pi/8)/2<.314 and 3.14<pi<3.144 and log2(3)<1.585
    assert 214**8<=(3*214+1)*(5*2**24)**2
    assert (5*2**24)*500**2<2**49
    assert .962*(215/213)**4<1 and .962*(500/498)**6<1
    assert 1.585*(215+1)-1+20<1.7*215
    assert .3**2/3.4>.026>max(4/215,6/500)
    for i in [215,500]:
        assert exp(-.026*i)<U(i,0)/R
    assert 4*sqrt(2/3.14)<3.2
    assert (.177+.000563*3)*4/3.14+.00502*(4*sqrt(2)+2*sqrt(1+3/32)*3.2)<.30
    assert .000563*(2/sqrt(1.5)+4/3.14*sqrt(1+2/32))<.0018
    assert (1.065+.00502*24)*3.2<4
    # Infinite range after the finite certificate
    I=65536
    assert .697*(1-1024/I)**(-6)<1
    assert 40*log2(.966)<-.5
    for l,q,g in [(1024,.51,.00086),(32768,.60,.000021),(65536,.82,.000013)]:
        m=l-40*log2(l)-1
        assert .30/m+.0018/sqrt(m)+4/m**1.5+sqrt(1.572*(l+20))*.966**(40*log2(l))<g
        assert g*(1-q)**(-6)+.001<1
    assert 1+20/I<1.001 and 1.585+21/I<1.586
    for n,q in [(1.001,.60),(1.586,.82)]:
        rate=2*(q-n/2)**2/n
        assert 6/I<rate and I**6*2**(-49)*exp(-I*rate)<.001

    T=3000000
    h=1546000
    assert .515*T+100<h and .515+100/T<.516
    ratio=F(3**14,2**25)
    S=sum(F(3**(14*j//25+1),2**j) for j in range(1,26))/(1-ratio)
    assert S<F(2286,100)
    assert 3*(3**.56/2)**1000<.01 and (S+F(2,100)-1)/4<F(547,100)
    assert (.82-.516*1.585)*T>7 and 2**(-7)<.01
    assert 5.5*(.03*.848+201/T)<.142
    assert .153*T-1>.15299*(T+1)
    assert .847*T+2<.848*(T+1)
    assert .00045*(.027*T-1)>36.4*(T+1)/T
    assert 18.80<log2(.15299*T)<log2(.153*T)<18.81 and 1/(log(2)*18.81)<.09
    assert .196*.15299/2-.5/T-sqrt(.196*.153*18.81/T)>.01454
    assert .5+sqrt(18.81/(.15299*T))+1/(.15299*T)<.507 and .507*1.585<.804
    assert 2*sqrt(.196*.153)+1/sqrt(T*18.8)<.348
    assert .75*log2(3)-1>.188
    assert 1+(3*18.8+.585)/(2*.188)<9*18.8
    assert 2/log(2)-2>.88
    es=.174*1.5*sqrt(.142)*18.81*T**2*2**49/(.01454*T)**6/3.91
    bs=.142*T**2*(10*exp(-37.6)/.88+2/(.15299*T)**3+3*exp(-36.4)/34.4)
    assert es<.349 and bs<.001
    c=[1]
    for v in range(1,65):
        c=[(x+y)*int(25*j<=14*v+25) for j,(x,y) in enumerate(zip([0]+c,c+[0]))]
    survival=sum(n*(1-exp(.48*(j-.56*64-1))) for j,n in enumerate(c))/2**64
    assert survival>.443 and .443-2*exp(-12)>.44
    assert .44-.001-.349>1/16
    print(f"Persistence checks: linear survival >= {survival:.9f}, sum e <= {es:.9f}, sum b <= {bs:.9f}")

    E=150000; k=179000; s=1568
    for u,t in [(12,.75),(64,.9)]:
        Y=3**u
        assert .99*Y/log2(Y)-1-Y**t/2>17000>2*14**3
        assert .99*Y**(1-t)*(1-1/log(Y))/log2(Y)>t/2
    assert 14**2/3**12<.01 and 2*s/3**12<log(2)
    assert log(1+3**-12)/log(3)<.001*12
    for r in range(2,15):
        assert 8*factorial(r)*2**r<=3**(3*r)
        assert r*(log(126000/(64*r))/.899+log(64/12)/.749)+2<=111
        assert s-111*r>=r
        assert 12*r*(r*(r+1)//2-r)+3*r+112*3*r<=20034
        assert r+1+sum(r//3**i for i in range(1,4))<50
    assert h+k==11*E+E//2
    assert s**13*3**50*(3**15+s)<3**200
    assert (E//4-20234)/(2*s)>5.5
    assert 3**-5.5+2/3**16<3**-5.4
    assert 10*(k+h//2)-54*k==-146000 and sqrt(.142*(T+1))<1000
    assert E*k==26850000000 and 2*k==358000
    print("Moment and path checks: weighted error < 1000 * 3^(-14600), depth 358000 * 3^150000")

fourier()
induction()
scalar_checks()

from collections import Counter
from itertools import product
from cmath import exp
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

# Verify the exact real/modular split (4) with both signs of the centered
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

# Check (14) against direct legality, with and without restricting the words.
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

# Weighted Fourier identity, also outside the complete-period range h<=E.
for E0,h0,k0 in [(1,3,2),(2,3,2),(1,3,3)]:
    L=3**E0
    M=3**(h0+k0)
    H=3**h0
    P=[F((x*x+5*x+3)%13,15) for x in range(H)]
    direct=F()
    phases=[]
    terminal=pow(4,k0*L+1,M)
    for tail in words(k0-1):
        ep=(0,)+tail
        for xs in product(range(L),repeat=k0):
            off0=sum(3**j*2**ep[j]*pow(4,L*(k0-1-j)+xs[j],M) for j in range(k0))
            phases.append((off0-terminal)%M)
            if (terminal-off0)%3**k0==0:
                direct+=P[(terminal-off0)//3**k0%H]
    roots=[exp(2j*pi*x/M) for x in range(M)]
    phat=[sum(float(P[x])*roots[(x*c*3**k0)%M] for x in range(H))/H for c in range(H)]
    four=sum(phat[c%H]*sum(roots[(c*x)%M] for x in phases)/len(phases) for c in range(M))
    assert abs(four-float(3**k0*direct/len(phases)))<1e-10
print("Weighted character identity passed.")
