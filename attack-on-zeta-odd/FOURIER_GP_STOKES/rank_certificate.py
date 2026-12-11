#!/usr/bin/env python3
"""LEGACY finite-field certificates for the earlier 21-type family.

This file records the earlier selected-row calculations in F_1009.
The preferred degree-complete construction is now documented in
polynomial_rank_certificate.py, which tests the monomial coefficient map
modulo 10007. The present file is retained for historical comparison.
"""
from math import comb, factorial

P = 1009
TYPES = (
    (48,49),(48,51),(48,52),(48,54),
    (50,55),(50,57),(50,58),(50,59),
    (53,61),(53,62),(53,63),(53,64),
    (56,65),(56,66),(56,67),(56,68),
    (60,69),(60,70),(60,71),(60,72),(60,73),
)
CERTS = {
  3:  (1,(0,1,2,3,4,5,6),922),
  5:  (1,tuple(range(12)),157),
  7:  (2,(0,1,2,3,4,5,6,7,9,10,11,14,15,16,20,21,22),289),
  9:  (2,(0,1,2,3,4,5,6,7,9,10,11,14,15,16,20,21,22,27,28,29,35,36),982),
  11: (2,(0,1,2,3,4,5,6,7,9,10,11,14,15,16,20,21,22,27,28,29,35,36,45,55,66,78,91),349),
  13: (3,(0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,19,20,21,22,30,31,34,35,36,37,50,51,55,56,57,77,84),354),
}

def inv(a):
    a %= P
    if not a:
        raise ZeroDivisionError("denominator is not a unit modulo 1009")
    return pow(a,P-2,P)

def mul_lin(f,c,b,D):
    g=[0]*(D+1)
    for j,x in enumerate(f):
        if j>D: break
        g[j]=(g[j]+x*c)%P
        if j<D: g[j+1]=(g[j+1]+x*b)%P
    return g

def div_lin(f,c,D):
    ci=inv(c); g=[0]*(D+1)
    for j in range(D+1):
        g[j]=((f[j]-(g[j-1] if j else 0))*ci)%P
    return g

def conv(f,g,D):
    h=[0]*(D+1)
    for i,x in enumerate(f):
        if i>D: break
        if x:
            for j,y in enumerate(g):
                if i+j>D: break
                h[i+j]=(h[i+j]+x*y)%P
    return h

def power(f,e,D):
    out=[1]+[0]*D; base=f[:]
    while e:
        if e&1: out=conv(out,base,D)
        e >>= 1
        if e: base=conv(base,base,D)
    return out

def make_local_tables(r):
    order=5*r+1; D=order-1; tables={}
    zscalar=inv(factorial(45)**2)
    for k in range(49,104):
        numerator=[1]+[0]*D
        numerator=mul_lin(numerator,152-2*k,2,D)
        for _ in range(r):
            numerator=[x*zscalar%P for x in numerator]
            for i in list(range(1,46))+list(range(107,152)):
                numerator=mul_lin(numerator,i-k,1,D)
        pole={}
        for eta in range(48,75):
            f=[factorial(150-2*eta)%P]+[0]*D
            lo,hi=eta+1,151-eta
            contains=int(lo<=k<=hi)
            for i in range(lo,hi+1):
                if i!=k: f=div_lin(f,i-k,D)
            pole[eta]=(contains,f)
        tables[k]=(numerator,pole)
    return tables

def all_patterns(d):
    out=[]; cur={}
    def rec(j,left):
        if j==len(TYPES):
            out.append(tuple(sorted((a,b,m) for (a,b),m in cur.items() if m)))
            return
        typ=TYPES[j]
        for m in range(left+1):
            if m: cur[typ]=m
            else: cur.pop(typ,None)
            rec(j+1,left-m)
        cur.pop(typ,None)
    rec(0,d)
    return out

def poles_for(r,pat):
    ps=[48]*r+[50]*r+[53]*r+[56]*r+[60]*r+[74]
    for a,b,m in pat:
        for _ in range(m):
            ps.remove(a); ps.append(b)
    return sorted(ps)

def row_for(r,pat,tables):
    order=5*r+1
    counts={}
    for eta in poles_for(r,pat): counts[eta]=counts.get(eta,0)+1
    odd_s=list(range(r+2,6*r,2))
    sums={s-r+1:0 for s in odd_s}
    for k,(num,pole) in tables.items():
        pole_order=sum(m*pole[eta][0] for eta,m in counts.items())
        f=num[:]
        for eta,m in counts.items():
            f=conv(f,power(pole[eta][1],m,order-1),order-1)
        for i in sums:
            j=pole_order-i
            if 0<=j<order: sums[i]=(sums[i]+f[j])%P
    return [comb(s-1,r-1)%P*sums[s-r+1]%P for s in odd_s]

def det_mod(A):
    a=[row[:] for row in A]; n=len(a); d=1
    for j in range(n):
        pivot=next((i for i in range(j,n) if a[i][j]%P),None)
        if pivot is None: return 0
        if pivot!=j:
            a[j],a[pivot]=a[pivot],a[j]; d=-d
        v=a[j][j]%P; d=d*v%P; vi=inv(v)
        for i in range(j+1,n):
            c=a[i][j]*vi%P
            for t in range(j,n): a[i][t]=(a[i][t]-c*a[j][t])%P
    return d%P

def main():
    for r,(d,indices,expected) in CERTS.items():
        pats=all_patterns(d)
        chosen=[pats[i] for i in indices]
        m=(5*r-1)//2
        assert len(chosen)==m
        tables=make_local_tables(r)
        A=[row_for(r,p,tables) for p in chosen]
        actual=det_mod(A)
        assert actual==expected,(r,actual,expected)
        print(f"r={r}, d={d}, rows={m}, det mod 1009={actual}")

if __name__=="__main__":
    main()
