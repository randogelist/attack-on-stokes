"""Exact integer and rational checks for the staged Collatz estimates.
This file checks constants independently, without using Lean or orbit samples.
"""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Run Python without -O to keep the arithmetic checks active.")

def geom(k,x):
    return 2**k*factorial(k)/x/(1-x)**k

def least_power(price,k):
    lo,hi=0,1
    while 25*hi**k<price:
        hi*=2
    while lo+1<hi:
        m=(lo+hi)//2
        if 25*m**k<price:
            lo=m
        else:
            hi=m
    assert 25*(hi-1)**k < price <= 25*hi**k
    return hi

H=16581600
rate=(3**40+1)*50*101**3
assert H==350*8*(2*2960+2) and H<=2**24
assert F(987465,1000000)**2960<=F(1,4*20**12)<=F(1,1000*5**10)
assert F(8,7)*(F(1,1000)+F(6915,8000))+F(1,1000)==F(99,100)
assert H*F(3,2)*geom(2,F(121,128))*1000*5**10<=2**70
assert H*F(3,2)*geom(2,F(121,128))*1000*5<=2**49
assert 3**29<4**23

def stage_costs(parity):
    gs=[13,22,30,39,47,56,64,73,82,90] if parity else [23,31,40,49,57,66,74,83,91,100]
    acc=[]
    for k,g in enumerate(gs,1):
        m=4*g+(26 if parity else 18)
        W=2**(2*g-3)
        low=(16*W)**2 if parity else W**2
        assert H*low<=2**m
        assert m>=(73 if k==1 else 94)
        assert F(1,350)+F(23,29)*(1+F(1,2**m))+F(g+1,2**m)<=F(199,250)
        if parity:
            f=F(5,4*W)*(2*F(663,200)**(g-2)+2*g+10)
        else:
            f=F(4,W)*(4*F(663,200)**(g-2)+2*g+10)
        assert f*5**k <= F(6915,8000)
        P=acc[-1]+m if acc else m//2+1
        assert 2000*geom(k,F(49999,50000))<=2**P
        acc.append(P)
    return acc

old=stage_costs(False)
new=stage_costs(True)
assert old[-1]==2582 and new[-1]==2286 and new[7]==1546
print("Coefficient exponents, original stages",old)
print("Coefficient exponents, refined stages",new)
def tenth(P):
    return rate*(128**10*(4*geom(10,F(3,4))+6*2**P)+geom(8,F(99,100)))
assert tenth(2582)<=25*2**(457*6) and 25*2**457<=10**139
assert tenth(2286)<=25*2**(408*6) and 25*2**408<=10**125
D=least_power(tenth(2286),6)
assert 3**128<=D and 25*D<=10**124
print("Least sixth-power cutoff",D)
assert 2**336>=3**128
assert 11*336 <= 2**(336-322)
assert 3**503 < 2**800
assert F(1,10)-F(1,1000) > F(1,11)
assert F(1,2)+2*F(1,1000)+F(1,2**336)<=F(503,1000)
assert 2**161>=1000
A=F(16+18*6*11**8*2**1546,2**322)
B=geom(6,F(99,100))
price=rate*(A+B)
assert 25*2**(335*4)<price<=25*2**(336*4)
assert 10**102 < 25*2**336 <= 10**103
print("Central estimate fits at exponent 336, decimal top 103")
print("Passed all arithmetic checks.")
