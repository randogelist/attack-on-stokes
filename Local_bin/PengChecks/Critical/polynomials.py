"""Two exact coefficient tests for the critical power proof. Standard Python."""
from math import comb

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v

def cube(p):
    return mul(mul(p,p),p)

def sub(a,b,factor=1):
    return [(a[i] if i<len(a) else 0)-factor*(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]

def positive(p,n):
    while p and p[-1]==0:
        p.pop()
    if len(p)!=n or min(p)<=0:
        raise ArithmeticError(p)
    print("All",n,"coefficients are positive in increasing degree order")
    print(p)

# B = 40(1+q^3)^4 - 140 q^3(1+q^3)^2 + 28 q^6.
d=[1,0,0,1]
d2=mul(d,d)
B=sub([40*v for v in mul(d2,d2)],[0,0,0]+d2,140)
B[6]+=28
A=[40,0,0,-10,4,0,4,-10,0,0,40]
p=sub(cube(B),mul(cube(A),d2))
# Coefficients in x = q-1.
positive([sum(v*comb(j,i) for j,v in enumerate(p) if j>=i)
          for i in range(len(p))],34)

# Substitute s=1/(1+x) and clear (1+x)^18.
r=sub(mul(cube([3,0,0,1,2]),d2),cube([1,0,0,1,0,0,1]),27)
positive([sum(v*comb(18-j,i) for j,v in enumerate(r) if 18-j>=i)
          for i in range(19)],15)

# The rational comparisons used in the lower and upper bounds.
from fractions import Fraction as Q
if not (3**3<4*Q(189,100)**3 and Q(31,100)**3< Q(1,32)
        and 4**3*2**7*4**3<81**3
        and 18*(Q(3,400)+Q(1,400**3)) < Q(3,20)):
    raise ArithmeticError("constant comparison")
print("PASS")
