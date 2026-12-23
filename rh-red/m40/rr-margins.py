"""Exact rational bounds for the 98 small moduli and the B-Tier constants.
Run with standard Python 3. No floating point arithmetic is used for any test.
"""
from fractions import Fraction as Q
from math import gcd

def root_lower(n, k, scale=10**8):
    target = n * scale**k
    lo, hi = 0, target + 1
    while hi > lo + 1:
        m = (lo + hi) // 2
        if m**k <= target:
            lo = m
        else:
            hi = m
    assert lo**k <= target < (lo+1)**k
    return Q(lo, scale)

def log_unit(z, m=16):
    assert 1 <= z <= 2
    t = (z - 1) / (z + 1)
    lo = 2 * sum(t**(2*i+1)/(2*i+1) for i in range(m))
    return lo, lo + 2*t**(2*m+1)/((2*m+1)*(1-t*t))

l2, u2 = log_unit(Q(2))

def logs(n):
    k = n.bit_length() - 1
    l, u = log_unit(Q(n, 2**k))
    return k*l2+l, k*u2+u

def dec_lower(x):
    j = (10**8*x).__floor__()
    return f"{j//10**8}.{j%10**8:08d}"

assert Q('.693') < l2 <= u2 < Q('.69315')
gamma_lo = sum(Q(1,j) for j in range(1,17))-4*u2-Q(1,32)
logpi_lo = logs(31415)[0]-logs(10000)[1]
assert gamma_lo >= Q('.5768') and logpi_lo >= Q('1.1445')
zeta_lo = sum(logs(p)[0]/n**2 for p, ns in
              [(2,[2,4,8,16]),(3,[3,9]),(5,[5]),(7,[7]),(11,[11]),(13,[13])]
              for n in ns)
assert zeta_lo > Q('0.5')
assert 4 < logs(100)[0] < logs(100)[1] < Q('4.606')
L = Q('4.606')
assert ((7+6*L+3*L**2/l2)/1000+(26+L)/10**6) < Q('.127')
assert Q('.424')*10 - L + Q('1.414') - Q('.127') - Q('.7125') > 0
for r in range(1,31):
    assert r//2+r//3+r//5 >= r-1

def lower_margin(q):
    d = sum(gcd(q,j)==1 for j in range(1,q+1))
    Y = q*256*(256+q)
    L = logs(q)[1]
    Z = Q('.30') if q == 2 else L - Q('1.414') + (3-L)/d
    E = (7 + 3*L + (1 + L/l2)*logs(Y)[1])/root_lower(Y,2) + (26+L)/Y
    D = Q('.555') + Q('1.575')/root_lower(Y,6)
    H = 4*q*root_lower(q,2)/(4*(1+Q(q,256))+2*Q('1.415'))
    return H/d-Z-E-D

checks = [(lower_margin(q),q) for q in range(2,100)]
v,q = min(checks)
assert len(checks)==98 and v > 0
print("Small moduli checked =",len(checks))
print("Least certified margin >=",dec_lower(v),"at q =",q)
print("Ten terms of the zeta sum >=",dec_lower(zeta_lo))
print("Euler constant + log pi >=",dec_lower(gamma_lo+logpi_lo))
print("All rational checks passed.")
