"""Recheck finite arithmetic in Arithmetic-first.md. Standard Python 3 only.
This script checks constants and lift identities, not the analytic proof.
"""
from fractions import Fraction as F
import sys
if not __debug__:
    sys.exit("Run without -O so assertions are active.")

R,L,M,g = 2**298, 2**276, 1800, 70
Q = 4**(g-1)
assert Q*Q == L
assert (2*M+2)*L*1000 <= R
assert 3**1000 < 4**793
assert 794*R+1000*(g+3) < 795*R
assert (F(3,1)**9)/(4**8) < F(7,8)**8
assert F(7,8)**8 < F(1,2)
assert (L//8) > 2*g+8+50 and L//64 > 50
assert F(2,2**8-1) < F(1,100)
# max four-cosine mean squared = (2+sqrt(2))/8
assert (8*F(654,1000)**2-2)**2 > 2
assert 8*F(654,1000)**2-2 > 0
for v in [0,1]:
    for h in range(3,g+1):
        parent = 2**(2*h-4-v)
        m = 4**h
        for sign in [1,-1]:
            lifts = sorted((sign*(2**v)*pow(3,a*parent,m))%m for a in range(4))
            assert all(y-x == m//4 for x,y in zip(lifts,lifts[1:]))
a = F(99,100)**M + F(101,100)*F(827,1000)**(g-2) + F(2,2**50)
assert 5**8*a < F(98,100)
assert 2*40000 < R and 2*2**8 * F(1,2**50) < F(1,100)
print("5^8 times attenuation budget (upper bound):",float(5**8*a))
assert 3**(51*6) < 2**(5*100)
assert (3**2)*2*3**3 < 32**2
assert 298*8 + 4*8 + 5 == 2421
assert 3**3*32**5 < (31*2)**5
assert 16*3**40+1 < 2**68
assert 101**27 < 2**(46*4)
assert 68+2423+46+15 == 2552
assert 4*2552 - 19*528 == 4*44
assert F(3,2)**3 > F(5,4)**5
seed = F(3,2)**90 * (F(1,2)-F(2,3)**4)
assert seed > 2**50 and seed - 2**44 > 2**49
print("Stopped-word lower bound before losses:",int(seed))
print("Median ternary rank h =",(2**527)+45)
print("Finite comparisons and quarter-lift arithmetic passed.")
