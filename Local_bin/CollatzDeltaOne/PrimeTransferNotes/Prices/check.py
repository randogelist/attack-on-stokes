"""Exact downstream checks for the price-window argument. Run python -B check.py.

Inputs include the opening row, five stage records, shell maxima and
projected visit ledger. This program checks their numerical consequences.
"""
from fractions import Fraction as Q
from math import isqrt, prod
from decimal import Decimal as Dec
from shells import T0, bounds, verify as verify_shells


def ceil(x):
    return -(-x.numerator // x.denominator)

def top_root(x,n):
    S0=10**22
    a,b=S0**n*x.numerator,x.denominator
    lo,hi=0,1<<max(1,1+(a.bit_length()-b.bit_length())//n)
    while b*hi**n<a: hi*=2
    while hi>lo+1:
        m=(lo+hi)//2
        if b*m**n>=a: hi=m
        else: lo=m
    assert b*(hi-1)**n<a<=b*hi**n
    return Q(hi,S0)

def terminal():
    verify_shells()
    X = bounds[-1][1]
    H = sum((r-l)*top_root(768*c/d,32) for l,r,c,d in bounds)
    return X, X*(X/H)**32


def budget():
    k=Q(".002287")
    b=Q(".437705")-k
    assert b*Q(".693")>Q(".30") and k*Q(".693147181")<Q(".001586")
    assert b>Q(".435") and Q(".74")**200 * 2**87>1
    assert 29-Q(".40966")*Q("1.58496")*21+Q(".437705")-88*b < -Q("22.514")
    assert Q(".40966")*Q("1.58496")-Q("1.48")*b>Q(".00487")
    assert Q("1.00338")**100000 < 2**487
    assert Q("1.149699")**125000 > 2**25157 and 88*k == Q(25157,125000)
    assert Q("1.48")*59 < 88
    onset=Q(1670,10**10)
    assert onset**500 * 2**11257>1
    r=Q(".74")
    shape=r/(1-r)**2+sum(((j+1)/Q("1.30")-j)*r**j for j in range(4))
    debit=Q(".001586")*shape*onset/(Q(".00338")*Q("1.00338")**59)
    fee=Q("1.14")*Q(".0731081")*(Q("1.149699")/17+Q(8980,44*2**20))
    gain=Q("1.12845")*(Q(".0731079")-Q(".056468"))-fee
    base=gain*Q("3.1694")*Q("10.3705")-Q(20,8192)
    assert base>0
    net=Q(".00090025")*base-Q("1.12845")*Q(2,10**7)-Q(1,10**9)
    net-=Q(".0016")/2**14/(1-r)**2+debit
    assert net>Q(".66721")*T0
    print("Source total lower bound",float(net/Q(".66721")))


S=10**24
ns=[2091,2808,3762,5030,6719,8972]
exponents=[24,48,96,192,384,762]
J=[4455,5967,7977,10654,14225]
B=[27,27,27,25,22]
rad=[3600,3600,3600,3100,3100]
G=[Q(x,10**9) for x in [433790637,408712332,362136788,341699626,368370730]]
ratios=[Q(x,10**9) for x in (886136585,940464486,1061335668,1113922649,1095152020)]
C=Q("2.850287")*Q("1.130935")**32/Q(".02449")
visit=Q(".13196807048")


def table(N,K,x):
    F=[int(S*x)]*K
    for i in reversed(range(5)):
        h=S*G[i]*(1-Q(J[i],49999999))*2**(2*exponents[i]-exponents[i+1])/Q(".525333")
        H,L=h.numerator,h.denominator
        v=0
        out=[0]
        if i==4:
            F[0]=0
        for f in F:
            v=(N*v+f)//(N+1)
            out.append(max(0,isqrt(v*H//L)-1))
        F=out[:-1]
    return F

# Ordered deficit rows from the two-digit opening calculation, t=14850..15148.
deficits = (
    1568141, 1568251, 1568360, 1568470, 1568579, 1568689, 1568798, 1568907, 1569017, 1569127,
    1569237, 1569348, 1569459, 1569572, 1569685, 1569800, 1569917, 1570037, 1570158, 1570282,
    1570407, 1570534, 1570661, 1570790, 1570918, 1571045, 1571171, 1571295, 1571418, 1571539,
    1571658, 1571777, 1571899, 1572024, 1572152, 1572284, 1572422, 1572566, 1572715, 1572866,
    1573018, 1573168, 1573316, 1573459, 1573595, 1573724, 1573850, 1573974, 1574094, 1574212,
    1574329, 1574446, 1574563, 1574680, 1574797, 1574913, 1575029, 1575145, 1575261, 1575377,
    1575493, 1575609, 1575725, 1575840, 1575956, 1576072, 1576188, 1576304, 1576421, 1576538,
    1576655, 1576772, 1576890, 1577008, 1577126, 1577245, 1577363, 1577482, 1577600, 1577719,
    1577837, 1577955, 1578074, 1578192, 1578310, 1578429, 1578548, 1578667, 1578786, 1578905,
    1579025, 1579145, 1579266, 1579387, 1579507, 1579628, 1579749, 1579870, 1579990, 1580111,
    1580231, 1580352, 1580472, 1580592, 1580712, 1580831, 1580951, 1581070, 1581190, 1581309,
    1581428, 1581548, 1581668, 1581788, 1581909, 1582030, 1582151, 1582272, 1582393, 1582515,
    1582637, 1582759, 1582881, 1583003, 1583125, 1583247, 1583369, 1583491, 1583613, 1583736,
    1583858, 1583980, 1584103, 1584225, 1584347, 1584470, 1584593, 1584715, 1584838, 1584961,
    1585083, 1585206, 1585328, 1585451, 1585573, 1585696, 1585818, 1585941, 1586063, 1586185,
    1586308, 1586430, 1586553, 1586676, 1586798, 1586921, 1587044, 1587167, 1587289, 1587412,
    1587534, 1587657, 1587779, 1587902, 1588024, 1588146, 1588268, 1588391, 1588513, 1588635,
    1588758, 1588880, 1589003, 1589126, 1589248, 1589371, 1589494, 1589617, 1589741, 1589864,
    1589987, 1590110, 1590233, 1590356, 1590479, 1590602, 1590724, 1590847, 1590969, 1591091,
    1591214, 1591336, 1591458, 1591580, 1591703, 1591826, 1591948, 1592071, 1592194, 1592317,
    1592441, 1592564, 1592688, 1592812, 1592936, 1593060, 1593184, 1593308, 1593431, 1593555,
    1593678, 1593801, 1593924, 1594047, 1594169, 1594292, 1594415, 1594537, 1594660, 1594782,
    1594905, 1595028, 1595151, 1595274, 1595397, 1595521, 1595644, 1595767, 1595891, 1596014,
    1596137, 1596260, 1596382, 1596504, 1596626, 1596748, 1596870, 1596992, 1597113, 1597235,
    1597356, 1597478, 1597600, 1597721, 1597843, 1597966, 1598088, 1598211, 1598334, 1598457,
    1598580, 1598703, 1598826, 1598949, 1599071, 1599194, 1599316, 1599438, 1599560, 1599682,
    1599803, 1599924, 1600045, 1600166, 1600287, 1600408, 1600529, 1600650, 1600771, 1600892,
    1601013, 1601135, 1601257, 1601379, 1601501, 1601623, 1601744, 1601866, 1601988, 1602109,
    1602231, 1602352, 1602472, 1602592, 1602713, 1602833, 1602953, 1603073, 1603193, 1603313,
    1603433, 1603554, 1603675, 1603795, 1603916, 1604038, 1604159, 1604279, 1604340,
)


def check_minimum(F,N,winner):
    """For each opening, bound its earliest bid and compare entire prices."""
    from bisect import bisect_right
    B=10**36
    roots=[(2*B,2*B)]
    for _ in range(16):
        u,v=roots[-1]
        roots.append((isqrt(B*u),1+isqrt(B*v-1)))
    assert len(deficits)==299 and all(a<=b for a,b in zip(F,F[1:]))
    candidates=[]
    for t,d in enumerate(deficits,14850):
        integer,rem=divmod(24*65536-d,65536)
        lo=hi=Q(2)**integer
        for bit in range(16):
            if rem & (1<<bit):
                x,y=roots[16-bit]
                lo*=Q(x,B)
                hi*=Q(y,B)
        k=bisect_right(F,S*lo)
        # When not crossed, this is a lower bound on the required bid.
        if k<len(F):
            assert F[k]>S*hi
        candidates.append((k,t))
    assert winner in candidates
    rates={}
    low=high=B
    steps={k for k,t in candidates}
    for i in range(1,len(F)+1):
        low+=low//N
        high+=(high+N-1)//N
        if i in steps:
            rates[i]=low,high
    k0,t0=winner
    upper=(rates[k0][1]**33)<<t0
    assert all((rates[k][0]**33)<<t > upper for k,t in candidates if (k,t)!=winner)
    print("Best opening among 299 rows",t0,"at grid index",k0)
    return Q(rates[k0][1],B)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    budget()
    N=262144
    t,d,k=15008,1587289,1073925
    length=t+154+222+418+525+1089
    assert length==17416 and 37*13+50==531
    assert all(S*2**(24+e)<=3**m for e,m in zip(exponents,ns))
    X,Y=terminal()
    print("Maximum rejection scale, effective reciprocal weight",float(X),float(Y))
    F=table(N,2000001,X)
    assert deficits[t-14850]==d
    power=check_minimum(F,N,(k,t))
    print("Adjacent entries",F[k-1:k+1])
    assert F[k-1:k+1]==[858501135356640743170098,858501337661419686520291]
    # Enclose the opening threshold on both sides, with no floating point.
    threshold=S**65536
    assert F[k-1]**65536 << (d-24*65536) <= threshold < F[k]**65536 << (d-24*65536)
    assert sum(ns[:-1])==20410
    # Strip a multiple of 1000 bits before rounding the 583/1000 power.
    scaled=Q(3**20410,2**32000)*prod(Q(49153,2*r) for r in rad)
    whole=ceil(scaled)
    scale=2**(32*583)*top_root(Q(whole**583),1000)
    price=scale*power**33*prod(2**(35+b)*C*r**33 for b,r in zip(B,ratios))
    mass=Y*3**531/(2**(753+length)*price)
    delta=2*visit*mass/(3*2**65*Q(".693147181"))
    for name,q in (("price / 2^19432",price/2**19432),("Z * 2^36772",mass*2**36772),
                   ("density * 2^36840",delta*2**36840),("density bound",delta)):
        print(name,Dec(q.numerator)/Dec(q.denominator))
    e=Q(89,2*10**16)
    # Same guards as the conditional Lean endpoint.
    assert Y > Q(".0002824420837")
    assert price < Q("1.166209781")*2**19432
    lower=Q(".0002824420837")*3**531/(Q("1.166209781")*2**(19432+753+17416))
    assert mass > lower > Q("1.5194015")/2**36772
    a=Q("1.54281805")/2**36840
    assert 2*visit*lower/(3*2**65*Q(".693147181")) > a
    assert e**773 < a < e**772
    assert a > 14*Q("1.711366453")/2**36844
    print("Rounded floor",Dec(a.numerator)/Dec(a.denominator))
    print("First j with e^(j+1) below the floor",772)

if __name__=="__main__":
    verify()
