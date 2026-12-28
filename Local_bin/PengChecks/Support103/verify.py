"""Peng Problem 3.4, at most 103 positive terms. Run Python 3.9+ without -O.
Based on the rank and path methods in Left To Solve notes 3276206,
3276214, 3004032, 3004038, and 2951685. See PROOF.md for details.
"""
from functools import cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions for verification.")

N = 103
GRID = 300
UNIT = 10**9
BUDGET = 3330000
G = [
    0, 144, 360, 563, 757, 940, 1115, 1282, 1441, 1592,
    1737, 1876, 2010, 2137, 2260, 2378, 2492, 2601, 2707, 2808,
    2907, 3002, 3094, 3182, 3268, 3352, 3432, 3511, 3588, 3663,
    3738, 3812, 3887, 3962, 4037, 4098, 4171, 4244, 4318, 4393,
    4469, 4484, 4550, 4617, 4683, 4750, 4817, 4885, 4953, 5022,
    4917, 4969, 5021, 5073, 5124, 5174, 5224, 5273, 5322, 5369,
    5416, 5306, 5344, 5380, 5416, 5450, 5485, 5518, 5550, 5582,
    5613, 5644, 5674, 5703, 5732, 5800, 5840, 5900,
]

def rate(length):
    for bound, percent in ((52, 0), (60, 30), (66, 50), (75, 70), (86, 90), (103, 100)):
        if length <= bound:
            return percent
    raise ValueError(length)

def check_group():
    # Bound [1 - (91/111) t^2]^2 (1+t) from below,
    # and .535^2 (1-t) (1+t+t^2)^2 from above.
    D = 10000
    for i in range(D):
        left = (111*D**2-91*(i+1)**2)**2*(D+i)*1000**2
        right = (535*111)**2*(D-i)*(D**2+D*(i+1)+(i+1)**2)**2
        assert left >= right, i
    print("Group estimate verified on",D,"intervals.", flush=True)

@cache
def rank_cap(m, t):
    def bound(h):
        lost = sum((h-j)*max(m-j, 0) for j in range(1, h))
        return (t*(m-1)+lost)//h
    return min(map(bound, range(1, 15)))

@cache
def prefix_cap(length, t):
    top = rank_cap(N, t)
    if not length:
        return top
    top = min(top, rank_cap(N, t+1)-length+1)
    # Check each candidate edge total directly. This overestimates the maximum.
    for e in range(top, 0, -1):
        m = N-length
        hits = t + e//15
        if e > rank_cap(min(N, m+hits), t):
            continue
        span = t*(m-1) + t + e//14
        for h in range(1, 12):
            lost = sum((h-j)*max(0,m-j) for j in range(1,h))
            if h*e > span+lost+2*(h-1)*hits:
                break
        else:
            return e
    return 0

def check_prices():
    lengths = range(27, N+1)
    def cost(l):
        # 4 times the sum of cubed group charges divided by .535^2,
        # multiplied by (10^6)^3, numerator before division by 535^2.
        return 4 * G[l-26]**3 * (10**6+rate(l)**3) * 10**6
    prices = {l:0 for l in lengths}
    for iteration in range(64):
        @cache
        def worst(l, n, edges, last):
            limit = min(last, prefix_cap(l,n+1)-edges+1)
            return max((prices[k]+worst(l,n+1,edges+k-1,k)
                        for k in range(27,limit+1)), default=0)
        free = {l:BUDGET-worst(l,0,0,N) for l in lengths}
        assert min(free.values()) > 0
        new = {l:1+isqrt(cost(l)//(535**2*free[l])) for l in lengths}
        if new == prices:
            break
        prices = new
    else:
        raise AssertionError("Price iteration did not stabilize")
    for l in lengths:
        assert prices[l] > 0
        assert prices[l]**2 * (BUDGET-worst(l,0,0,N))*535**2 >= cost(l)
    paid = worst(0,0,0,N)
    assert paid <= BUDGET, paid
    print("Incoming maximum",paid,"budget",BUDGET,
          "iterations",iteration+1,flush=True)

def H(index):
    j = index+1
    d = GRID
    return UNIT*(31*d*d+62*d*j-20*j*j)//(100*d*d)

def run_table():
    d = GRID
    u = UNIT
    assert 8*89*(2*u-H(d-1)) >= 9*100*u
    cuts = [*range(d,123*d), *range(123*d,3001*d,d)]
    rows = []
    for i,(l,r) in enumerate(zip(cuts, cuts[1:])):
        k = min(i+d,122*d) if l<123*d else i+1
        assert cuts[k]<=l+d
        assert k==len(cuts)-1 or r+d<=cuts[k+1]
        top = 1+isqrt((u*(l*l+l*d+d*d))**2//(l**3*(l+d)))
        low = 2*u
        if l < 4*d:
            assert r <= 4*d
            low -= (u*r+5*d-1)//(5*d)
        j = (d*d-1)//l
        assert 0<=j<d and (j+1)*l>=d*d
        other = isqrt(low*(2*u-H(j))*d**3//r**3)
        rows.append((k,max(0,top-other)**2))
    rows.append((len(rows),(u+(u+2999)//3000)**2))
    return cuts, rows

def check_runs():
    assert len(G)==N-25 and min(G)==0 and G[0]==0
    d = GRID
    cuts, rows = run_table()
    ceilings = list(map(H,range(d)))
    for l in range(26, N+1):
        split = min(l,52)
        threshold = max(14*d, (split-1)*d//3)
        assert 3*threshold >= (max(split,l-split)-1)*d
        assert threshold >= 14*d
        g = G[l-26]*UNIT//10000
        full = [g*d//hi if lo>=threshold else 0
                for lo,hi in zip(cuts,cuts[1:])] + [0]
        end = [2*UNIT+v*rate(l)//100 for v in full]
        begin = [2*UNIT+v for v in full]
        free = end if l>52 else begin
        for j in range(l-2,-1,-1):
            cap = end if j>=52 else begin
            # Replacing ceil(K / denominator) by 1+(K-1)//denominator
            # works also at K=0. Denominators were checked at the previous step.
            free = [c-1-(cost-1)//free[k] for c,(k,cost) in zip(cap,rows)]
            assert min(free)>0, (l,j,"capacity")
            if j:
                assert all(2*UNIT-free[i]<=ceilings[i] for i in range(d)), (l,j,"H")
        if l%10==0 or l==N:
            print("Runs through",l,"verified on",len(rows),"ratio cells.",flush=True)

if __name__=="__main__":
    check_group()
    check_prices()
    check_runs()
    print("All checks passed for support size at most",N)
