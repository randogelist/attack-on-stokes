"""Finite audit of the pairing in Prime-transfer-pairing.md, Python 3.
No external packages. No asymptotic estimate is assumed in the checks.
Usage: python Prime-transfer-pairing.py 12 14 16 18 20 21 22
"""
from array import array
from collections import Counter
import math
import sys

if not __debug__:
    sys.exit("Run without -O so assertions are active.")


def remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f


def polynomial(s):
    # First monic irreducible of degree s in integer bit order.
    for f in range(1 << s, 2 << s):
        if all(remainder(f, g) for g in range(2, 1 << (s // 2 + 1))):
            return f
    raise ArithmeticError("No polynomial found")


def make_masks(m):
    s = max(1, ((m**3).bit_length() - 1) // 2 - 1)
    q = 1 << s
    d = m - 2*s
    assert 0 < d and q*q <= m**3
    k = (d + s - 1) // s
    f = polynomial(s)

    def mul(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= f
        return result

    # Every nonzero element multiplies the field bijectively.
    for a in range(1, q):
        assert len({mul(a, b) for b in range(q)}) == q

    masks = []
    for i in range(q*q):
        u, v = i % q, i // q
        value = 0
        for j in range(k):
            value += v << (s*j)
            v = mul(u, v)
        masks.append(value % (1 << d))
    # Direct Walsh multipliers for all nonconstant characters.
    max_num = 0
    for xi in range(1, 1 << d):
        num = sum(1 - 2*((xi & a).bit_count() & 1) for a in masks)
        assert 0 <= num <= (k-1)*q
        max_num = max(max_num, num)
    return s, masks, max_num


def first_times(nmax):
    # Ordinary C steps. Stop the diagnostic explicitly if descent is unresolved.
    time = array('I', [0]) * (nmax + 1)
    for n in range(2, nmax+1):
        a, t = n, 0
        while a >= n:
            if t > 10000:
                raise RuntimeError(f"No descent found in diagnostic budget for {n}")
            if a & 1:
                a = (3*a+1)//2
                t += 2
            else:
                a //= 2
                t += 1
        time[n] = time[a]+t
    return time


def step_table(r):
    # A parity word acts affinely on the high bits.
    data = []
    for x in range(1 << r):
        n = x
        j = 0
        for _ in range(r):
            j += n & 1
            n = (3*n+1)//2 if n & 1 else n//2
        data.append((n, j, 3**j))
    return data


def disjoint(n, paired, budget):
    # A direct comparison of visited states. The hit time is not used.
    seen = {n}
    for _ in range(budget):
        n = 3*n+1 if n & 1 else n//2
        seen.add(n)
    if paired in seen:
        return False
    for _ in range(budget):
        paired = 3*paired+1 if paired & 1 else paired//2
        if paired in seen:
            return False
    return True


def check(m, time, r=0):
    X = 1 << m
    tbits = m-r
    N = 1 << tbits
    D = (1 << r) - 1 if r else 1
    offset = (-X) % D
    s, masks, spectrum_num = make_masks(tbits)
    L = len(masks)
    T = 8*(m+1)
    central = 0
    while 4**(central+1) <= X**3 * 3**(central+1):
        central += 1
    early = central_diff = no_meeting = 0
    a, b = tbits//2, tbits-tbits//2
    low, high = step_table(a), step_table(b)
    errors = changes = equal = joint_late = 0
    count = Counter()
    for block in range(N//L):
        states = Counter()
        for i, mask in enumerate(masks):
            index = block*L+i
            partner = (block ^ mask)*L+i
            n = X+offset+D*index
            paired = X+offset+D*partner
            assert X <= paired < 2*X and paired % D == 0
            assert (partner ^ (masks[partner % L] * L)) == index
            assert n % L == paired % L
            y, j, p = low[n % (1 << a)]
            y += p*(n >> a)
            z, h, p = high[y % (1 << b)]
            z += p*(y >> b)
            state = (z, j+h)
            assert time[n] >= tbits+j+h
            if state in states:
                assert states[state][0] == time[n]
                states[state][1] += 1
            else:
                states[state] = [time[n], 1]
            t = min(time[n], T+1)
            u = min(time[paired], T+1)
            early += time[n] <= central
            central_diff += (time[n] <= central) != (time[paired] <= central)
            # Pairs with both hits by T already meet. Count other unordered pairs twice.
            if n < paired and (t > T or u > T) and disjoint(n, paired, T):
                no_meeting += 2
            count[t] += 1
            equal += (t == u)
            changes += (t == T+1) != (u == T+1)
            joint_late += (t == u == T+1)
        errors += L - max(v[1] for v in states.values())
    late = count[T+1]
    assert 2*joint_late+changes == 2*late
    # Compare probabilities with exact integer numerators.
    bound = 4*errors*N + spectrum_num*(N*N//L)
    iid = sum(v*v for v in count.values())
    assert no_meeting <= 2*late-joint_late
    assert abs(N*central_diff-2*early*(N-early)) <= bound
    assert abs(N*equal-iid) <= bound
    assert abs(N*changes-2*late*(N-late)) <= bound
    assert abs(N*joint_late-late*late) <= bound
    print(f"{m},{r},{D},{N},{L},{spectrum_num/L:.8f},{errors/N:.8f},{late},{joint_late},"
          f"{changes/N:.8f},{2*late*(N-late)/N**2:.8f},{equal/N:.8f},{iid/N**2:.8f},"
          f"{central},{early},{central_diff/N:.8f},{no_meeting},{no_meeting/N:.8f}", flush=True)


if __name__ == "__main__":
    ms = list(map(int, sys.argv[1:])) or [12, 14, 16, 18, 20, 21, 22]
    if min(ms) < 8 or max(ms) > 23:
        sys.exit("Choose exponents in 8 through 23 for this finite check.")
    time = first_times((2 << max(ms))-1)
    print("m,r,D,N,L,max_Walsh,modal_error,late,both_late,disagree,indep_disagree,collision,indep_collision,T0,early,central_diff,disjoint,U")
    for m in ms:
        check(m, time)
        r = math.isqrt(math.isqrt(m**3))
        if m-r >= 8:
            check(m, time, r)
