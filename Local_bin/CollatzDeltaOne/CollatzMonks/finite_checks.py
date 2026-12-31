"""Finite sanity checks for the CollatzMonks comparison. Python 3, no dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import product


def need(p):
    if not p:
        raise AssertionError("finite check failed")


def time_to_one(x):
    for t in range(5001):
        if x == 1:
            return t
        x = x // 2 if x % 2 == 0 else 3 * x + 1
    raise RuntimeError("unresolved within test budget")


def check_counts():
    # Time 0 is included. Each start is simulated separately.
    times = [None] + [time_to_one(n) for n in range(1, 3 * 65536 + 1)]
    tests = 0
    print(" N      T     AP misses    A_(T+2)(2N)    A_(T+1)(N)")
    for N in [1, 2, 3, 5, 16, 31, 129, 256, 4096, 65536]:
        for T in sorted({0, 1, 2, 7, 18, 32, 63, 8 * (N.bit_length() - 1), 128, 512}):
            B = sum(times[3 * i + 2] > T for i in range(N))
            large = sum(t <= T + 2 for t in times[1:2*N + 1])
            small = sum(t <= T + 1 for t in times[1:N + 1])
            need(B + large == N + small + int(T == 0))
            tests += 1
            if N in (16, 256, 4096, 65536) and T == 8 * (N.bit_length() - 1):
                print(f"{N:6d} {T:4d} {B:10d} {large:15d} {small:14d}")
    print("finite endpoint identities checked", tests)
    N, J, T = 4096, 16, 96
    S = {i for i in range(N) if times[3*i+2] <= T}
    need(J * len(S) >= 4*N)
    eligible = {h for h in range(1, N//J + 1) if h % 3}
    left = {h: sum(any(i+q*h in S for q in range(1, J+1)) for i in S)
            for h in eligible}
    print("dense scale N, J, T, |S|, min partner count", N, J, T, len(S), min(left.values()))
    for R in (96, 100, 110, 125, 160, 512):
        actual = {h for h in eligible if J*left[h] >= N and times[h] > R}
        plain = {h for h in eligible if times[h] > R}
        need(actual == plain)
        print(f"R = {R:3d}    exceptions = unresolved units = {len(plain)}")


def check_product_minimum():
    # Abstract parity labels. Include mixed outcomes and zero density.
    # These bit patterns test the algebra, not the existence of failing orbits.
    cases = 0
    for N in range(1, 13):
        for odd in product((0, 1), repeat=N):
            labels = [0]
            for n in range(1, 2*N+1):
                labels.append(odd[n//2] if n % 2 else labels[n//2])
            a, a2 = sum(labels[1:N+1]), sum(labels)
            s = Fraction(a, N)
            lower = s**2 * (1 + s - 2*Fraction(a2, 2*N))
            # Exhaust all possible numbers of witnessed successes in this prefix.
            best = min(Fraction(a*a*(N-h), N**3) for h in range(sum(odd)+1))
            need(best == lower and N + a == a2 + N - sum(odd))
            cases += 1
    print("abstract parity assignments checked for the normalized minimum", cases)


def check_packing():
    # Arbitrary success sets, independent of the Collatz example above.
    tests = 0
    for N in range(1, 13):
        for mask in range(1 << N):
            S = {i for i in range(N) if mask >> i & 1}
            for J in range(1, N+1):
                if J * len(S) < 4*N:
                    continue
                for h in range(1, N//J + 1):
                    left = sum(any(i+q*h in S for q in range(1, J+1)) for i in S)
                    need(J * left >= N)
                    tests += 1
    print("dense packing instances checked", tests)


def check_word_histograms():
    # Compare independently enumerated words with each starting residue.
    for t in range(1, 12):
        freq = Counter()
        for word in product((0, 1), repeat=t):
            a = h = 0
            for j, bit in enumerate(word):
                if bit:
                    a = 3*a + 2**j
                    h += 1
            freq[h, a % (3**(h+1))] += 1
        counts = Counter()
        for n in range(1, 3*2**t + 1):
            x, h = n, 0
            for j in range(t):
                h += x % 2
                x = x // 2 if x % 2 == 0 else (3*x+1)//2
            counts[h, x % (3**(h+1)), n % 3] += 1
        for r in range(3):
            unseen = 2**t
            for h, v in {(h, v) for h, v, s in counts}:
                u = (2**t*v - 3**h*r) % (3**(h+1))
                need(counts[h, v, r] == freq[h, u])
                unseen -= freq[h, u]
            need(unseen == 0)
    print("word histograms checked for all three residues through t = 11")


if __name__ == "__main__":
    check_counts()
    check_product_minimum()
    check_packing()
    check_word_histograms()
