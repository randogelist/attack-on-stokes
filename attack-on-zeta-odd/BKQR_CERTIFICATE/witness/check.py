"""Recheck the shared ten-prime evidence with Python 3.8+ integer arithmetic.
No packages, network, Lean toolchain or precomputed prime list are used.
"""
from pathlib import Path
from math import comb, factorial, gcd
import json

def require(test, label):
    if not test:
        raise ArithmeticError(label)

def small_prime(n):
    k = 2
    while k*k <= n:
        if n % k == 0:
            return False
        k += 1
    return n >= 2

def lucas(p, cert):
    left = p-1
    for q, a in cert:
        a = int(a)
        require(2 <= q <= 429 and small_prime(q) and left % q == 0, 'factor')
        while left % q == 0:
            left //= q
        require(pow(a, p-1, p) == 1, 'Lucas power')
        require(gcd(pow(a, (p-1)//q, p)-1, p) == 1, 'Lucas gcd')
    require(left == 1, 'incomplete factorization')

G = 2**56
F = factorial(16)
X = 1 + 2**18 * F
pairs = [(4,204), (22,65), (24,195), (25,311), (31,429)]

def fraction(s):
    degree = 6 if s==5 else 9
    scale = 2**(s-1)
    L = degree*X.bit_length()+96
    while 2*scale*(L+1)*G*X**degree >= (scale-1)*2**L:
        L += 1
    require(L == {5:474, 7:663}[s], 'depth')
    # Sum binomial tails backwards, independently of the calculator.
    total = tail = 0
    for i in range(L, 0, -1):
        tail += comb(L,i)
        total += (1 if i%2 else -1)*(tail//(i**s))
    require(tail == 2**L-1 and total>L+1, 'tail')
    return scale*(total-L-1), (scale-1)*2**L

def tick(p,s,n,d):
    power, shift = ((5,5*G//(12*p)) if s==5 else
                    (8,7*(p-1)*G//(10*p*p)))
    return (G*p**power*(p-1)*n//d + shift) % G

def main():
    data = json.loads(Path(__file__).with_name('ten-primes.json').read_text(encoding='utf-8'))
    require(len(data['pairs']) == 5, 'number of pairs')
    seen=set()
    for pair, ms in zip(data['pairs'], pairs):
        require(len(pair)==2,'pair length')
        for z,m in zip(pair,ms):
            p = int(z['p'])
            require(p not in seen and z['m']==m and p==1+m*F and 1<p<=X,'window')
            seen.add(p)
            lucas(p, z['witnesses'])
    print('Lucas checks passed for ten distinct level-16 primes.')
    for s in [5,7]:
        n,d = fraction(s)
        require((n,d)==(int(data['lo'+str(s)]),int(data['den'+str(s)])), 'scalar')
        gaps=[]
        for pair in data['pairs']:
            x,y = [tick(int(z['p']),s,n,d) for z in pair]
            require([x,y] == [int(z['x'+str(s)]) for z in pair], 'tick')
            delta=abs(x-y)
            gap=min(delta,G-delta)
            require(16*gap >= 7*G, 'separation')
            gaps.append(gap)
        # p0 >= F+1, so the worst error occurs at this lower bound.
        v,e = ((24*(F+1)**2,7) if s==5 else (6*(F+1)**3,11))
        require(2**25*2*(3*v+e*G) < 13*v*G, 'error allowance')
        require(5*15*7-13 == 512 and 2**25==512*65536, 'final budget')
        print('Order',s,'depth and scalar verified. Minimum gap',min(gaps),'of',G)
    print('Finite data verified. The eta proof, Lean checks and infinite growth claims are separate.')

if __name__ == '__main__':
    main()
