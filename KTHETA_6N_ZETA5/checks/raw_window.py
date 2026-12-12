"""Exact regression checks for the unscaled KΘ determinant, n = 2 to 5.

Use Python 3.10 or later. These small examples test scale cancellation,
the proposed raw high-prime offset and the integral range above all poles.
The signed multiplier is inactive at these indices. These checks do not
establish an eventual bound or cofinal existence. The moment and Bareiss
routines come from the project's verify_ktheta_6n.py.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, lcm, prod


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


@lru_cache(None)
def bern(n):
    if n==0:
        return F(1)
    return -sum(comb(n+1,j)*bern(j) for j in range(n))/(n+1)


def multiply(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j]+=a*b
    return out


def evaluate(p,x):
    r=0
    for c in reversed(p):
        r=x*r+c
    return r


def quotient(p,q):
    require(q[-1]==1,'monic')
    p=list(p)
    out=[0]*max(0,len(p)-len(q)+1)
    for j in reversed(range(len(out))):
        out[j]=p[j+len(q)-1]
        for i,b in enumerate(q):
            p[i+j]-=out[j]*b
    return out


def moments(n):
    N=8*n
    D=E=W=[1]
    H=[F(0)]
    for j in range(1,N+1):
        D=multiply(D,[j*j,1])
        W=multiply(W,[-j*j,0,1])
        H.append(H[-1]+F(1,j**5))
        if j<=n:
            for _ in range(5):
                E=multiply(E,[j*j,1])
    out=[]
    for degree in range(12*n-1):
        p=[0]*degree+E
        q=quotient(p,D)
        intercept=sum(((-1)**i*v*bern(2*i+2)*(2*i+3)*(2*i+4)*(2*i+5)/24
                       for i,v in enumerate(q)),F(0))
        slope=F(0)
        for a in range(1,N+1):
            w=F(evaluate(p,-a*a),prod(j*j-a*a for j in range(1,N+1) if j!=a))
            slope+=w*a**4
            intercept+=w*(-a**4*H[a]-F(1,4)+F(1,2*a))
        # Compute again via the signed poles. W is even of degree 2N.
        P=[0]*(2*len(p)+4)
        for j,v in enumerate(p):
            P[2*j+5]=(-1)**j*v
        U=quotient(P,W)
        alt=sum((U[i]*i*(i-1)*(i-2)*bern(i-3)/24 for i in range(3,len(U))),F(0))
        lin=F(0)
        for a in range(1,N+1):
            v=F(evaluate(P,a)*(-1)**(N-a)*a,factorial(N-a)*factorial(N+a))
            alt+=v*(H[a]+H[a-1])
            lin-=2*v
        require((alt,lin)==(intercept,slope),'signed-pole pullback')
        out.append((intercept,slope))
    return out


def bareiss(a):
    rows=[list(r) for r in a]
    n=len(rows)
    sign=prior=1
    for j in range(n-1):
        if not rows[j][j]:
            hit=next((k for k in range(j+1,n) if rows[k][j]),None)
            if hit is None:
                return 0
            rows[j],rows[hit]=rows[hit],rows[j]
            sign=-sign
        pivot=rows[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                num=rows[i][k]*pivot-rows[i][j]*rows[j][k]
                rows[i][k],rem=divmod(num,prior)
                require(not rem,'exact Bareiss division')
        prior=pivot
    return sign*rows[-1][-1]


def raw_coefficients(n):
    """Interpolate after clearing the entries, then restore the scale."""
    size = 6 * n
    m = moments(n)
    den = lcm(*(x.denominator for pair in m for x in pair))
    pairs = [tuple(int(x * den) for x in pair) for pair in m]

    def determinant(x):
        a = [u + x * v for u, v in pairs]
        return bareiss([a[i:i + size] for i in range(size)])

    vals = list(map(determinant, range(size + 1)))
    basis = [1]
    co = [F(0)] * (size + 1)
    for k in range(size + 1):
        for j, t in enumerate(basis):
            co[j] += F(vals[0] * t, factorial(k))
        vals = [b - a for a, b in zip(vals, vals[1:])]
        basis = multiply(basis, [-k, 1])
    require(evaluate(co, -1) == determinant(-1), ("interpolation", n))
    return [x / den**size for x in co]


def valuation(x, p):
    def order(t):
        require(t != 0, "zero coefficient has no finite valuation")
        r = 0
        while t % p == 0:
            t //= p
            r += 1
        return r
    return order(x.numerator) - order(x.denominator)


def offset(n, p):
    reps = [min(a % p, p - a % p) for a in range(p + 1, 8*n + 1) if a % p]
    kappa = max(0, 9*n - 2*p + 2)
    zero = 6 if p <= 4*n else int(p <= 8*n)
    return -7*len(reps) + 5*sum(t <= n for t in reps) - kappa - zero


def check(n):
    co = raw_coefficients(n)
    scale = F(factorial(8*n)**(12*n) * 4**(6*n - 1),
              factorial(n)**(60*n) * prod(factorial(2*j)**2 for j in range(1, 6*n)))
    checks = 0
    margins = []
    for p in range(3*n + 1, 12*n + 1):
        if any(p % j == 0 for j in range(2, isqrt(p) + 1)):
            continue
        sigma, off = valuation(scale, p), offset(n, p)
        slack = []
        for i, c in enumerate(co):
            if not c:
                continue
            checks += 1
            r, s = valuation(c, p), valuation(c * scale, p)
            require(s == sigma + r, ("scale", n, p, i))
            require((s >= sigma + off) == (r >= off), ("transfer", n, p, i))
            require(r >= off, ("raw offset", n, p, i, r, off))
            if p > 8*n:
                require(off == 0 and r >= 0, ("late range", n, p, i))
            slack.append(r - off)
        if p <= 8*n:
            margins.append((p, min(slack)))
    print(f"n = {n}, {checks} coefficient-prime comparisons, (prime, min slack) {margins}")
    return checks, len(margins), sum(v == 0 for _, v in margins)


if __name__ == "__main__":
    totals = tuple(map(sum, zip(*(check(n) for n in range(2, 6)))))
    require(totals == (802, 20, 14), ("counts", totals))
    print("All 802 comparisons passed. The minimum meets the offset in 14 of 20 high windows.")
