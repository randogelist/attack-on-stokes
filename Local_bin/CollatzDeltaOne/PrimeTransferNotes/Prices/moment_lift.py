"""Integer checks for the higher-order shortcut construction in MomentLift.md.

Use python -B moment_lift.py. The numerical plans need no large power
of three. The small block checks compute the actual inverse-chain
difference, without Taylor expansion.
"""
from math import isqrt, prod


def factors(level):
    out = []
    size = 1
    for target in range(1, level+1):
        for _ in range(level-1 if target == 1 else level-target+1):
            t = ((size+target-1)//target)*target
            c = t-t//target
            assert t >= size and 0 <= c < t
            out.append((target, t, c))
            size += t
    return size, out


def plan(precision, k):
    s = (precision+k+1)//(k+1)-1
    assert (s+1)*(k+1)-1 >= precision
    W = sum(factors(level)[0] for level in range(1, k+1))
    m = len(factors(k)[1])
    d0 = max(1, isqrt((s+1)//W))

    def dimensions(d):
        b = (s+d)//d
        assert b*d >= s+1
        D = 1+W*d
        p = 0
        while 3**p < 10*k*d*5**m:
            p += 1
        rank = s+D+b+p+1
        decimal = 1074*((rank-1)//2251+1)
        return decimal, rank, s, d, b, D, p
    return min(dimensions(d0), dimensions(d0+1))


def check_block(s, level):
    T = 3**s
    R = 2**T
    U = 3**(level*(s+1)-1)
    V = 3*T*U
    width, data = factors(level)
    D = 1+width
    b = 1
    H = 1+2*3**(D+b)
    places = [(0, 0, 1)]
    for j, (_, t, c) in enumerate(data):
        h = H*5**j
        places = ([(i, x, v*3**c) for i, x, v in places] +
                  [(i+t, x+h, v) for i, x, v in places])
    assert len(places) == 2**len(data)
    for r in range(1, level+1):
        direct = sum(pow(R, x, V) * pow(3, (r-1)*i, V) * v**r
                     for i, x, v in places) % V
        factored = prod(3**(r*c)+3**((r-1)*t)*pow(R, H*5**j, V)
                        for j, (_, t, c) in enumerate(data)) % V
        assert direct == factored
        if r == 1:
            assert direct % (U//T) == 0 and direct % (3*U//T)
        else:
            assert direct % (3*T)**(level-r+1) == 0

    def change(digit):
        total = 0
        prev, top = 0, 0
        for i, x, v in places:
            idx = 1+i
            gap = T*x+1-top
            assert gap >= idx-prev
            multiple = 3**(idx+1)
            shift = 2*T*3**idx*v*digit
            top = T*x+1+2*T*3**idx*v*3**b
            prev = idx
            term = pow(2, shift, V*multiple)-1
            assert term % multiple == 0
            total += pow(2, T*x+1, V)*(term//multiple)
        return total % V

    c = change(1)
    assert c % U == 0 and c % (3*U)
    assert change(2) == (2*c) % V and change(3) == (3*c) % V
    print("Block verified at s, level, width =", s, level, width)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert 3**2251 <= 10**1074
    for level in range(1, 5):
        check_block(2, level)
    for D, stride in [(540000000000000000000, 100), (18000000000000000000, 100),
                      (12270000000000000000, 34)]:
        print("D =", D, "stride =", stride)
        print("k, N, rank, s, d, b, chain length in odd steps, padding exponent")
        for k in (3, 5, 9, 10, 11):
            print(k, *plan(3*stride*D//5+3, k))
