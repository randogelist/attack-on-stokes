"""Integer interval check of the H criterion on the finite x_n=n^(-3/2) plateau."""
from math import isqrt
from sys import argv

def plateau(n):
    m = 10**10
    m2 = m*m
    Y = [0] + [isqrt(m2//a) for a in range(1,n+1)]
    Hlo = Jhi = 0
    for a in range(1,n+1):
        ya = Y[a]
        for b in range(1,n+1):
            c = a+b
            # Lower bound for a*m*H(b/a), rounding every deducted term up.
            h = 2*b*m - (isqrt(m2*b*b*b//c)+1)
            if b>a:
                h -= isqrt(m2*b*(b-a))+1
            q = (a+2*b)**2
            h -= (4*m*a*b*b + q-1)//q
            assert h >= 0
            Hlo += (ya*h)//(a*b)
            if c<=n:
                Jhi += (ya+1)*(Y[b]+1)*(Y[c]+1)
    assert 8**2*1000**2 > 3*9**2*513**2
    assert Hlo*m*1000 > 487*Jhi
    print(n, Hlo, Jhi, "F/J at least", (10**7*Hlo*m)//Jhi, "/ 10000000",flush=True)

if __name__ == "__main__":
    for n in (list(map(int,argv[1:])) or [512,4096]):
        plateau(n)
