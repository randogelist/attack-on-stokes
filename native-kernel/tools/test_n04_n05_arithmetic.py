"""Exact arithmetic model checks for N04/N05; not Lean execution."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
import random


def choose_rows(nmax):
    rows = [[1]]
    for n in range(1, nmax + 1):
        prev = rows[-1]
        rows.append([1] + [prev[k-1]+prev[k] for k in range(1, n)] + [1])
    return rows


def positive_bernoulli(nmax):
    rows = choose_rows(nmax)
    b = []
    for n in range(nmax+1):
        b.append(1-sum((Q(rows[n][k],n-k+1)*b[k] for k in range(n)),Q(0)))
    return b


def negative_bernoulli_reference(nmax):
    b = [Q(1)]
    for n in range(1,nmax+1):
        b.append(-sum((comb(n+1,k)*b[k] for k in range(n)),Q(0))/(n+1))
    return b


def poly_add(p,q):
    return [(p[i] if i<len(p) else Q(0))+(q[i] if i<len(q) else Q(0)) for i in range(max(len(p),len(q)))]


def scale(a,p):
    return [a*c for c in p]


def mul_affine(a,b,p):
    return poly_add(scale(a,p),[Q(0)]+scale(b,p))


def evaluate(p,x):
    a=Q(0)
    for c in reversed(p):
        a=c+x*a
    return a


def minor(A,j):
    return [row[:j]+row[j+1:] for row in A[1:]]


def det_affine(A,B):
    n=len(A)
    if n==0:
        return [Q(1)]
    result=[]
    for j in range(n):
        result=poly_add(result,scale(Q((-1)**j),mul_affine(A[0][j],B[0][j],det_affine(minor(A,j),minor(B,j)))))
    return result


def det_leibniz(M):
    result=Q(0)
    n=len(M)
    for p in permutations(range(n)):
        term=Q((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)))
        for i,j in enumerate(p):
            term*=M[i][j]
        result+=term
    return result


def main():
    nmax=40
    bp=positive_bernoulli(nmax)
    bm=negative_bernoulli_reference(nmax)
    assert bm[:7]==[Q(1),-Q(1,2),Q(1,6),Q(0),-Q(1,30),Q(0),Q(1,42)]
    for n in range(nmax+1):
        assert (-1)**n*bp[n]==bm[n], n
    rows=choose_rows(47)
    choose_checks=0
    for n,row in enumerate(rows):
        for k,value in enumerate(row):
            assert value==comb(n,k)
            choose_checks+=1
    moments=0
    for n in range(20):
        assert Q((-1)**n*rows[2*n+7][5],6)*bp[2*n+2]==Q((-1)**n*comb(2*n+7,5),6)*bm[2*n+2]
        moments+=1
    rng=random.Random(7405)
    matrices=evals=0
    xs=[Q(-2),Q(-1,3),Q(0),Q(2,5),Q(3)]
    for n in range(6):
        for _ in range(20):
            A=[[Q(rng.randint(-3,3),rng.randint(1,5)) for j in range(n)] for i in range(n)]
            B=[[Q(rng.randint(-3,3),rng.randint(1,5)) for j in range(n)] for i in range(n)]
            coeffs=det_affine(A,B)
            assert len(coeffs)<=n+1
            assert coeffs[0]==det_leibniz(A)
            assert (coeffs[n] if n<len(coeffs) else Q(0))==det_leibniz(B)
            matrices+=1
            for x in xs:
                M=[[A[i][j]+x*B[i][j] for j in range(n)] for i in range(n)]
                assert evaluate(coeffs,x)==det_leibniz(M), (n,x)
                evals+=1
    print(f'N04_N05_ARITHMETIC_MODEL_PASS: {choose_checks} binomial entries; {nmax+1} Bernoulli values; {moments} moments; {matrices} affine pencils (degree, constant and top coefficient); {evals} determinant evaluations; LEAN_NOT_RUN')


if __name__=='__main__':
    main()
