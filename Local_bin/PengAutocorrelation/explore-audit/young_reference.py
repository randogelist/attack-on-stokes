r"""
Elementary replacement for sharp Young in the 2.002927 Peng bound.

This numerical test constructs a finite rational Young-inequality constant
and checks its integer certificate. No analytic library contributes to the
certificate. exp and pi enter only the heuristic choice of positive G_i.
All inequalities on the generated integer arrays use exact arithmetic.

PROPOSITION
For Z supported on M consecutive sites with positive entries, set
T_n = sum_i Z_i Z_(i+n), n>=0, R = sum_i Z_i^(3/2), S = sum_(n>=1) T_n^3.
Assume T_n decreases weakly, as obtained by the integer chain rearrangement.
Take any positive integers G_0,...,G_(N-1), total Q, and positive D_k with
P_j = sum_(i+l=j) G_i^2 G_l^2, zero off its support,
D_k^3 >= P_k + P_(k-1), 0<=k<2N. Write D = sum D_k. Then
                     16 Q^4 S <= R^4 D^3.
The tested G,D yield S <= (324761/10^6) R^4. The Peng checker verify.py
passes the same certificate.json with young=ball('0.324761') swapped in.

FINITE PROOF
Use the idea of Barthe, Optimal Young's inequality and its converse,
Lemma 1 (https://arxiv.org/pdf/math/9704210). Only elementary finite
algebra is needed with a piecewise constant reference. Number the target
cells [i,i+1] consecutively from 0. Put probability p_i=Z_i^(3/2)/R
on the target and g_j=G_j/Q on each source cell [j,j+1].
Map source to target by the increasing piecewise linear quantile map u.
Explicit construction: sort the union of the two cumulative probability
breakpoint lists; on each nonempty subinterval of mass, invert each
cumulative function by a single affine formula. The resulting source
pieces map to corresponding target pieces in order, endpoints matching,
with slope a=g_j/p_i for a piece on cells j,i.

For target separation t let H(t)=T_n^2 on n-1<|t|<n for n=1..M,
where T_M=0. Endpoints do not matter. Slice source pairs (x,y) by s=x+y.
On each pair of pieces with slopes a,b, labels j,l on source and i,h on
target, split further according to the signed unit bins of u(y)-u(x).
Let L be the nonnegative area of such a piece intersected with k<=s<=k+1.
An elementary definition using just sums of ramps is given below.
For each k=0,...,2N-1 form three finite sums over pieces and bins:
    I_k = sum L * Z_i Z_h T_n^2 a b
    A_k = sum L * (g_j g_l)^2
    B_k = sum L * T_n^3 (a+b)/2.
Term by term Iterm^3 <= R^4 Aterm Bterm^2, because Z_i^3=R^2 p_i^2
and ab <= ((a+b)/2)^2. Finite Holder yields I_k^3<=R^4 A_k B_k^2.
For an elementary proof, suppose this fails; normalize each of the
three arrays by its total. Each normalized positive I term would have
its cube strictly below the corresponding normalized A times B squared,
so 3I < A+2B there by AM-GM. Sum to contradict equality of totals.
If A or B total is zero then I total is zero as well.

Three area facts:
 1. A_k = (P_k+P_(k-1))/(2Q^4). Each unit square of source cells j,l
 contributes half its area to k=j+l and half to k=j+l+1.
 2. B_k <= S. For fixed s the map x -> u(s-x)-u(x) is decreasing,
 with slope -(a+b) on each piece. Its image intervals are disjoint
 except for endpoints. In one signed bin the sum of slice lengths times
 (a+b) is therefore <=1. Sum signed bins with weight T_n^3/2.
 3. sum I_k = sum_(n=1..M)(T_(n-1)+T_n) T_n^2 >= 2S.
 The factor ab carries areas to target cells. In a target unit square
 of labels i,h the separation is split equally between consecutive
 bins at h-i. Thus the positive bin [n-1,n] costs half of the two
 indicated correlations, and the negative bin costs the other half.

Let K=max_k I_k/D_k; now K^3<=R^4 S^2/(2Q^4), and 2S<=sum I_k<=K D.
Cube and cancel S^2 when S>0, obtaining the claim.

AREA CALCULUS WITH ONLY FINITE SUMS
No abstract real integral, Fubini, Jacobian or inverse-function theorem
is required. All slice lengths below are piecewise affine in s.
Evaluate areas on each interval of s by summing length times the mean
of the endpoint heights over a common partition including all breakpoints.
Refinements do not affect the answer by linear interpolation. Consequently
area is additive, linear and monotone, and the area of (s-c)_+ over
[-U,U] is (U-c)^2/2 whenever U>|c|. Take U large enough for all the
finitely many breaks and to include [0,2N].

Specifically, intersect a source rectangle [x0,x1] x [y0,y1] with
V(y)-U0(x) >= n where U0,V are the affine maps on these two pieces,
with slopes a,b. At s=x+y this last half-plane is x<=d(s)=lambda*s+h,
lambda=b/(a+b), h=(V(0)-U0(0)-n)/(a+b) using affine extensions.
For a corner X,Y define
 W(X,Y;s) = max(0,min(s-Y-X, d(s)-X)).
This is exactly the x-length of x>=X, y>=Y, x+y=s, x<=d(s).
Use inclusion-exclusion W00-W10-W01+W11 to get the slice of the box,
then subtract the corresponding slice with n replaced by n+1 to get
a unit bin. Put q=s-X-Y and c=d(X+Y)-X. If c>=0,
 W=q_+-(1-lambda)*(q-c/(1-lambda))_+;
otherwise W=lambda*(q+c/lambda)_+.
By the ramp formula, the area of W over [-U,U] is in both cases
 (lambda*U+h-X)^2/(2lambda) - c_+^2/(2lambda*(1-lambda)).
The first term cancels under inclusion-exclusion. The second equals
 -(V(Y)-U0(X)-n)_+^2/(2ab). Thus multiplying box area by ab results in
an alternating sum of four functions of the target corners only.
Adjacent target pieces telescope. For full target unit squares the
second finite differences of integer positive-part squares give the
two halves claimed in fact 3. For fact 1 ignore the last half-plane,
so the corner slice is just (s-X-Y)_+; use the same ramp formula.
"""
from math import exp, pi
from pathlib import Path
import json


def upper_cube_root(x):
    low, high = 0, 1 << ((x.bit_length() + 2) // 3)
    while high - low > 1:
        m = (low + high) // 2
        if m**3 < x:
            low = m
        else:
            high = m
    return high


def generate():
    # The sample is merely a proposal. Correctness is checked below.
    H = 1536
    G = [round(10**12 * exp(-pi * (2.4*i/H)**2)) for i in range(-H, H+1)]
    E = [x*x for x in G]
    P = [sum(x*y for x,y in zip(E[:k+1],E[k::-1])) for k in range(2*H+1)]
    P += P[-2::-1]
    D = [upper_cube_root(a+b) for a,b in zip([0]+P,P+[0])]
    return {"G": G, "D": D}


def check(data):
    G, D = data["G"], data["D"]
    if not G or len(D) != 2 * len(G) or not all(type(a) is int and a > 0 for a in G+D):
        raise ArithmeticError("invalid rows")
    # Independent packed-integer convolution. Base chosen to preclude carries.
    bits = (2 * len(G) * max(G)**4).bit_length()
    base = 1 << bits
    encoded = 0
    for a in reversed(G):
        encoded = (encoded << bits) + a*a
    product = encoded**2 * (base + 1)
    for k, d in enumerate(D):
        if (product & (base-1)) > d**3:
            raise ArithmeticError(k)
        product >>= bits
    if product != 0 or sum(D)**3 * 10**6 > 324761 * 16 * sum(G)**4:
        raise ArithmeticError("bad bound")
    print("PASS", len(G), len(D), sum(G), sum(D), bits)
    print("display only", sum(D)**3/(16*sum(G)**4))


if __name__ == "__main__":
    path = Path(__file__).with_name("young-reference.json")
    if not path.exists():
        path.write_text(json.dumps(generate()), encoding="utf-8")
    check(json.loads(path.read_text(encoding="utf-8")))
