# KINGS_MONTGOMERY_CENTERED_HL_AGGREGATE

Branch: main. B-Tier analytical continuation; no native verification.
Mathematical donor: f4db94938905c8ef1176d78e3f169c7b99325df9,
MONTGOMERY_LOCAL_PRIME_MOMENTS.md (Li_89--Li_94).
Publication base: f4db94938905c8ef1176d78e3f169c7b99325df9.
Workflow observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no provider pin adoption, compiler assignment or execution.
Scope: Li_95--Li_99, additive to Links; the ordinary-zeta Montgomery
target, Master, King, Royal Court and frozen project goal are unchanged.

## Scope and main result

Keep the exact FAR moment target of Li_92:
    (1/Y) integral_(I_Y) |P_h(t)|^4 dt
                      << log^4(2h)/h^(3/2),
    I_Y=[Y-2,2Y+2], Y^10<=h<exp(Y),
uniformly on the designated dyadic grid (the analysis below in fact
allows all real h in this range). P_h is the actual compact centered
prime-only wavelet of Li_89, with fixed smooth signed kernel W.
The corresponding Mangoldt wavelet is B_h from Li_89.
Assume RH explicitly for the previously established Li_91
mean-square bound. RH remains open within the project.
The discrete centering identity, Newton expansion, small-window
bound, singular-series model and partial summation estimates below
are unconditional. Repeated-index removal at the stated scale
uses RH. The genuine moving four-shift discrepancy remains open.
The NEAR high-moment provider of Li_92 and lower extremum of Li_81
are not supplied here. No proof of the selected Montgomery
conjecture or new numerical zero-free range is asserted.

External input: H. L. Montgomery and K. Soundararajan, Primes in
short intervals, Comm. Math. Phys. 252 (2004), 589--617,
https://arxiv.org/html/math/0409258v1 (equations (4)--(12),
the Montgomery--Vaughan upper bound immediately preceding
Theorem 1, and Theorem 3 for the prime-moment context).
We use the classical FIXED fourth-order reduced-residue estimate,
not an extrapolation of Theorem 3 to its unsupported length range
or to the growing NEAR moment orders. Their actual prime-moment
results require Hardy--Littlewood input; their finite reduced-
residue model estimate is unconditional. No priority claim.

## Li_95 -- integer centering and exact removal of every repeated pattern

Set lambda_p(n)=log(n) if n is prime and 0 otherwise, n>=1,
a(n)=lambda_p(n)-1. For t in I_Y define
    v_n(t)=exp(-t/2) a(n) W(h(log n-t)),
    C_h(t)=sum_(n>=1) v_n(t).
Only n in [exp(t-1/h),exp(t+1/h)] contribute.
The continuous centering in P_h is exp(-t/2) times the integral
of W(h(log u-t)) over u>0. The total variation of this function
is exactly the total variation of W, by monotone substitution,
independent of h,t. Comparison of integer summation to integration
using the floor-function error gives
    C_h(t)-P_h(t)=O(exp(-t/2)).
Thus the FAR fourth-moment scale is preserved in both directions
by Minkowski: ||C_h-P_h||_(4,normalized I_Y)<<exp(-Y/2),
which is o(log(2h)h^(-3/8)) uniformly for h<exp(Y).
The discrete centering does not discard the main term;
it replaces it with a controlled quadrature error.

Write p_j=sum_n v_n^j and
    Q_4(t)=sum_(n_1,n_2,n_3,n_4 pairwise distinct) prod_i v_(n_i)(t),
where tuples are ordered. Newton's identity for the fourth
elementary symmetric polynomial is exactly
    C_h^4=Q_4+6p_2 C_h^2-8p_3 C_h-3p_2^2+6p_4.
All variables are real. Here distinct integers means distinct
centered coefficients, not exclusively four atomic primes.
This single formula handles every repeated-index pattern,
including (2,1,1) and the subtraction terms.

On I_Y the support contains O(exp(t)/h+1)=O(exp(t)/h)
integers because exp(t)/h>=exp(-2).
Also max_n |v_n(t)|<=A_Y=C Y exp(-Y/2),
and p_2(t)<=C Y^2/h. Consequently |p_3|<=A_Y p_2,
p_4<=A_Y^2 p_2, and
    |p_3 C_h| <= (p_2 C_h^2+A_Y^2 p_2)/2.
By Li_90's direct prime-power estimate,
    |P_h(t)-B_h(t)|<<Y/h+Y log(2Y) exp(-Y/2).
Under RH, Li_91 gives the normalized second moment of B_h
<<log^2(2h)/h+exp(-Y)h^(-4). Since h<exp(Y),
the direct error and quadrature error imply
    (1/Y) integral_(I_Y) C_h(t)^2 dt
                    << Y^2(1+log Y)^2/h.
The Newton identity and these estimates prove
    (1/Y) integral_(I_Y) |C_h^4-Q_4| dt
         << Y^4(1+log Y)^2/h^2
          = o(log^4(2h)/h^(3/2))
uniformly in the FAR range. Indeed sqrt h>=Y^5,
and the remaining factor is O((1+log Y)^2/Y).
This is a genuine strengthening of Li_93: every repeated
centered index has now been controlled at the required scale,
including terms corresponding to continuous centering in that
earlier representation. The four-distinct centered correlation
Q_4 is the remaining part, not just the uncentered four-prime sum.

## Li_96 -- exact finite Hardy--Littlewood model

For a finite set D of at most four distinct integer shifts, put
    S(D)=prod_p (1-1/p)^(-|D|)(1-nu_p(D)/p),
    S(empty)=1,
where nu_p(D) is the number of occupied residues mod p.
Define the genuine centered singular series
    S0(D)=sum_(J subset D) (-1)^(|D|-|J|) S(J).
This is the classical centering of Montgomery--Soundararajan.
These definitions cover inadmissible sets (their uncentered
series is zero) and are translation-invariant.

Partition the x-domain [exp(Y-2),exp(2Y+2)] into intervals
[X,X'] with X<X'<=2X, using successive doubling, except the
last may be shortened. There are O(Y) cells, all with
log X comparable to Y. Since h<exp(Y), X/h>=exp(-2).
For each cell take D_X=ceil(6X/h)+2 and L_X=2D_X+1,
so L_X is comparable to X/h with absolute constants.
For x in this cell, n=floor(x), define for |d|<=D_X
    w_x(d)=W(h log((n+d)/x)).
All relevant n+d are positive for large Y since h>=Y^10,
and every nonzero window coefficient lies in this shift range.
The weights satisfy
    sup_d |w_x(d)|+sum_(d=-D_X)^(D_X-1)|w_x(d+1)-w_x(d)|
                         <= C_W.
This follows from the monotone change of variable in d and
bounded variation of W. No assumption on the actual primes.

To bound the MODEL on a cell with L=L_X>=X^(1/6), use the
finite squarefree modulus Q=prod_(p<=X^10) p and B=Q/phi(Q).
Here Q is purely a theoretical reduced-residue model, not an
integer constructed or enumerated by the assistant.
Mertens' product estimate gives B<<log X.
For r uniform modulo Q set
    Z_d(r)=B 1_(gcd(r+d,Q)=1)-1.
For distinct d_i the expectation of the product of Z_d equals
S0_Q(D), the centered finite Euler product. This is the Chinese
remainder theorem followed by expanding the centered product.
For every subset of at most four shifts, all p>X^10 are larger
than any nonzero shift difference. Their local factor is
1+O(p^(-2)); the product tail differs from 1 by O(X^(-10)).
The finite product is bounded in absolute value by B^4, also
when a local factor vanishes. Hence uniformly in the shift set,
    |S0_Q(D)-S0(D)|<< (log X)^4 X^(-10).
The aggregate error for all ordered distinct tuples of shifts
is O(L^4 (log X)^4 X^(-10)), negligible compared with
L^2 (log X)^4 since L=O(X).

For a consecutive interval of l shifts, the unconditional
Montgomery--Vaughan reduced-residue bound (as stated in
Montgomery--Soundararajan immediately before Theorem 1) gives
    E_r |sum_(j=1)^l Z_j(r)|^4
       << (l B)^2 (1+ C l^(-1/28) B^18)
for l>=2. The constants are fixed for order four. Translation
of the shifts does not affect the uniform residue expectation.
If L^(1/3)<=l<=L, then l>=X^(1/18), so the error factor is
bounded uniformly for sufficiently large X. For l<L^(1/3)
the deterministic bound l(B+1) is at most C sqrt(L B) for
large X (since B=O(log X), L>=X^(1/6)). It follows for
every prefix of the full shift interval that its L4 norm
over r mod Q is <=C sqrt(L B). Abel summation in d and
Minkowski, using the variation bound for w_x, now give
    E_r |sum_d w_x(d) Z_d(r)|^4 <<_W L^2 B^2.
In particular its second moment is O(LB).

Apply the exact Newton identity of Li_95 to the finite
real model values w_x(d) Z_d(r). Their maximum magnitude
is O(B), their squared sum is O(L B^2) deterministically,
and their cubic and fourth sums are bounded by O(B) and
O(B^2) times their squared sum, respectively. Using the
model second moment just proved, the absolute expectation
of the repeated-index part is O(L^2 B^4).
Therefore, uniformly in x in this cell,
    |sum_(d_1,...,d_4 distinct) prod_i w_x(d_i) S0({d_i})|
                         <<_W L^2 (log X)^4.
This is an unconditional bound on the signed DISTINCT
centered singular-series model, for smoothly weighted
windows, not an estimate of actual prime correlations.
The model is finite only as a mathematical device; it
does not require enumerating Q. The cited fixed-order
residue estimate suffices; no uniform growing-order
asymptotic is presumed.

## Li_97 -- exact moving aggregate receiver for FAR

For each cell with L_X>=X^(1/6), define the real signed error
    E_(X,h)=integral_X^X' x^(-3)
      sum_(d_1,...,d_4 distinct, |d_i|<=D_X)
        prod_i w_x(d_i)
        [prod_i a(floor(x)+d_i)-S0({d_1,...,d_4})] dx.
The normalization x^(-3) is exact: each of the four normalized
coefficients contributes x^(-1/2), and dt=dx/x.
This is a signed sum of actual centered correlations minus
their genuine singular-series model, with the original
compact wavelet weights.

The model contribution to the fourth moment on such a cell is
    O(X^(-2) L_X^2 (log X)^4)=O(Y^4/h^2),
by Li_96, independently of the arithmetic conjectures.

For the other cells, L_X<X^(1/6), the trivial support and
coefficient bound gives
    integral_X^X' |C_h(log x)|^4 dx/x
       << L_X^4 (log X)^4/X^2.
Since h is comparable to X/L_X and log h comparable to
log X in this small-window case, the ratio to
log^4(2h) h^(-3/2) is O(L_X^(5/2)/sqrt X)
=O(X^(-1/12)). Thus these cells need no correlation estimate.

Sum the exact decomposition over all cells and divide by Y.
The total small-window contribution is negligible, as is the
model contribution O(Y^4/h^2). The absolute repeated-index
error over the large-window cells is bounded by the global
bound in Li_95. Hence under RH,
    (1/Y) integral_(I_Y) C_h(t)^4 dt
        = (1/Y) sum_(large-window cells) E_(X,h)
                    + o(log^4(2h)/h^(3/2))
uniformly in FAR. The original P_h and C_h have equivalent
fourth-moment upper bounds by Li_95; no assumption of a
bound on the difference of their raw fourth powers is needed.

Consequently, under RH, the FAR provider of Li_92 is
equivalent to the following signed aggregate upper bound:
    (1/Y) sum_(large-window cells) E_(X,h)
                          <= C log^4(2h)/h^(3/2)
uniformly in the FAR range. An absolute bound on the
aggregate is equivalent as well: it differs from a
nonnegative actual fourth moment by the negligible terms.
It is sufficient (not necessary) to bound each individual
cell error by C log^4(2h)/h^(3/2).
The entire model and the repeated patterns have been
estimated at the required scale. It is the actual weighted
centered four-distinct-pattern error, not its model or
the arithmetic identity, which still needs a proof.

## Li_98 -- exact absolute-error budget and its limitation

For fixed cell and distinct tuple d write
    e_(d,X)(u)=sum_(floor(X)-2<=n<=u)
                  [prod_i a(n+d_i)-S0({d_i})],
for u in [floor(X)-2,ceil(2X)+2]. Take X large so that all
n+d_i here are positive. Negative shifts cause no issue.
Let Emax_(d,X) be the supremum of its absolute value on
that interval.

Write x=n+y, 0<=y<1, and integrate first in y. For fixed y
the integer n ranges over one contiguous subinterval of
the prefix range. The weight as a function of real n is
    G(n)=(n+y)^(-3) prod_i
                 W(h log((n+d_i)/(n+y))).
On this interval |G|<<X^(-3), and its derivative is O(X^(-4)).
Indeed each derivative of the logarithmic argument is
h(y-d_i)/[(n+d_i)(n+y)], of size O(h(D_X+1)/X^2)=O(1/X)
because h D_X=O(X) and h=O(X) in all cells under consideration.
Bounds for W and W' are fixed. Thus total variation of G
is O(X^(-3)). Ordinary partial summation, subtracting prefix
values when the n interval starts later, proves
    |E_(X,h)| << X^(-3) sum_(d_1,...,d_4 distinct) Emax_(d,X).
This is a sufficient ABSOLUTE error budget, not the desired
signed averaging or a converse.

In particular, suppose one had a uniform square-root
pointwise error Emax_(d,X)<<_eps X^(1/2+eps) for these
actual centered prime-only correlations for all the moving
distinct tuples. This is an extra strong hypothesis, not a
consequence of RH or the Master source. The direct bound gives
    |E_(X,h)| <<_eps X^(3/2+eps)/h^4.
For a fixed small eps>0 it reaches the required per-cell
far-moment scale if h>=X^(3/5+eps) (with room to absorb logs).
It does NOT reach it at h comparable to sqrt(X), still
less at h a fixed power of log X. In the actual log block
[Y,2Y] the relevant upper frequencies go only to exp(Y),
and some large-window cells have x of size exp(2Y).
The absolute bound therefore cannot cover the full FAR range.

Equivalently the sufficient per-tuple average absolute-error
budget is
    (1/L_X^4) sum_(d_i distinct) Emax_(d,X)
                   << h^(5/2) log^4(2h)/X.
At h comparable to sqrt X this is O(X^(1/4) log^4 X);
at h polylogarithmic in X it can even tend to zero.
This exhibits the inadequacy of summing square-root error
bounds absolutely. It does NOT prove that a sharper use of
a uniform Hardy--Littlewood conjecture could not give FAR;
one would have to exploit the signs, weights, or additional
structure of those actual errors. No conjectural error is
represented as known.

## Li_99 -- literal Master junction and remaining signed-average provider

Read the exact source at mathematical donor f4db94938905c8ef1176d78e3f169c7b99325df9:
    sieg-und-heil/MasterPackage/Challengers.lean
    sieg-und-heil/MasterPackage/ArithmeticSpecialisations.lean
    sieg-und-heil/MasterPackage/SectorIdentityMinimal.lean.
ArithmeticSpecialisations.AffineSector is the alias for
FiniteAffineSystem.AffineHardyLittlewoodConjecture. Its literal
definition is
    forall S : FiniteAffineSystem, S.Eligible ->
       S.SingularSeriesConverges and
       Tendsto (fun X : Nat => S.weightedCorrelation X / (X : Real))
           atTop (nhds S.singularSeries).
It is a fixed-system limit, despite the word quantitative
in the description. Its fixed-shift consequence is documented
by AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT. Neither source
gives a rate or a uniform bound when the finite system moves
with X. The Master GP/HVR packing does not itself add such a rate.

Conditionally on that actual fixed-shift weighted Mangoldt law,
the fixed distinct prime-only patterns have the same limits:
for each fixed tuple, deleting prime powers changes the
normalized correlation by o(1), from the O(sqrt X log X)
number of possible prime powers and the fixed number of
logarithmic weights. Fixed inadmissible prime-only patterns
have zero limiting uncentered correlation because one
shifted prime must equal the fixed local obstructing prime,
giving only finitely many n. Negative shifts are handled
by translation and finitely many boundary terms.
Expand a(n)=lambda_p(n)-1 to get the centered limit
S0(D) for each fixed tuple. This only gives o_D(X)
prefix errors, uniformly for prefixes in a fixed multiple
of X, one fixed D at a time. It does not control
the sum in Li_97 with D varying over a rapidly growing set.
No Master theorem is promoted or replaced by this argument.

The new precise missing FAR provider is
    KINGS_MONTGOMERY_SIGNED_CENTERED_HL_AGGREGATE:
    (1/Y) sum_(large-window cells) E_(X,h)
                  <= C log^4(2h)/h^(3/2)
uniformly over Y^10<=h<exp(Y) on the Li_92 grid.
Under RH it is exactly equivalent to the FAR bound.
The classical finite reduced-residue main model and
all repeated-index contributions are already controlled
at this scale. This is a genuine narrowing of Li_93.
The remaining aggregate, the NEAR bound, ordinary RH,
and the lower-extremum provider are open. Even complete
fixed-pattern convergence of Master is not evidence that
the new aggregate estimate holds. King weighting is
still harmless by Li_94, and no new inequality follows
from the algebraic independence conclusion alone.

KINGS_MONTGOMERY_CENTERED_HL_RECEIVER_STRENGTHENED_B_TIER is the
scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native work pass,
final certification, database admission or theorem-binary publication.

## Successor local fourth-moment receiver

[Li_100–Li_104](MONTGOMERY_LOCAL_FOURTH_MOMENT.md) stops the smoothing at the local square-root scale and gives a fixed-order fourth-moment receiver with stronger locality and weaker moment-size requirements. It identifies an additive connected-cumulant sufficient input and separates the open transition range. All missing conjectural providers remain explicit.
