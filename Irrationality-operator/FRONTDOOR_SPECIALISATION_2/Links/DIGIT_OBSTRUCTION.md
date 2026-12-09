# KINGS_LINKS_MASTER_DIGIT_OBSTRUCTION

Branch: main. B-Tier analytical derivation, not native-verified.
Mathematical donor: ad03a3462bd405353a2e24ffab389062d7d6f752.
Publication base: 98e04f8fb5cfbbcd7b64ab9a63d1cb10b1ad4ee3.
Scope: Li_18–Li_21, additive to Li_01–Li_17. Preserve King and Master
targets and the existing V39/V40 source status. Workflow observation:
workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78, no pin adoption.

## Root and scope

For b>=2, fix the King denominators d_j=b^(3^(j+1))+1 and the admissible
code c. Keep the literal packed V40 Master coordinates v_(X,n-1), target
v*_(n-1), and h(y)=(1+y/(1+|y|))/2. Set

    e_(X,n)=|h(v_(X,n-1))-h(v*_(n-1))|,
    a_(X,n)=e_(X,n)/(1+n^(-4)),  n>=1,
    P_c(X)=Im G_(c,X)(i)=sum_n n^(-3) W_c(n) a_(X,n).

Here 0<=e_(X,n),a_(X,n)<=1. The raw errors are independent of c, and
the King deformation is W_c(n)=1+sum_(j>=0)c_j/(d_(j+1)n^(2j+2)).
Li_17 identifies MASTER with P_c(X)->0 using the existing V39/V40
sector equivalences. These donor source claims remain uncompiled.

This extension constructs exact consequences of NONVANISHING and a
sharp obstruction to a purely field-invariant route. It does not assert
that the Master defect is positive or zero.

## Li_18 — single-digit gap and quantitative obstruction

The binary cube B={1,2}^N is contained in the original admissible
FRONTDOOR code space for every sigma in [0,1]. Indeed the ratio
d_(j+1)/d_j = A^2-A+1 with A=b^(3^(j+1))>=8 is >=57. The original
weight is at least 1 and at most floor(ratio/2), so alphabet>=2.
For two codes c+,c- differing only by increasing digit j from 1 to 2,
absolute convergence gives the exact difference

    Delta_j(X)=P_(c+)(X)-P_(c-)(X)
       = d_(j+1)^(-1) sum_(n>=1) a_(X,n) n^(-2j-5).

It is nonnegative, independent of all the unchanged digits. Set
S_X=sum_n a_(X,n)n^(-3). Then S_X<=P_c(X)<=2 S_X. For N>=1,

    S_X <= N^(2j+2) d_(j+1) Delta_j(X) + 1/(2N^2)
    P_c(X) <= 2 N^(2j+2) d_(j+1) Delta_j(X)+N^(-2).

Proof: for n<=N use n^(-3)<=N^(2j+2)n^(-2j-5); for n>N
use a<=1 and integral comparison of sum n^(-3) with integral_N^infty.
Conversely d_(j+1) Delta_j<=S_X<=P_c. Letting X tend to infinity
and then N increase yields, for ANY one fixed digit and pair,

    MASTER iff Delta_j(X)->0.

In particular for 0<epsilon<=1, P_c(X)>=epsilon and j=0, take
N=ceil(sqrt(2/epsilon)). Then N^2>=2/epsilon and N^2<=8/epsilon;
epsilon<=2N^2 d_1 Delta_0+epsilon/2 implies
    Delta_0(X)>=epsilon^2/(32d_1).
The quadratic scale is sharp in its exponent for general bounded
nonnegative error arrays: take a supported beyond N with fixed
positive value there; S_X is of order N^(-2), while d_1 Delta_0
is of order N^(-4). This is a uniform spectral estimate, not a
rate of decay in the arithmetic cutoff X.

## Li_19 — literal sector floors and subsequential reduction

Use GlobalOnePointDefectV39_uncompiled.lean,
IndependentGlobalZeroDefectEdges_uncompiled.lean,
GoldbachSectorGPRib.lean, AffineCorrelationSectorGPRib.lean and
ProviderFreeSingleHerglotzV40_uncompiled.lean at the mathematical donor.

Write z0=globalZeroDefect AX.AX_CAYLEY_STRUCTURAL U in [0,1],
z1=globalSharpDefect in [0,1], and g_X=goldbachPrefixIndicator X
in {0,1}. In the literal packed V40 tower:
  n=4m+1: v=z0, target 0;
  n=4m+2: v=z1, target 0;
  n=4m+3: literal encoded affine correlation and its singular-series target;
  n=4m+4: v=g_X, target 1.
For r=1,2,4 define C_(c,r)=sum_(m>=0)
W_c(4m+r)/((4m+r)^3(1+(4m+r)^(-4))). All are finite and positive.
Let P_aff,c(X) be the contribution from residue class 3. Then exactly

    P_c(X)=C_(c,1) z0/(2(1+z0))
          +C_(c,2) z1/(2(1+z1))
          +P_aff,c(X)+C_(c,4)(1-g_X)/4.

From the first atom of each fixed sector, W_c>=1 and
z/(2(1+z))>=z/4 for 0<=z<=1:

    P_c(X) >= z0/8 + z1/34 + (1-g_X)/257.

If Goldbach weighted positivity fails at even N>=4, g_X=0
for every X>=N. Therefore liminf P_c=0 forces z0=z1=0 and the
all-range Goldbach weighted-positive sector, and so implies the
three corresponding Challengers via the existing literal sector
exit theorems. No assertion that liminf is zero is made.

More precisely liminf_X P_c(X)=0 is equivalent to those three
sector statements AND existence of one strictly increasing
cutoff subsequence along which every eligible affine normalized
correlation converges to its specified singular series. Forward:
choose a subsequence with P_c->0; apply each positive atom bound
and continuity of h inverse. Reverse: under the three sectors
their contributions vanish, and the affine subsequence converges
by dominated convergence. This subsequential statement does NOT
give the full affine correlation limit. Singular-series and
prime-power stripping donors retain their original scope.

## Li_20 — compact cluster profile, digit tomography and Cantor dichotomy

Every cofinal cutoff sequence has a subsequence X_l with all
e_(X_l,n)->e_n in [0,1], by diagonal compactness. Put
a_n=e_n/(1+n^(-4)). Dominated convergence with 2n^(-3) gives
uniform convergence in all admissible codes c at fixed base to

    P_e(c)=sum_n n^(-3) a_n W_c(n)
           = S_e + sum_(j>=0) c_j beta_j(e),
    S_e=sum_n a_n n^(-3),
    beta_j(e)=d_(j+1)^(-1) sum_n a_n n^(-2j-5).

Indeed sup_c |P_c(X_l)-P_e(c)| <= 2 sum_n n^(-3)
|a_(X_l,n)-a_n| ->0. The associated positive error measures
converge in total variation uniformly in c, and their transforms
locally uniformly off [0,1].

If e is identically zero the response is identically zero.
Otherwise all beta_j(e)>0, and beta_(j+1)<=beta_j/57. The
first differing binary digit strictly dominates the entire later
tail (sum_(k>j) beta_k<=beta_j/56). Hence c->P_e(c) on B is
continuous and injective, strictly increasing in lexicographic
order. Its compact range is homeomorphic to Cantor space, perfect,
of continuum cardinality, and bounded away from zero by S_e>0.
It has Hausdorff dimension zero: fixing J digits leaves diameter
at most (57/56) zeta(5)/d_(J+1), and 2^J such cylinders cover the
range; for every positive s the s-dimensional covering cost tends
to zero by the superexponential denominators.

The coefficients of the single-digit gaps recover the entire
defect: d_(j+1) beta_j(e) are the Hausdorff moments of
nu_e=sum_n a_n n^(-5) delta_(n^(-2)). By uniqueness of finite
positive measures on [0,1] from all moments (Li_04), they determine
all masses and hence every e_n. If every Delta_j(X) has a limit,
all cluster profiles have identical moments and therefore coincide.
Compactness then implies full coordinatewise convergence of the
bounded errors, and the corresponding uniform probe convergence.
No conclusion that their common profile is zero follows just
from existence of the limits.

If MASTER fails, bounded nonnegative P_c does not tend to zero.
Choose a cofinal subsequence with P_c>=epsilon>0 and then a
diagonal convergent further subsequence. Uniform probe convergence
gives P_e(c)>=epsilon, hence e!=0. Conversely such a nonzero
cluster obstructs the Master limit. Thus MASTER is equivalent
to every cofinal cluster response having singleton (zero) range
on the binary cube; failure yields a common subsequence with
a perfect, zero-dimensional continuum of distinct positive
limiting values. For each fixed nonzero cluster and each fixed
countable base field K, only countably many binary codes can
give a response algebraic over K, since that algebraic closure
inside C is countable. This exceptional set may depend on the
cluster; no countable uniform exceptional set over all clusters
is inferred.

## Li_21 — same-generated-field obstruction and precise bridge

Let K0 be any countable subfield of C containing all undeformed
primitive Dirichlet values L(chi,2k+1), k>=1, as well as Q.
Such K0 exists because the primitive character/weight set is
countable; one may also include a prescribed countable base field.
For two binary codes differing on finitely many digits, the
FRONTDOOR value x changes by a rational number and each original
King coordinate changes by the finite K0-linear expression

    Ldeformed_(chi,k)(c')-Ldeformed_(chi,k)(c)
       =sum_(changed j) (c'_j-c_j)/d_(j+1)
                            L(chi,2k+2j+3).

Consequently the ORIGINAL generated fields
K0(x(c),{Ldeformed_(chi,k)(c)}) and
K0(x(c'),{Ldeformed_(chi,k)(c')}) are exactly equal. Both include
the original x. Finite edit orbits are countable and dense in B.

The FRONTDOOR value map restricted to B is injective by the
same first-digit dominance using d_(j+1)^(-1) with ratio<=1/57.
If the original KINGS theorem is supplied at K0, its one
countable exceptional real set pulls back to a countable set
of binary codes. Its saturation under countably many finite
digit flips is still countable. Thus one may choose a binary
code whose ENTIRE finite-edit orbit is outside the King's
exceptional set. All codes in that orbit have the identical
generated field of transcendence degree aleph0 over K0.
This uses the original King target as a theorem input, not a
new certification or an assertion of stronger independence.

Now, conditional on any nonzero cluster e from Li_20, P_e is
injective on B; even the above single same-field orbit therefore
has a countable dense set of distinct response values in the
perfect response range. Finite-edit field equality and the
King transcendence degree do NOT, just by themselves, identify
these external analytic readouts or their limits.

The precise load-bearing bridge is ASYMPTOTIC_FIELD_INVARIANCE:
for one same-field one-digit pair, P_(c+)(X)-P_(c-)(X)->0.
Li_18 proves that this bridge is equivalent to MASTER.
Invariance of every cluster response on every same-field
finite-edit orbit is also equivalent to MASTER. Another
sufficient route: prove that for every cluster its response
values on an uncountable binary code subset are algebraic over
one fixed countable base field (not varying generated fields);
Li_20 would force zero. Neither route is presently supplied
by KINGS. It is not valid to infer invariance from an identical
field, or from equality of transcendence degrees.

## Evidence and work boundary

Li_18–Li_21 are new paper-level identities and a conditional
obstruction dichotomy, not a proof of failure or truth of the
Master conjecture. The exact original Master law, or equivalently
the digit-gap vanishing, is still open. No new research axiom,
Lean execution, worker assignment, compilation, polling,
certification, or database/binary claim. The original donor
source and all existing evidence remain unchanged.

## Successor zero-line work

[Li_22–Li_26](UNIVERSAL_RH.md) uses the actual completed-L logarithmic derivative, not an encoded pre-existing defect. The explicit prime-kernel growth estimate and full universal analytic coverage are open.
