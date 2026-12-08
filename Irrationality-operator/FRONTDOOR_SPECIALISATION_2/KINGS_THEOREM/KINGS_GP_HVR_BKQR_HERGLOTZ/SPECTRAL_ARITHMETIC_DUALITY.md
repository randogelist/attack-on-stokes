# KINGS_SPECTRAL_ARITHMETIC_DUALITY

Branch: main
Classification: B-Tier analytical strengthening, not native-verified.
Parent source: fc1223db0724a86d41c859822d1225d385921d37.
Retain the original KH01–KH07 derivation in B-Tier.md.
Provider observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78;
patch NOTE-0051 read, no pin adoption or execution.

## Frozen companion target

For every original King admissible code c, every nonnegative sequence
a(n), n>=1, with sum a(n)/n^3 finite admits exact GP/HVR/BKQR/Herglotz
representations of its King-weighted spectral measure. The representations
recover a coefficient by a normalized isolated residue, determine the
cardinality of its support by Hankel rank, and have a quantitative finite
BKQR reconstruction of the analytic resolvent. For polylogarithmically
bounded sequences, the spectral tail retains the full linear counting
asymptotic and power-saving error exponent. These are unconditional
mathematical identities, not claims that a given arithmetic conjecture's
asymptotic or positivity premise is true.

## KH08 — exact coefficient recovery and support-rank theorem

Use the original W_c(n)=1+sum_j c_j/(d_(j+1) n^(2j+2)).
From KH01, 1<=W_c(n)<=2 and 0<=W_c(n)-1<=n^(-2), uniformly in c.
Set t_n=n^(-2), p_c(n)=W_c(n)n^(-3), and define

    mu_(c,a) = sum_n a(n)p_c(n) delta_(t_n)
    m_(c,a)(r) = integral t^r dmu_(c,a)
    F_(c,a)(z) = integral (t-z)^(-1) dmu_(c,a).

The weighted diagonal operator D_(c,a) e_n=a(n)p_c(n)e_n is trace class
and positive; the original diagonal T is unchanged. KH02–KH06 apply
with the mass of this measure in the error bounds (not the original
universal zeta(3) bound unless a=1). F is Herglotz in the nonnegative
imaginary-part convention, strictly positive imaginary part if a is
not identically zero. Since the only accumulation of the t_n is 0,
F is analytic on C minus {0,t_1,t_2,...}, extends meromorphically
across each isolated t_n, and

    Res_(z=t_n) F_(c,a)(z) = -a(n)p_c(n).

Indeed the term with index n has this residue; the other terms are
analytic in a sufficiently small disk by a uniform bound on their
denominators and summability of their masses. A missing atom is a
removable singularity with residue zero. Since p_c(n)>0,

    a(n) = Res_(t_n) F_(c,a) / Res_(t_n) F_(c,1).

Equivalently, a(n)=mu_(c,a)({t_n})/mu_(c,1)({t_n}). Thus deformation
cancels exactly. This requires the a-weighted representation, not
just the original unweighted moment array.

For H_N=(m_(c,a)(i+j))_{0<=i,j<=N}, let s be the size of {n:a(n)>0},
allowing s=infinity. Then

    rank H_N=min(N+1,s)
    sup_N rank H_N=s (in N union {infinity}).

The Gram form is the polynomial L2 norm under mu_(c,a). With at least
N+1 distinct positive atoms every nonzero polynomial of degree at
most N has positive norm. With finite s<=N+1 the evaluation map onto
C^s is surjective by Lagrange interpolation, so the Gram rank is s.
The empty support yields rank zero. Equivalently, infinite support iff
H_N is strictly positive definite for all N iff mu_(c,a)((0,epsilon))>0
for every epsilon>0. This rank theorem is not a transcendence-degree
theorem. The finite-rank criterion detects the arithmetic support
without using the KINGS independence conclusion.

## KH09 — quantitative BKQR/Herglotz reconstruction

For any finite positive measure mu on [0,1], let M=mu([0,1]),
B(r,s)=integral t^r(1-t)^s dmu(t), and d=dist(z,[0,1])>0.
For N>=1 define

    F_N(z)=sum_(j=0)^N binom(N,j) B(j,N-j)/(j/N-z).

This is the integral of the Bernstein polynomial of f_z(t)=1/(t-z).
For a binomial random variable J with parameters (N,t),
E(J/N)=t and Var(J/N)=t(1-t)/N. Taylor's integral remainder
on the real segment [0,1] gives

    |f_z(u)-f_z(t)-f_z'(t)(u-t)| <= d^(-3)|u-t|^2

because |f_z''|<=2/d^3. Taking the binomial expectation cancels the
linear term, and integrating yields the exact error estimate

    |F_mu(z)-F_N(z)| <= M/(4 N d^3).

The approximation uses only a finite number of original plus moments:
B(j,N-j)=sum_(h=0)^(N-j) (-1)^h binom(N-j,h) m_(j+h).
Consequently the finite-coordinate support is contained in {0,...,N};
the complex plus coefficients depend only on N and z, not the cutoff
or sector. Minus coefficients may be zero. For any family of cutoff
measures and its target with common mass bound M, the estimate is
uniform in the cutoff and locally uniform in z outside [0,1]. For
a=1 King measures, M<=2 zeta(3) uniformly in code. The same proof for
finite complex measures uses total variation rather than mass.

This constructs the analytic-domain uniform finite-coordinate and
target-truncation providers described by Master V16
BKQRHerglotzTruncationRepresentation, for the matching moment family.
It works for arbitrary bounded positive measure families, not just
spectral cutoff sequences.

## KH10 — exact V16 marked-profile adapter

The literal MasterPackage HerglotzData profile has domain C and
BKQRHerglotzSamplingIdentification uses plusSample(m)=m and
minusSample(m)=-(m+1). The actual analytic Cauchy transform is not
defined at every such point (and its values do not equal the marks).
Do not identify those values with moments.

For any sector-indexed bounded positive measure family, build the
following marked data profile:
  * at z=m>=0 integer: Hsharp(z)=m_m;
  * at z=-(m+1) negative integer: Hsharp(z)=m_m-m_(m+1);
  * at all remaining z outside [0,1]: Hsharp(z)=F_mu(z);
  * at remaining z in [0,1]: Hsharp(z)=0.

The branches are disjoint, and the same rule applies to the target.
The upper-half-plane restriction is exactly the analytic Herglotz
function; the full marked profile is not asserted to be analytic
across the real line. The four sampling equations of the literal
Master interface now hold by definition, without changing its type.

For the Nth approximating profile use exact values at marks and zero
on the remaining segment; use the KH09 Bernstein reconstruction
elsewhere (take N+1 in place of N if the truncation index starts at 0).
At a plus mark take singleton support {m} with plus coefficient 1;
at a minus mark use singleton support {m} with minus coefficient 1;
at a zero branch take empty support; on the analytic branch expand
the finite Bernstein sum into plus moments. Each branch is an exact
finite coordinate representation, with coefficients independent of
sector and cutoff. The mark and zero errors are identically zero.
On the analytic branch the KH09 error bound proves profile_uniform
and target_tendsto when the masses are uniformly bounded in each sector.

Thus the literal V16 C/D representation interfaces have a concrete
paper-level provider on any chosen common bounded moment tower.
This is a marked-data adapter, not an assertion that the raw Cauchy
transform has the required integer values or is entire. The target
Master arithmetic moment towers and AHVR equivalences are not yet
identified with these families. No existing Master profile is replaced.

## KH11 — exact reversible spectral counting transform

Assume a(n)>=0 and a(n)=O((log(n+1))^L) for some fixed L>=0.
The following proof works also for signed/complex a with this bound
by absolute convergence; positivity claims then use positive parts.
Define

    A(X)=sum_(n<=X) a(n)
    b(n)=a(n)W_c(n)
    Q(X)=sum_(n<=X) b(n)
    R(X)=sum_(n>X) b(n)n^(-3) = mu_(c,a)([0,X^(-2))).

At real X>=1 the strict tail and inclusive prefix are complementary.
Q(X)-A(X)=O(1) uniformly in the code, since
|b(n)-a(n)|<=|a(n)|/n^2 and the latter is summable. Integration by
parts (or interchange of absolutely summable step functions) gives

    R(X)=3 integral_X^infty Q(t)t^(-4)dt - X^(-3)Q(X),
    Q(X)=R(0)+3 integral_1^X t^2 R(t)dt-X^3 R(X),

where R(0)=sum_(n>=1)b(n)n^(-3). For the second identity each term
with n<=X contributes b(n) and each n>X cancels. Both formulas
use the original integer endpoints, without smoothing the cutoff.

For any fixed C (real, or complex in the signed version), if
Q(X)=CX+o(X), substitution in the first identity gives
R(X)=C/(2X^2)+o(X^(-2)); bound the integral remainder by epsilon
times integral_X^infty t^(-3)dt. Conversely substitution in the
second identity gives Q(X)=CX+o(X): the integral of o(1) in
t^2 R(t) is o(X), and X^3 o(X^(-2))=o(X). Since Q-A is bounded,

    A(X)/X -> C  iff  X^2 R(X) -> C/2.

For 0<theta<1 the same two identities send an O(X^theta) error
to O(X^(theta-3)) and back, because
integral_X^infty t^(theta-4)dt = X^(theta-3)/(3-theta)
and integral_1^X t^(theta-1)dt = (X^theta-1)/theta.
The bounded deformation error is absorbed in O(X^theta).
More generally the same equivalence holds with
O(X^theta (log X)^L') and O(X^(theta-3)(log X)^L') for fixed L'>=0,
using the corresponding elementary integral estimates. In particular
the classical one-point square-root/log-squared error scale for the
von Mangoldt counting function is preserved. No RH or sharp AHVRPNT
conclusion is inferred from this transfer.

## KH12 — exact arithmetic specializations

Use the actual affine definitions in MasterPackage/Challengers.lean
at the parent and the six-sector exits in ArithmeticSpecialisations.lean.

1. Dickson: a_S(n)=1 if every affine form of S is prime at n, else 0.
   The literal cofinal-hit sector is equivalent to infinite Hankel
   rank of the corresponding King measure for every eligible S.
   In particular the twin pattern S=(n,n+2) has infinite support
   iff all its Hankel matrices are positive definite. Equivalently
   its spectral mass is positive in every interval (0,epsilon).
   These conditions are equivalent to TPC, not proved by the
   unweighted King theorem.

2. Quantitative affine Hardy–Littlewood: take the exact existing
   mangoldtProduct S n. The growth assumption follows from the
   finite positive-slope affine system and Lambda(m)<=log(m).
   Retain the literal singular-series convergence predicate.
   For every eligible S, the remaining normalized weighted
   correlation law is equivalent to
       X^2 R_(c,mangoldtProduct S)(X) -> singularSeries(S)/2.
   This also restricts to the fixed-shift Challenger. It does not
   prove either the correlation law or product convergence.

3. Goldbach: for each even N>=4 use a_N(n) equal to the exact
   nonnegative logarithmic prime-only weight for a prime pair
   n,N-n (zero outside the allowed finite range). Then the
   existing weighted count is positive iff mu_(c,a_N) has
   positive mass iff its zeroth Hankel matrix has rank one.
   Exact weighted counts can be recovered by summing the
   normalized residue readouts over the finite range. No
   positivity is assumed; the all-range statement is open.

4. One-point: a(n)=Lambda(n), or character-twisted Lambda(n)
   using the signed/complex extension, has the same spectral
   error equivalence. The literal AHVRPNT_UNCONDITIONAL in this
   repository is a sharp zero-statistic reconstruction contract,
   not simply a classical PNT error estimate. Its exact link
   to these spectral readouts remains open.

5. Universal RH: no identification with the completed-L zero
   measure or the universal Cayley zero-loss sector is supplied.
   Herglotz positivity of an arithmetic coefficient measure says
   nothing about the real parts of nontrivial L-function zeros.

## Assembly and evidence

KH08–KH12 give exact coefficient/support readout, uniform
BKQR truncations, a literal marked-profile adapter, and reversible
arithmetic asymptotics. Together with KH01–KH07 the companion
is a stronger on-paper theorem. The King representation is now
a candidate concrete provider of the V16 representation groups
C/D for bounded moment towers; identifying the intended arithmetic
towers and supplying A/B remain open. The stronger conjectural
arithmetic conclusions are not part of the unconditional root.

No Lean source, compilation, worker request, audit, proof certification,
or evidence promotion. Existing theorem, project goal and Master
interfaces unchanged. Formalization should use explicit typed
domain distinctions and preserve all original arithmetic targets.
