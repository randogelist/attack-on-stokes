# V51–V52 — theta polynomial to certified contour zero table

Status: B-Tier source candidate; all new Lean files have the
`_uncompiled` suffix. No native compiler run, argument-principle
certification, numerical zero-table certification, RH proof or TPC proof
is claimed.

## 1. Live V47–V50 foundation

The current branch already contains a parallel V47–V50 contour line:
- V48: `WeilContourMeshV48_uncompiled.lean` proves a complex quotient
  difference estimate and unit-interval complex quadrature error.
- V48: `WeilContourSampleCertificateV48_uncompiled.lean` turns Xi and
  derivative node bounds into boundary nonvanishing, segment error and a
  four-sided contour-count error.
- V49: `WeilCauchyDiskBoundsV49_uncompiled.lean` derives first- and
  second-derivative bounds from a Cauchy disk envelope.
- V49: `WeilHolomorphicContourPacketV49_uncompiled.lean` turns a
  holomorphic approximant with uniform disk error into V48's edge packet.
- V50: `WeilXiThetaSplitV50_uncompiled.lean` supplies the theta-integral
  representation of the completed principal Xi.
- V50: `WeilXiThetaEnvelopeV50_uncompiled.lean` bounds the infinite
  theta-integral tail exponentially and gives a disk norm envelope.
- V50: `WeilXiThetaPolynomialV50_uncompiled.lean` builds an entire finite
  polynomial approximant of Xi, with tail, Taylor and coefficient errors.

The key finite approximant has the form

    Xi_K,c(s) = 1/2 + s(s-1)/2 *
      sum_{k<K} c_k * (s^k + (1-s)^k),

where the coefficients enclose the finite theta moments
(int_1^T \mathrm{momentDensity}_k(t)\,dt).

## 2. V51 — build a Cauchy disk from the theta polynomial

For a compact contour edge (z(u)), V51 assumes a disk radius (ho>0)
and a region bound containing every circle point (w) around every edge
point. The region controls

    ||w|| <= R,   ||1-w|| <= R,
    Re(w) <= 2B,  Re(1-w) <= 2B.

The V50 theta envelope then yields

    ||Xi(w)|| <= A := 1/2 + R^2 * thetaMassConstant(B).

The V49 Cauchy receiver produces

    B1 = A/rho,
    B2 = 2A/rho^2,
    L0 = ||b-a|| * B1,
    L1 = ||b-a|| * B2.

The V50 polynomial is entire and its uniform error is

    E = R^2/2 * (
        2*thetaMassConstant(B)*exp(-T/2)
        + compactTaylorRadius(R,T,K)
        + sum_{k<K} 2*e_k*R^k
    ).

V51 places these values into `EdgeHolomorphicPacket`. The finite Xi
and derivative node values, their rounding radii, positive sample gap,
and final quotient rounding remain explicit packet fields. The sample
gap is exactly the V49 condition

    mu + (eta0 + E) + L0/J <= ||xiValue_j||.

It is not inferred from the polynomial approximation alone; it is a
separate positive lower certificate for the actual boundary values.

## 3. V52 — finite theta moments from unit meshes

For each moment index (k<K), use the exact affine substitution
(t=1+(T-1)u):

    thetaMoment(T,k)
      = integral_0^1 (T-1) * momentDensity_k(1+(T-1)u) du.

The source proves this reparameterization, including the degenerate
case T=1. A `MomentEntry` supplies:
- a finite left-node mesh size (J>0);
- a Lipschitz constant (L) for the scaled moment density;
- node values with uniform error (eta).

V48's complex mesh theorem then gives the explicit coefficient enclosure

    ||c_k - thetaMoment(T,k)|| <= L/J + eta.

A `ThetaMomentTable` collects these entries for every (k<K) and
constructs the exact V51 `MomentPacket`. Each contour side may use its
own (T,K), mesh, moment errors, region radius and node data.

V52's receiving endpoint is

    THETA_MOMENT_CONTOUR_AND_HARDY_SIGNS_GIVE_COMPLETE_WINDOW.

Given the moment tables, four side-specific holomorphic node packets,
a classical argument-principle HasSum identity, the numerical count
rounding enclosure, the robust Hardy sign-change packet and the
integer gap condition, it produces V42's `CompleteZeroWindow`.

## 4. Exact remaining hypotheses

The construction is now explicit, but the following quantities have
not been numerically supplied or proved:
1. Bounds (R,B,ho) covering every contour Cauchy disk and the
   corresponding theta exponential-tail region.
2. Lipschitz constants and certified values for every scaled theta
   moment density on its unit mesh.
3. Polynomial Xi value/derivative evaluations and their rigorous
   node errors; the final quotient rounding error.
4. A strictly positive boundary sample gap (mu) on every contour side.
5. The classical argument-principle HasSum identity for the same
   completed Xi and the chosen rectangle.
6. Certified Hardy-function endpoint signs and the Hardy-to-Xi
   zero/multiplicity correspondence.
7. A rounded contour count whose upper endpoint is below the number of
   disjoint sign-change intervals plus one.

The contour count and sign-change saturation give completeness of a
bounded zero window only after all seven items are provided. This finite
zero table still does not imply the cofinal simultaneous twin-prime
certificates from V41; the arithmetic two-point frontier remains separate.

## 5. New V51–V52 source files

- `MasterPackage/WeilThetaContourBridgeV51_uncompiled.lean`
- `MasterPackage/WeilThetaMomentQuadratureV52_uncompiled.lean`

V51 has 290 lines and V52 has 230 lines in the read-back versions.
Static inspection found no explicit `sorry`, `admit`, `axiom`, or
unfinished question-mark holes in these two files. No native compilation
was initiated or authorized in this batch.


## 6. V53 — derivative certificates for moment meshes

V53 removes the remaining unexplained Lipschitz field from an individual
V52 moment quadrature. A `MomentUnitDerivativeBound` supplies:
- a nonnegative constant (L);
- a derivative function on the unit interval;
- `HasDerivWithinAt` for the actual scaled theta moment integrand;
- the pointwise derivative norm bound (\|f'(u)\|\le L).

The native convex mean-value theorem then derives

    ||f(u)-f(v)|| <= L*|u-v|.

A `CertifiedMomentQuadrature` combines this derivative envelope with
finite node values and their absolute evaluation error. It automatically
constructs V52's `MomentEntry`, so the coefficient error is derived as

    ||c_k-thetaMoment(T,k)|| <= L_k/J_k + eta_k.

The four-edge V52 assembly can now be supplied from these derivative
certificates and its edge-specific Xi/derivative/quotient node packets.

V53 does NOT yet prove a uniform derivative envelope for the Jacobi-theta
moment density. Producing those derivative bounds and the node-value
intervals is still a numerical/analytic task; the important reduction is
that these are the precise remaining scalar quantities, rather than a
free two-point or contour Lipschitz assertion.

New file:
- `MasterPackage/WeilThetaMomentDerivativeV53_uncompiled.lean`

V53 has 142 lines in the read-back version. As with V51–V52, it remains
uncompiled source.


## 7. V54 — derivative of the theta prefactor from the native Fourier series

The native two-variable Jacobi-theta source supplies a Fréchet derivative
whose (n)-th summand is bounded by

    3*pi*|n|^2*exp(-pi*t*n^2)

on the vertical line (z=0,\ \tau=it). Its sum is dominated, uniformly
for (t\ge1), by the fixed finite constant

    A_theta = 3*pi * sum_{n in Z} |n|^2*exp(-pi*n^2).

V54 composes this Fréchet derivative with (t\mapsto(0,it)) and restricts
to the real parameter line. It proves

    ||d/dt thetaRemainder(t)|| <= A_theta.

Together with V50's `||thetaRemainder(t)|| <= 4 exp(-t)`, the quotient
rule for

    thetaPrefactor(t) = thetaRemainder(t)/(2t)

gives the uniform, deliberately conservative bound

    ||thetaPrefactor'(t)|| <= A_theta/2 + 2,    t >= 1.

This is a fixed summable-series constant, not an unexplained derivative
hypothesis. V54 does not yet replace the constant by a decimal or rational
upper enclosure; that optional tightening can be done independently.

New file:
- `MasterPackage/WeilThetaSeriesDerivativeV54_uncompiled.lean`

## 8. V55 — explicit logarithmic moment-density derivative

Write (L_T=\log(T)/2). The moment weight is

    w_k(t) = (log(t)/2)^k/k!.

The product rule, V54's prefactor derivative bound, and monotonicity on
(1\le t\le T) give

    ||d/dt momentDensity_k(t)||
      <= D_k(T)
      := ((A_theta/2+2)*L_T^k + k*L_T^(k-1))/k!.

For the affine unit-mesh integrand

    f_{T,k}(u) = (T-1)*momentDensity_k(1+(T-1)u),

the derivative bound is therefore

    ||f'_{T,k}(u)|| <= (T-1)^2 * D_k(T),   0<=u<=1.

V55 constructs V53's `MomentUnitDerivativeBound` directly from this
formula. Hence its mean-value theorem supplies the exact unit-interval
Lipschitz constant required by V52.

New file:
- `MasterPackage/WeilThetaMomentDensityV55_uncompiled.lean`

## 9. V56 — finite Gaussian moment nodes

The existing V51 Gaussian-moment module proves

    thetaRemainder(t) = 2*sum_{n>=0} exp(-pi*(n+1)^2*t)

and, for (t\ge1),

    0 <= gaussianSum(t)-finiteGaussian(N,t)
       <= 2*exp(-(N+1)^2).

It also proves the corresponding pointwise moment-density error. V56
uses that result to define every V52/V53 mesh-node value as an explicit
finite Gaussian sum. The node error is no longer an independent field:

    eta_{N,k,T}
      = (T-1)*2*exp(-(N+1)^2)*(log(T)/2)^k/k!.

Combining this with the V55 derivative constant produces the coefficient
enclosure

    ||c_k-thetaMoment(T,k)||
      <= (T-1)^2*D_k(T)/J + eta_{N,k,T}.

Thus the theta-moment side of the V51 contour packet can now be generated
using only the finite parameters (T,k,J,N) and the separate contour
node certificate. No abstract moment derivative or coefficient-error
oracle remains.

The finite Gaussian values are exact Lean expressions involving
`Real.exp`, not yet rational interval outputs from an external numerical
evaluator. A machine-readable interval implementation can later replace
or certify those exact node values. The contour Xi/derivative/quotient
samples, boundary margin, argument-principle identity, rounded count and
Hardy sign data also remain separate explicit inputs.

New file:
- `MasterPackage/WeilThetaGaussianMomentNodesV56_uncompiled.lean`

## 10. Current evidence boundary

V54–V56 are prepared source modules only. There has been no Lean/Lake
execution. The source-level reductions remove the free moment-density
derivative and free moment-node-error assumptions, but do not yet provide:
- rational interval evaluation for the finite Gaussian exponential terms;
- Xi polynomial and derivative evaluations on the four contour meshes;
- positive boundary margins and quotient-rounding enclosures;
- a numerical contour count below the next integer;
- the Hardy sign-change interval table and its analytic zero correspondence.

All V54–V56 modules retain the `_uncompiled` suffix.


## 11. V57 — rational intervals for finite Gaussian nodes

V57 replaces V56's exact `Real.exp` node expressions with rational
midpoints plus explicit interval certificates. For every finite mesh
node (j<J) and Gaussian summand index (n<N), the packet now requires
a rational interval that brackets the exact finite Gaussian moment-node
value. A common rational half-width (arepsilon_{N,k,J}) is attached
to the whole finite node table.

The interval midpoint error is proved from order alone. V56's analytic
Gaussian tail then gives the total mesh-node error

    eta_total = (T-1)*gaussianTailRadius(N)*momentWeight(k,T)
                + epsilon_{N,k,J}.

The coefficient enclosure becomes

    ||c_k-thetaMoment(T,k)||
      <= (T-1)^2*D_k(T)/J
         +(T-1)*2*exp(-(N+1)^2)*(log(T)/2)^k/k!
         +epsilon_{N,k,J}.

V56 also now records the elementary rational tail bound

    gaussianTailRadius(N)
      <= 2/(1+(N+1)^2),

from (e^x\ge1+x). Thus the analytic truncation term has a rational
polynomial majorant; the remaining interval radius is the finite
certificate supplied by the numeric evaluator.

New file:
- `MasterPackage/WeilThetaGaussianRationalNodesV57_uncompiled.lean`

The rational lower/upper endpoint inequalities are explicit proof fields.
V57 does not implement a floating-point or interval-arithmetic engine;
it specifies the exact certificate contract and proves how its width
propagates into the moment coefficient bound. The four contour edge
packets still require independent Xi, derivative and quotient node
certificates.


## 12. V58 — rational dyadic exponential enclosure

For a nonnegative rational (q), choose a dyadic scale (M=2^s\ge q)
and put (y=q/M\in[0,1]). The elementary exponential inequalities

    1-y <= exp(-y) <= 1/(1+y)

give the rational enclosure

    (1-q/2^s)^(2^s) <= exp(-q)
      <= (2^s/(2^s+q))^(2^s).

V58 packages this as a finite exact rational certificate. It then
propagates rational endpoint bounds through the decreasing map
(q\mapsto e^{-q}), which is precisely the direction needed for a
Gaussian factor.

New file:
- `MasterPackage/WeilThetaGaussianRationalExpV58_uncompiled.lean`

## 13. V59 — internally generated rational pi interval

Use the native Mathlib Leibniz series for (pi/4). Its even and odd
partial sums give

    4*S_(2p) <= pi <= 4*S_(2p+1),

with rational endpoints and exact gap

    4*S_(2p+1)-4*S_(2p) = 4/(4p+1).

The lower endpoint is strengthened by taking its maximum with 3.
Multiplying this interval by the rational square ((n+1)^2) and a
rational time node gives the exponent bracket required by V58. This
removes an externally supplied pi interval.

New file:
- `MasterPackage/WeilThetaGaussianPiRationalV59_uncompiled.lean`

## 14. V60 — rational logarithmic moment weights

For rational (t\ge1), put (z=(t-1)/(t+1)\in[0,1)). Then

    log(t)/2 = atanh(z)
      = sum_{i>=0} z^(2*i+1)/(2*i+1).

The native Mathlib logarithm estimates provide a rational lower partial
sum and a rational upper remainder:

    S_N(z) <= log(t)/2
      <= S_N(z) + z^(2*N+1)/(1-z^2).

Taking natural powers and dividing by (k!) produces rational endpoint
bounds for every positive moment weight ((\log(t)/2)^k/k!).

New file:
- `MasterPackage/WeilThetaGaussianLogRationalV60_uncompiled.lean`

## 15. V61 — nonnegative rational interval algebra and node assembly

V61 defines rational intervals for nonnegative reals and proves the
operations used by the moment density: addition, multiplication,
nonnegative scaling, positive rational division, natural powers and
finite sums.

It composes the prior certificates in their mathematical order:

    pi bracket
      -> Gaussian exponent bracket
      -> exp(-pi*(n+1)^2*t) bracket
      -> finite Gaussian sum bracket
      -> divide by rational t
      -> multiply by rational log-moment weight
      -> multiply by rational (T-1).

For rational (T\ge1) and the uniform mesh (u_j=j/J), each time node
(t_j=1+(T-1)u_j) is rational. V61 constructs V57's node intervals
from these rational operations and chooses the common table width as
the finite sum of the individual rational node widths. The half-width
condition is derived from that finite sum rather than supplied as an
independent error oracle.

New file:
- `MasterPackage/WeilThetaGaussianNodeIntervalArithmeticV61_uncompiled.lean`

## 16. V62 — all moments and contour-edge assembly

V62 lifts the V61 one-moment table constructor to every retained
moment (k<K). It returns V57's `GaussianThetaNodeIntervalTables`,
then converts it to the complete V52 `ThetaMomentTable`. Its
coefficient theorem carries the three independent contributions:

    (T-1)^2 * D_k(T) / J
      + Gaussian truncation error
      + rational node-table rounding radius.

An exact rational-height identity transports the generated table to a
registered contour edge. With the independent Xi/derivative/quotient
node packet supplied, it constructs the ordinary V52
`ThetaMomentEdgePacket`.

New file:
- `MasterPackage/WeilThetaGaussianAllMomentsV62_uncompiled.lean`

## 17. V63 — canonical dyadic scales

The dyadic scale witnesses can themselves be generated. For (q\in\mathbb
Q_{\ge0}), choose

    s(q) = natAbs(q.num).

Since (q\le natAbs(q.num)\) and (n\le2^n\), this guarantees
(q\le2^{s(q)}). V63 uses this rule for both endpoints of every
Gaussian exponent interval and removes all per-node scale-witness inputs
from the all-moment table constructor.

The resulting public constructor needs only the rational contour height,
Gaussian truncation, moment cutoff, mesh size, pi precision and log
precision. The scale is mathematically total but deliberately
conservative; a bit-length-optimized selector can replace it later
without changing the certificate interface.

New file:
- `MasterPackage/WeilThetaGaussianCanonicalScalesV63_uncompiled.lean`

## 18. Remaining analytic-to-rational bridge

The finite Gaussian values, (pi), logarithmic weights, dyadic
exponentials, node rounding intervals and all-moment table now have
rational construction paths. The derivative quadrature contribution
still uses V55's analytic constant

    D_k(T) = ((A_theta/2+2)*(log(T)/2)^k
               + k*(log(T)/2)^(k-1))/k!,
    A_theta = 3*pi*sum_{n in Z} n^2*exp(-pi*n^2).

To turn the entire coefficient budget into a rational numerical
certificate, the next analytical task is a certified rational upper
bound for (A_theta), with a finite initial sum and an explicit
summable tail. This is separate from the node evaluator and does not
invalidate the exact V54/V55 analytic derivative proof.

The other open obligations remain:
- Xi polynomial and derivative evaluations on the four contour meshes;
- positive boundary margins and quotient-rounding enclosures;
- certified contour count below the next integer;
- Hardy sign-change intervals and their analytic zero correspondence.

V58–V63 remain source candidates only. No Lean compilation, exact
rational interval evaluation run, contour certification, zero table or
RH conclusion is claimed.


## 19. V64 — rational bound for the theta Fourier derivative constant

V54's fixed Fourier derivative majorant is

    A_theta = 3*pi * sum_(n in Z) |n|^2*exp(-pi*n^2).

V64 uses V50's weighted exponential inequality

    x*exp(-x) <= 2*exp(-x/2)

at (x=\pi n^2). Since (pi>3), the positive modes satisfy

    n^2*exp(-pi*n^2) <= exp(-3*n/2) <= (1/2)^n.

Evenness pairs the positive and negative integer modes, while the
geometric series bounds their total by 4. With (pi<4), this proves

    A_theta <= 48,
    thetaPrefactorDerivativeBound <= 26.

The rational number 26 is therefore a certified replacement for V54's
previously unevaluated prefactor derivative majorant. This is a coarse
bound, chosen for a short exact proof rather than numerical sharpness.

New file:
- `MasterPackage/WeilThetaGaussianMajorantV64_uncompiled.lean`

## 20. V65 — wholly rational theta-moment coefficient error budget

V65 combines:
- V64's rational prefactor-derivative constant 26;
- V60's rational upper bound for each logarithmic moment weight;
- V56's rational polynomial Gaussian-tail majorant;
- V63's rational node-table rounding radius.

It constructs a rational density-derivative envelope

    D_k^rat(T,Nlog)
      = (26*U(T,Nlog)^k + k*U(T,Nlog)^(k-1))/k!,

where (U(T,Nlog)) is V60's rational upper endpoint for
(log(T)/2). It then proves that the coefficient error is bounded by
the rational quantity

    E(T,N,J,k)
      = (T-1)^2 * D_k^rat(T,Nlog) / J
        + (T-1) * 2/(1+(N+1)^2) * w_k^upper(T,Nlog)
        + epsilon_round(k,J).

The first, second and third terms bound the mesh derivative,
infinite Gaussian truncation, and finite rational-node rounding
respectively. The theorem
`AUTO_GAUSSIAN_COEFFICIENT_ERROR_RATIONAL` supplies the exact Lean
statement for each moment coefficient.

New file:
- `MasterPackage/WeilThetaGaussianRationalCoefficientBudgetV65_uncompiled.lean`

## 21. Updated evidence boundary

The theta-moment construction now has a rational source path from
scalar approximants through the full finite moment table and its
coefficient error budget:

    rational pi
      -> rational Gaussian exponents
      -> rational dyadic exponentials
      -> finite Gaussian sums
      -> rational logarithmic weights
      -> rational finite moment-density nodes
      -> generated V57 node interval tables
      -> all-moment V52 table
      -> rational coefficient uncertainty.

This does not certify the contour count. The following still require
separate construction:
- Xi polynomial and derivative evaluations on each of the four contour
  meshes;
- positive boundary margins and quotient-rounding enclosures;
- a contour count with error below the next integer;
- the Hardy sign-change interval table and its analytic zero
  correspondence.

V64–V65 are prepared source candidates. They have not been compiled or
numerically executed. No contour count, zero count, or RH conclusion is
claimed.


## 22. V66 — exact finite-polynomial contour nodes

Inspection of the V51 `EdgeNodePacket` contract exposed an important
simplification. Its three node functions are evaluations of the finite
theta polynomial approximant and its derivative, together with the
quotient sample formed from them. Once the moment table is fixed, these
are exact Lean expressions:

    xiValue(j)         = xiPolynomial(..., segment(j))
    derivativeValue(j) = deriv xiPolynomial (segment(j))
    integrandValue(j)  = (derivativeValue(j)/xiValue(j))*(b-a).

V66 defines the packet using these exact functions and sets

    eta0 = eta1 = etaRound = 0.

Thus the independent node-evaluation and quotient-rounding error
oracles are removed. The V49 Cauchy approximation and its derivative
bound still account for the difference between the finite polynomial
and the completed Xi. The only remaining numerical condition at each
mesh node is the positive sample gap needed to keep the polynomial
away from zero.

New file:
- `MasterPackage/WeilThetaExactPolynomialNodesV66_uncompiled.lean`

## 23. V67 — rational squared-modulus sample-gap certificates

V67 converts the remaining sample-gap inequalities into finite rational
certificates. At each node, a certificate records rational values for
the real and imaginary parts of the exact polynomial sample, together
with a positive rational lower modulus (m_j) and

    m_j^2 <= re_j^2 + im_j^2.

The proof derives (m_j\le|\xi_K(z_j)|) from the exact identity
(|z|^2=(\Re z)^2+(\Im z)^2). A common rational margin is accepted
only when it dominates the V51 global theta approximation and disk
variation allowance. The resulting finite table directly constructs
the V66 exact polynomial node packet, then the ordinary V51/V52 edge
packet.

New file:
- `MasterPackage/WeilThetaRationalPolynomialSampleGapV67_uncompiled.lean`

The rational real/imaginary readbacks are exact proof fields, not
floating-point approximations. For rational rectangle endpoints and
the rational moment table, they reduce to finite rational arithmetic.
The interval node construction is now separated from the sole remaining
positive-margin certificate table.

## 24. Remaining contour-level obligations

After V67, the full theta-moment and edge-node numerical chain is:

    rational moment intervals
      -> V65 rational coefficient budget
      -> finite xiPolynomial and derivative expressions
      -> exact rational real/imaginary sample readbacks
      -> positive rational squared-modulus margins
      -> V49 holomorphic edge packet.

Still required at the rectangle level:
- four compatible edge regions and their exact geometry;
- certified rational sample-gap tables on all four oriented edges;
- the resulting positive boundary margin;
- a rational enclosure for the contour integral/argument count;
- strict separation of that count from the next integer;
- the independent Hardy sign-change interval table and its analytic
  zero correspondence.

V66–V67 are prepared source candidates. They have not been compiled or
numerically executed. No zero count or RH conclusion is claimed.
