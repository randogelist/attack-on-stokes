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
