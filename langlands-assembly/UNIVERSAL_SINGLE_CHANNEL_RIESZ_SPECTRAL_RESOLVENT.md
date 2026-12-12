# Universal single-channel Riesz spectral resolvent

Classification: B-Tier mathematical derivation on the actual analytic
realization. Continue UNIVERSAL_FIXED_RATIO_RIESZ_SHELL_EQUIVALENCE.md
(d6b4b92f50e14246119767866d87b587d337e22b) and
UNIVERSAL_RIESZ_SPECTRAL_DEFECT_AND_TWO_CUTOFF_RESIDUE.md.
Retain the selected UNIVERSAL_SHARP_CUTOFF_EXPONENTIAL_DECAY_R3.
No new Lean axiom, compilation, proof certification, project-goal
change, provider-pin adoption, or evidence promotion.

## 1. Retained analytic realization and fixed arithmetic kernel

Retain the actual nonzero entire order-at-most-one completions Xi_lambda,
exact completion-zero identification, dual realization with
Xi_lambda(1-s)=epsilon_lambda Xi_dual(s), and the absolutely convergent
Dirichlet logarithmic derivative in a right half-plane. Write
  D_lambda(s)=-L'_lambda(s)/L_lambda(s)-sum_j r_j/(s-kappa_j),
  A_lambda(s)=B'_lambda(s)/B_lambda(s)-sum_j r_j/(s-kappa_j),
  Xi_lambda=B_lambda L_lambda,
so D_lambda=A_lambda-Xi'_lambda/Xi_lambda. Retain the prior finite
corrections, holomorphy of A_lambda on Re(s)>1/2, its meromorphic
simple-pole and gamma-type growth properties on bounded strips,
and the exact dual-family correspondence.

For x>=1 define the previous literal Riesz statistic and response:
  R_lambda(x)=sum_(n<=x) Lambda_lambda(n)(1-n/x)^3
              -sum_j r_j integral_1^x u^(kappa_j-1)(1-u/x)^3 du,
  K3(s)=6/[s(s+1)(s+2)(s+3)],
  D_lambda,X^(3)(s)=K3(s)^(-1) integral_1^X R_lambda(u)u^(-s-1)du.
The last expression is entire in s since K3^-1 is polynomial.
The earlier Mellin formula reads
  K3(s)D_lambda(s)=integral_1^infty R_lambda(u)u^(-s-1)du
in a sufficiently far-right half-plane.

Choose c=1/4 and L=log 2. The new single channel is
  W_lambda(x)=x^(-c) K3(1/2-c)
               [D_lambda,2x^(3)(1/2-c)-D_lambda,x^(3)(1/2-c)].
Only integer x=N>=2 is needed in the selected arithmetic definitions.
The chosen point s=1/4 is legal for these finite entire responses;
no convergence of the infinite prime series there is assumed.

Let r_lambda(y)=exp(-y/2) R_lambda(exp y), y>=0, and
w_lambda(y)=W_lambda(exp y). Direct substitution gives
  w_lambda(y)=integral_0^L exp(c v) r_lambda(y+v) dv.      (1)
Its exponential transfer function is the entire function
  H_c(z)=integral_0^L exp((c+z)v)dv
        =(2^(c+z)-1)/(c+z),
with the removable value L at z=-c. Its only zeros are
z=-c+2*pi*i*k/L, k a nonzero integer. In particular it has no
zeros on Re z>=0. For every real tau,
  (2^c-1)/sqrt(c^2+tau^2) <= |H_c(i tau)|
                           <= (2^c+1)/sqrt(c^2+tau^2).
Thus one fixed channel suffices even at frequencies for which the
previous unweighted h=2 and h=3 shells had blind or nearly blind spots.

For a completely explicit finite prime sum, define the single weight
  Omega(v)=integral_1^2 u^(-5/4) (max(0,1-v/u))^3 du, v>=0.
It is nonnegative, vanishes on [2,infty), and is computable by
elementary finite integration. Substituting x u for the integration
variable in the response difference and using finite Fubini gives
  W_lambda(x)=x^(-1/2) [
       sum_(n<=2x) Lambda_lambda(n) Omega(n/x)
       -sum_j r_j integral_1^(2x) v^(kappa_j-1) Omega(v/x)dv ].
The continuous terms are explicit known-factor corrections, not
unknown analytic response values.

For Re s>0, absolute Fubini and the beta integral give
  integral_0^infty Omega(v)v^(s-1)dv
    =K3(s) integral_1^2 u^(s-5/4)du
    =K3(s) H_c(s-1/2).
Thus the arithmetic Mellin multiplier is nonzero throughout
Re s>=1/2. This special weight changes the earlier fixed-ratio shell
weight; it is a separate equivalent criterion, not a change to the
frozen moving-boundary definition.

## 2. Exact meromorphic transfer, independent of RH

For each lambda retain
  Delta_lambda=sup_(Xi_lambda(rho)=0)|Re rho-1/2|,
with empty supremum zero. It is finite on the retained realization.
The previous contour argument gives, for every eps>0,
  |r_lambda(y)|+|r_dual(y)|=O_(lambda,eps)(exp((Delta+eps)y)).
Under RH for lambda these normalized signals are bounded, by the
absolutely summable Riesz residue formula. The same holds for the
dual. These earlier analytic estimates are B-Tier, not assumed
native results.

Write Dpair=D_lambda+D_dual, Wpair=W_lambda+W_dual,
rpair=r_lambda+r_dual, and similarly for w. All paired statements
below can also be used for an individual datum, with its own
rightmost pole bound. Pairing is essential for the absolute
horizontal defect, since it orients both sides to the right and
cannot cancel genuine zero poles there.

Define the continuous transform initially for Re z>Delta:
  L_cont,lambda(z)=integral_0^infty w_lambda(y) exp(-zy)dy.
Using (1), absolute Fubini and the Mellin identity gives, initially
in a sufficiently far-right half-plane,
  L_cont,lambda(z)=H_c(z) K3(1/2+z) D_lambda(1/2+z)-I_lambda(z),
where
  I_lambda(z)=integral_0^L exp((c+z)v)*
                     integral_0^v r_lambda(u)exp(-zu)du dv.
The finite triangle integral I_lambda is entire. Indeed the
integrand is entire in z with locally uniform bounds on its compact
domain. Hence this is an exact meromorphic continuation. For every
right-side zero rho=1/2+z0, Re z0>0, the pole is genuine:
  Res_(z=z0) L_cont,lambda(z)
      =-ord_rho Xi_lambda * H_c(z0) K3(rho).
At a critical-line point the same formula includes the explicit
known residue of A:
  Res_(z=i tau) L_cont,lambda(z)
      =H_c(i tau)K3(1/2+i tau)*
        [Res_(s=1/2+i tau) A_lambda(s)-ord_(1/2+i tau) Xi_lambda].
No RH hypothesis is used in this transfer identity. The multiplier
cannot cancel any pole in the closed right half-plane; at a
critical-line point there can still be the known A/zero residue
cancellation, which must be corrected when reconstructing
multiplicity. For the pair the right-side residues add negative
integer multiplicities and remain genuine.

## 3. Integer arithmetic Dirichlet transform

Define the actual single-channel arithmetic transform from finite sums:
  L_lambda(z)=sum_(n>=2) W_lambda(n)/n^(1+z),
initially absolutely convergent on Re z>Delta. The same definition
with Wpair gives Lpair.

There is an exact meromorphic relation to the continuous transform,
with a holomorphic sampling error. To prove it, note that r is
continuous, since the finite third-order Riesz statistic is
continuous. Changing variables in (1) gives
  w'(y)=exp(cL)r(y+L)-r(y)-c w(y).
Thus both w and w' are O(exp((Delta+eps)y)) for every eps>0.
For g_z(x)=w(log x)x^(-1-z), differentiation gives
  g_z'(x)=x^(-2-z)[w'(log x)-(1+z)w(log x)].
On a compact set of z with Re z>=sigma>Delta-1 choose
0<eps<sigma-(Delta-1). Then
  |g_z'(x)|<=C_K x^(Delta+eps-2-sigma).
The exponent is strictly below -1. Consequently the function
  E_lambda(z)=-integral_1^2 g_z(x)dx
              +sum_(n>=2)[g_z(n)-integral_n^(n+1)g_z(x)dx]
converges normally on compact subsets of Re z>Delta-1 and is
holomorphic there. Each summand is bounded by the supremum of
|g_z'| over [n,n+1]. On Re z>Delta the sum is exactly the
difference between the integer transform and continuous transform.

Therefore the exact integer pole formula is
  L_lambda(z)=H_c(z) K3(1/2+z) D_lambda(1/2+z)+G_lambda(z),
  G_lambda=E_lambda-I_lambda,
  G_lambda holomorphic for Re z>Delta_lambda-1.           (2)

The pair satisfies the identical formula with the paired data.
This is a meromorphic continuation of the literal integer
arithmetic Dirichlet series, not a claimed equality of divergent
series outside their absolute-convergence domain. In a realized
family with every nontrivial zero in 0<=Re rho<=1 one has
Delta<=1/2, so the complete closed-right-half-plane pole readout
is available directly from (2). For the more general retained
realization with only finite Delta, the guaranteed sampling-error
domain is Re z>Delta-1; it always includes a strip immediately
to the left of the rightmost spectral boundary. Do not silently
assume Delta<1 for an arbitrary abstract family.

## 4. Exact abscissa of holomorphy and arithmetic URH equivalence

Define the capped half-plane holomorphy abscissa
  sigma_hol^+(lambda)=inf {d>=0 :
         Lpair extends holomorphically to Re z>d}.
Define sigma_abs^+ by replacing holomorphic extension with
absolute convergence of the original paired Dirichlet series
throughout that half-plane. The original upper bound on Wpair
gives both abscissae <=Delta.

If Delta>0 and 0<=d<Delta, choose a completion zero of the datum
or its dual whose rightward centered real part is strictly larger
than max(d,0,Delta-1). Such a zero exists by the supremum
definition and dual reflection. In that region the sampling
error in (2) is holomorphic, H_c and K3 are nonzero and the paired
D has a genuine nonzero-residue pole. Hence Lpair cannot extend
holomorphically to Re z>d. Therefore, also in the Delta=0 case,
  sigma_hol^+(lambda)=sigma_abs^+(lambda)=Delta_lambda.   (3)
The cap at zero handles empty-zero completions and possible
further left holomorphy when all zeros are on the line.

In particular on the full actual analytic family realization,
  UNIVERSAL_RH_PLUS
  iff for every lambda Lpair is holomorphic on Re z>0
  iff for every lambda and eps>0,
         sum_(n>=2)|Wpair(n)| / n^(1+eps) < infinity.
The same statement using unpaired series and quantifying all
data holds when the family contains the corresponding duals.
Indeed the unpaired conditions then imply paired ones by the
triangle inequality, while URH directly bounds both unpaired
signals. These conditions involve one fixed weight and finite
prime sums at integer cutoffs. They do not mention the analytically
continued infinite response in their arithmetic definitions.

One may even replace absolute summability in the universal
condition by convergence of the complex series
sum Wpair(n)/n^(1+eps) for each real eps>0. The elementary
Dirichlet summation-by-parts theorem gives holomorphy of the
original Dirichlet series on Re z>0 from such convergence:
for each positive eps0, its convergent partial sums are bounded,
and the extra factor n^(-(z-eps0)) gives locally uniform
convergence for Re z>eps0. This optional condition is equivalent
under the retained realization.

## 5. Single-channel critical-line readout under RH

Use the unpaired signal for the individual datum, to preserve
its own multiplicities. Under RH for lambda the preceding
absolutely summable residue expansion is
  r_lambda(y)=sum_tau a_tau exp(i tau y)+O(exp(-eta y)),
  a_tau=K3(1/2+i tau)*
        [Res_(s=1/2+i tau)A_lambda(s)-ord_(1/2+i tau)Xi_lambda],
  sum_tau |a_tau|<infinity,
for some eta>0. Coefficients are grouped by distinct real
ordinates; absent terms are zero. Subcritical known poles and
the shifted contour contribute the exponential remainder.

By (1) we have
  w_lambda(y)=sum_tau b_tau exp(i tau y)+O(exp(-eta y)),
  b_tau=H_c(i tau) a_tau,
  sum_tau |b_tau|<infinity.
There is no b(y)->0 perturbation in this fixed-abscissa channel.
The transform is thus
  L_lambda(z)=sum_tau b_tau/(z-i tau)+J_lambda(z),         (4)
with J_lambda holomorphic on Re z> -min(eta,1). This follows
by integrating the exponentially small remainder and using
the holomorphic integer sampling error; the initial interval
is included in the holomorphic remainder if necessary.
The sum defines a meromorphic function off its discrete poles
by local normal convergence.

At each real tau the ordinary Abel residue limit is
  lim_(eps downarrow 0) eps L_lambda(eps+i tau)=b_tau.
Equivalently this follows from absolute summability and
|eps/(eps+i(tau-gamma))|<=1 in (4). The fixed-boundary prime
response is evaluated only at s=1/4 in W. The spectral height
tau appears solely in the later arithmetic Dirichlet transform.

The exact multiplicity is
  ord_(1/2+i tau) Xi_lambda
    = Res_(s=1/2+i tau) A_lambda(s)
      - lim_(eps downarrow 0) eps L_lambda(eps+i tau)
             /[K3(1/2+i tau)H_c(i tau)].
The product in the denominator has absolute value comparable to
(1+|tau|)^(-5), with constants depending only on the fixed kernel.
Hence its inverse grows at most polynomially, of degree five,
rather than relying on any Diophantine lower bound for two
oscillatory channels. This is a conditioning bound for the
spectral multiplier alone; no finite-data convergence rate
uniform in tau or uniform separation of zero ordinates is claimed.
Known completion-factor residues must be retained, including
at the central point.

## 6. Positive arithmetic spectral measure

Under RH for lambda, define locally finite positive measures
  d nu_(lambda,eps)(t)=(eps/pi)|L_lambda(eps+i t)|^2 dt.
This uses the convergent integer arithmetic transform, or
equivalently the limit of finite Dirichlet sums with eps fixed
first. We claim the vague spectral-measure identity
  nu_(lambda,eps) -> sum_tau |b_tau|^2 delta_tau
  as eps downarrow 0.                                  (5)

Proof: on a fixed compact test support, the holomorphic remainder
J_lambda in (4) is bounded as eps decreases to zero, so its
scaled L2 norm tends to zero. For each gamma,
  sqrt(eps/pi)/(eps+i(t-gamma))
has L2(R,dt) norm one. The absolutely summable coefficients b
therefore allow all frequency tails to be discarded with scaled
L2 error at most sum_tail |b_tau|, uniformly in eps. For a finite
set of distinct frequencies, the diagonal squared kernels are
the Poisson approximate identities and converge against any
continuous compactly supported test to its values at the centers.
The cross terms tend to zero: split the compact test support into
disjoint small neighborhoods of the finite centers and their
complement. Near one center each other scaled kernel has L2
norm tending to zero, while the first has bounded norm; off all
centers all scaled kernels tend uniformly to zero. Cauchy--Schwarz
then controls the integrals. Approximate the full sum by finite
sets using the uniform scaled L2 bound and
||f|F|^2-f|G|^2|_1 <= ||f||_infty ||F-G||_2 (||F||_2+||G||_2)
on the compact support. This proves (5).

The measure on the right is finite because b is absolutely
summable. Its atoms are the squares of the explicitly weighted
logarithmic-derivative residues. At frequencies where A is regular,
  |b_tau|^2=|K3(1/2+i tau)H_c(i tau)|^2
                                      * ord_(1/2+i tau)Xi_lambda^2.
Thus the positive spectral measure detects actual zero ordinates
with known polynomial weights. If A has a boundary pole, use
the known correction and complex residue limit from Section 5;
the squared modulus alone does not generally determine a
cancelled multiplicity. For the integer Dirichlet transform,
(5) is a local/vague measure limit; no assertion of global
integrability of its density over the full real frequency axis
is made. Also (5) uses RH and is not asserted unconditionally.

## 7. Connections to previous QQRH/HVR defect identities

Combining (3) with the previous sequential arithmetic-anchor limits,
  sigma_hol^+(lambda)=sigma_abs^+(lambda)=Delta_lambda
       =lim_(a->infty)(a/2)log Gamma_C(lambda;a),
  Delta_lambda^2
       =lim_(a->infty)(a^2/2)(Gamma_B(lambda;a)-1).
This is a direct identity between the abscissa of an arithmetic
Dirichlet resolvent and the earlier QQRH/Cayley and HVR/Bernstein
rates. No RH premise is needed in these identities on the common
realization, but proving they vanish for every actual datum is
still equivalent to URH.

Proposed endpoints:
  UNIVERSAL_RIESZ_SINGLE_CHANNEL_MELLIN_MULTIPLIER
    exact fixed weight and nonvanishing Mellin transfer.
  UNIVERSAL_RIESZ_INTEGER_POLE_TRANSPORT
    identity (2) with the explicit sampling holomorphy domain.
  UNIVERSAL_RIESZ_DIRICHLET_ABSCISSA_EQUIVALENCE
    exact horizontal spectral defect (3) and arithmetic summability.
  UNIVERSAL_RIESZ_SINGLE_CHANNEL_RESIDUE_READOUT
    pointwise zero multiplicities under RH with polynomial inverse.
  UNIVERSAL_RIESZ_POSITIVE_SPECTRAL_MEASURE
    vague positive spectral-measure identity (5) under RH.

The selected moving-boundary exponential-decay conjecture is not
changed. The new predicates are equivalent representations or
conditional consequences under the prior analytic realization;
none is established unconditionally for the actual universal
family. No native compilation or new axiom is claimed.

## 8. GGDMRH_URH_JUNCTION (directional family continuation)

The paper-level junction to the actual Gauss-directional family is indexed
in [GGDMRH_CONSTRUCTION_B-TIER.txt](../attack-on-zeta-odd/GGDMRH/GGDMRH_CONSTRUCTION_B-TIER.txt),
BX-32--37, revision 1.5. It retains this file's exact cubic Riesz kernel,
fixed c=1/4, ratio-2 channel, weight Omega(v), and integer Dirichlet
transform. Each directional signal is the finite Gauss-weighted sum of
the signals of the actual primitive Dirichlet inducers, with the exact
principal compensation. The elementary uniform bound on the primitive
aggregate coefficients gives a conductor-uniform sampling correction.

Under Dirichlet GRH the junction proves, on the same admissible prime
sequence, GGDMRH iff the resulting integer arithmetic spectral transforms
are locally uniformly bounded in Re z>0. A finite moving weighted
logarithmic Riesz energy supplies a stronger sufficient subpower test.
The selected odd-zeta energy bound remains open (WX-01 in the linked
construction dossier). The individual-object URH statements above do not
by themselves establish this additional family uniformity. This is a
cross-reference and paper derivation only; the selected original URH
conjecture and its analytic hypotheses remain unchanged.

### Finite arithmetic criterion for the same junction

[Revision 1.6 of the construction dossier](../attack-on-zeta-odd/GGDMRH/GGDMRH_CONSTRUCTION_B-TIER.txt)
continues the same conditional comparison in Section 15. BX-38 integrates
the squared modulus of a finite integer transform over a bounded
rectangle, keeping the cross terms between integers. BX-39 proves an
exact criterion on any admissible sequence, including arbitrarily large
gaps. The growth scale is the smaller of two adjacent conductors.
BX-40 uses the even values of the odd-zeta polynomial to control the
rounding boundaries and obtains the two-way integer test (J8).

BX-41 computes the first two terms of the all-numerator mean of the
earlier diagonal energy. BX-42 proves cancellation for the prescribed
numerators on a range of Mangoldt indices and bounds the full Riesz
signal around the scale R^(2/d) in a dyadic prime average.
BX-43 gives a separate single-scale criterion for irrationality.
The last two arithmetic estimates use no RH hypothesis. The comparison
to GGDMRH still uses Dirichlet GRH. The estimate in (J8) remains open
at the prescribed odd-zeta phases. This adds no assumption to URH.

### From selected URH to the odd-zeta specialisation

[Revision 1.7, Section 17](../attack-on-zeta-odd/GGDMRH/GGDMRH_CONSTRUCTION_B-TIER.txt)
uses the existing Dirichlet tag of the selected universal family.
Its URH premise supplies primitive Dirichlet GRH. At each fixed slice,
BX-47 makes GGDMRH equivalent under this premise to a bound on the
number of distinct zeros of (U4) in compact subsets of Re s > 1/2.
For an admissible sequence with at least doubling conductors the
required count is o(log q) at the smaller conductor of each pair.
The existence of a suitable sequence is open.

BX-48 rules out a direct identification of the weighted logarithmic
derivative with a single meromorphic logarithmic derivative. BX-49
gives a separate shrinking-disk zero criterion for irrationality of
zeta(7). BX-50 connects the same single entire function to full
GGDMRH on sequences with bounded ratios of consecutive logarithms.
The auxiliary entire functions have no established zero cover by
the selected family. The URH premise and its family remain unchanged.
