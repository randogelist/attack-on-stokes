# Universal Riesz spectral defect and two-cutoff residue readout

Classification: B-Tier mathematical derivation on the actual analytic
realization. This extends UNIVERSAL_FINITE_RIESZ_QQRH_SLOPE_TRANSPORT.md
(e798e1dcf105acbd6893edb0334a70d9c9aa5e8f) and the preceding
UNIVERSAL_RIESZ_BERNSTEIN_CAYLEY_EQUIVALENCE.md. The selected
UNIVERSAL_SHARP_CUTOFF_EXPONENTIAL_DECAY_R3 target is unchanged.
No Lean build, research axiom declaration, workflow adoption, or evidence
promotion is made here.

## 1. Analytic hypotheses and retained arithmetic normalization

Retain the actual nonzero entire order-at-most-one completions Xi_lambda,
exact zero identification, dual arithmetic realization with
Xi_lambda(1-s)=epsilon_lambda Xi_dual(s), and the absolutely convergent
Dirichlet series of -L'_lambda/L_lambda in a right half-plane.
Write Xi_lambda=B_lambda L_lambda, and retain the same finite known
corrections:
  D_lambda(s)=-L'_lambda(s)/L_lambda(s)-sum_j r_j/(s-kappa_j);
  A_lambda(s)=B'_lambda(s)/B_lambda(s)-sum_j r_j/(s-kappa_j).
Thus D_lambda=A_lambda-Xi'_lambda/Xi_lambda.
Require the corrections to remove all completion-factor poles of
A_lambda in Re(s)>1/2; no actual completion-zero pole is removed there.
This explicit condition is necessary for the pole detector.

For the results below, assume the standard completion-factor
infrastructure: B_lambda consists of exponential conductor factors,
a finite product of gamma factors with positive real scaling of s
and fixed shifts, and rational/polynomial factors, permitting signed
integer exponents. Equivalently it suffices to have the following
analytic properties of A_lambda on every bounded real-part strip:
meromorphic continuation with only finitely many simple poles in the
strip, growth O(log(2+|Im s|)) at large height uniformly on the strip,
and no poles in Re(s)>1/2. The gamma-factor growth follows from the
classical digamma expansion:
  https://dlmf.nist.gov/5.11.E2 .
These hypotheses concern the realized data; they are not fields
proved for the bare abstract UniversalCompletedLFamily.

The existing Riesz normalization is
  R_lambda(x)=sum_(n<=x) Lambda_lambda(n)(1-n/x)^3
              -sum_j r_j integral_1^x u^(kappa_j-1)(1-u/x)^3 du,
  K3(s)=6/[s(s+1)(s+2)(s+3)],
  D_lambda,X^(3)(s)=K3(s)^(-1) integral_1^X R_lambda(u)u^(-s-1)du.
The last expression defines an entire function of s, since K3^-1
is a polynomial. Moving cutoffs X are real, X>1. The finite Taylor/
Bernstein diagonal cutoffs remain the integers X_k=ceil(exp(4k)).
The quantitative Volterra reverse proof below uses the moving real
cutoff version; an integer-only moving-cutoff version would require
an additional sampling/interpolation argument.

In the initial absolute-convergence half-plane,
  K3(s) D_lambda(s)=integral_1^infty R_lambda(u)u^(-s-1)du.
The beta integral is int_0^1 v^(s-1)(1-v)^3 dv=K3(s).
By Mellin inversion (or the elementary smoothed Perron formula),
on a sufficiently far-right line c,
  R_lambda(x)=(1/(2*pi*i)) integral_(c) K3(s) D_lambda(s)x^s ds.
Both the series terms and the continuous correction terms can be
inverted by absolute Fubini, using K3(c+it)=O((1+|t|)^(-4)).
For the basic smoothed Perron argument see
  https://openmaths.org/courses/NT-ZETA/NT-ZETA-09.html .
The order-three formula follows from the same beta kernel.
Hadamard and Jensen ingredients:
  https://openmaths.org/courses/AG-LTF/support/NT-ZETA--NT-ZETA-05.html .

## 2. Exact horizontal spectral defect, without RH

Let
  Delta_lambda = sup_(Xi_lambda(rho)=0) |Re(rho)-1/2|,
with empty supremum zero. The actual Dirichlet series and sufficiently
far-right regularity of B imply zero-freeness of Xi sufficiently
far right; dual reflection gives the corresponding left bound.
Thus Delta_lambda is finite. Put beta=1/2+Delta_lambda.
Use the paired functions
  Rpair=R_lambda+R_dual,
  Dpair=D_lambda+D_dual,
  Dpair_X=D_lambda,X^(3)+D_dual,X^(3).
The rightmost zero real-part bound of the pair, capped below at
1/2, is exactly beta. Every right-half-plane pole of Dpair is an
actual completion-zero pole with negative nonzero integer residue.
Common zeros add multiplicities; there is no cancellation between
the two log derivatives, since Apair is holomorphic there.

Hadamard genus-one factorization and Jensen give, for each fixed
0<eta<1/4, the zero count N_F(T)=O_eta((1+T)^(1+eta)) for each
order-at-most-one completion F. Logarithmic differentiation gives
  F'/F(s)=b+m/s+sum_(rho!=0)(1/(s-rho)+1/rho).
The formula is used off the zeros. On bounded real-part strips at
horizontal distance at least delta>0 to all zeros, split at
|rho|=2(1+|s|). The nearby terms are bounded using delta^-1
and the zero count (nonzero rho are bounded away from 0); the
far terms are bounded by O(|s| sum_(|rho|>2(1+|s|)) |rho|^-2).
Dyadic summation gives the latter O_eta((1+|s|)^eta).
Consequently on beta+epsilon<=Re s<=c,
  Dpair(s)=O_(lambda,epsilon,eta,c)((1+|Im s|)^(1+eta)).
The known factor A has the stated smaller growth. Shift the
smoothed Perron contour to beta+epsilon, choosing c far enough
right. No poles are crossed; K3 decays to fourth order and
the horizontal integrals vanish. For every epsilon>0,
  Rpair(x)=O_(lambda,epsilon)(x^(beta+epsilon)).          (1)
The analogous bound holds for each member separately using its
rightmost real-part bound.

Write b_X=1/sqrt(log X), s_X=1/2+b_X, and define the actual finite
arithmetic quantities
  F(X)=K3(s_X) Dpair_X(s_X),
  G(X)=integral_1^X Rpair(u)u^(-3/2)du.
Since G is continuously differentiable for x>1 (the Riesz
statistic is continuous), integration by parts gives exactly
  F(X)=X^(-b_X)G(X)+b_X integral_1^X G(u)u^(-1-b_X)du.   (2)
By (1),
  |F(X)|<=C_epsilon integral_1^X u^(Delta+epsilon-1-b_X)du
         <=C'_epsilon X^(Delta+epsilon).
Hence ell=limsup_X log(1+|F(X)|)/log X <=Delta.

For the converse, choose any d>ell (thus d>0) and p with
ell<p<d. Then |F(X)|<=C X^p for all sufficiently large real X.
Multiply (2) by X^(b_X-d) and put
  H(X)=sup_(1<=u<=X) |G(u)|/u^d.
For sufficiently large X, b_X<d-p and b_X/(d-b_X)<=1/2.
Taking absolute values in (2) gives
  |G(X)|/X^d
    <= X^(b_X-d)|F(X)|
       + H(X) b_X/(d-b_X) (1-X^(b_X-d))
    <= C+H(X)/2.
For X>=X0, take the supremum over u<=X, retaining the finite
initial H(X0). Thus H(X)<=max(H(X0),2C), and G=O(X^d).
Now
  (s-1/2)/K3(s) * integral_1^infty G(u)u^(-s-1/2)du
is holomorphic in Re(s)>1/2+d. On the common far-right
half-plane it equals Dpair by integration by parts; hence
it is its holomorphic continuation. No genuine right-half-plane
zero pole can be present in Re(s)>1/2+d. Since every d>ell
is allowed, Delta<=ell.

K3(s_X) remains bounded above and bounded away from zero as
X->infty. We have the exact identity
  Delta_lambda =
    limsup_(X->infty) log(1+|Dpair_X(1/2+b_X)|)/log X.    (3)
This also applies to the paired error Dpair_X(s_X)-Dpair(s_X):
for all sufficiently large X, Dpair is meromorphic near the
central point with at most a simple pole, and Dpair(s_X)=O(1/b_X).
There are no other real poles arbitrarily near the central point.
Adding or subtracting this subpolynomial quantity does not alter
the nonnegative logarithmic growth exponent. No uniform-in-t
error bound is asserted when RH fails: moving vertical segments
could encounter genuine poles.

Thus on the actual realized universal family, URH is equivalent
to zero growth exponent (3) for every datum; no RH premise occurs
inside this finite arithmetic growth condition. The use of a
dual pair is important for measuring absolute horizontal defect
rather than merely the rightmost zero of one unreflected object.

## 3. Exact relation with the earlier QQRH/HVR growth rates

For each sufficiently large fixed arithmetic anchor a, retain
Gamma_C(lambda;a) and Gamma_B(lambda;a) from the preceding slope
transport. For each fixed a the previous finite diagonal cutoff
error estimates apply, with a-dependent constants. Write
  rho-1/2=x+i gamma, d_rho=|x|.
Then the exact nearest-pole formula gives
  Gamma_C(lambda;a)=max(1,sup_rho
      sqrt(((a+d_rho)^2+gamma^2)/((a-d_rho)^2+gamma^2))).
For a>Delta, each ratio is bounded by (a+d_rho)/(a-d_rho)
and hence by (a+Delta)/(a-Delta). Therefore
  limsup_(a->infty) (a/2) log Gamma_C(lambda;a)<=Delta.
For each fixed rho, the logarithm of its ratio equals
  (1/2) log(((a+d_rho)^2+gamma^2)/((a-d_rho)^2+gamma^2)),
whose product with a/2 tends to d_rho. Taking the supremum
of these lower bounds gives the reverse inequality. Hence
  Delta_lambda=lim_(a->infty) (a/2) log Gamma_C(lambda;a).
Because Gamma_B=(Gamma_C+Gamma_C^(-1))/2=cosh(log Gamma_C),
  Delta_lambda^2 =
    lim_(a->infty) (a^2/2)(Gamma_B(lambda;a)-1).           (4)
The formulas include the no-zero and all-critical-line cases.
These are sequential limits: k/N tends to infinity at each
fixed a before a tends to infinity. No joint uniform estimate
in a is asserted.

Combining (3) and (4) gives an exact non-RH-dependent quantitative
transport between the moving-boundary prime response, the QQRH
Taylor rate, and the HVR Bernstein rate.

## 4. Sharper forward decay under RH: a summable residue expansion

Assume RH for the particular datum. In addition to the prior
conditions on A, choose a fixed sigma_- in (0,1/2) avoiding the
finitely many real parts of its poles in this strip. All
completion zeros are on Re(s)=1/2, and all A-poles in
sigma_-<Re(s)<=c have real part <=1/2. Thus on the line sigma_-
the log derivative has the same polynomial bound as in Section 2,
now by separation from the line of zeros and the known factor
poles. K3 has no pole in the strip sigma_-<=Re(s)<=c.

We justify shifting the contour across the infinite critical-line
zero set. Fix 0<eta<1/4. The zero-count bound O(T^(1+eta)) permits
choosing positive heights in [T,2T] and negative heights in
[-2T,-T], separated from the ordinates of all zeros of the
completion by at least T^(-2eta). Indeed the excluded intervals
have total length O(T^(1-eta)), less than T for large T.
At either such horizontal edge the same Hadamard split gives
  D_lambda(s)=O_eta(T^(1+3eta))
uniformly across the fixed real-part strip. The finitely many
A-poles are irrelevant at large height. Multiplication by
K3(s)=O(T^-4) makes the horizontal integrals vanish for each
fixed x. The simple poles crossed are those of D_lambda, with
residues r(p)=Res_(s=p) D_lambda(s). If a completion zero
coincides with a known A-pole their residues are combined;
a fully cancelled pole is omitted or assigned residue zero.

The residue coefficients
  c(p)=K3(p) r(p)
are absolutely summable in the shifted strip: on dyadic shells
the sum of multiplicities is O(T^(1+eta)), while K3=O(T^-4).
Known factor contributions are finite. The new vertical line
integral is O_lambda(x^sigma_-), with its constant independent
of x. Thus the exact smoothed explicit formula is
  R_lambda(x)=sum_(p in strip) c(p) x^p
                        + O_lambda(x^sigma_-),          (5)
where the sum converges absolutely for every x>=1 and
Re p<=1/2. In particular
  R_lambda(x)=O_lambda(sqrt(x)).
By Mellin continuation the integral for K3 D_lambda is valid
throughout Re(s)>1/2. For every T>0, uniformly |t|<=T,
  D_lambda(s_X(t))-D_lambda,X^(3)(s_X(t))
    =K3(s_X(t))^-1 integral_X^infty R_lambda(u)u^(-s_X(t)-1)du
    =O_(lambda,T)(X^(-b_X)/b_X)
    =O_(lambda,T)((log X)^(1/2) exp(-sqrt(log X))).        (6)
This improves the previous 3/2 and selected 5/2 log powers
for the third-order Riesz statistic under the stated standard
completion-factor realization. It is not a bound for the
unsmoothed prime cutoff.

## 5. Pointwise arithmetic multiplicity from two finite cutoffs

Fix any real t. Put s0=1/2+it and s=s_X(t)=s0+b_X.
Insert (5) into the Mellin tail integral. Absolute convergence
permits summing the integrated residues:
  D_lambda(s)-D_lambda,X^(3)(s)
    = K3(s)^(-1) sum_p c(p) X^(p-s)/(s-p)
                        + O_(lambda,t)(X^(sigma_--Re s)).
The last bound uses Re s-sigma_->=1/2-sigma_->0 and boundedness
of K3(s)^-1 on the fixed compact moving segment.

Multiply by b_X X^b_X. For the term p=s0, if present, the result
is r(s0) K3(s0)/K3(s), which tends to r(s0).
Every other term tends to zero: |X^(p-s0)|<=1 and
b_X/|s-p|<=1, with b_X/|s-p|->0 for p!=s0. The coefficient
series is absolutely summable, so dominated convergence
gives
  lim_X b_X X^b_X [D_lambda(s_X(t))-D_lambda,X^(3)(s_X(t))]
       = Res_(s=s0) D_lambda(s),                         (7)
where the residue is 0 at a regular point.
No uniform convergence in t is claimed; the limiting multiplicity
profile is generally discontinuous.

Now remove the infinite logarithmic derivative from (7). Evaluate
both finite cutoffs at the SAME s_X(t), not at the moving
abscissa corresponding to X^2. The tail after X^2 is bounded
using R=O(sqrt u):
  b_X X^b_X |D_lambda(s)-D_lambda,X^2^(3)(s)|
       <<_(lambda,t) (X/X^2)^b_X
       = exp(-sqrt(log X))->0.
Therefore the actual two-cutoff identity under RH is
  lim_X b_X X^b_X [
      D_lambda,X^2^(3)(s_X(t))-D_lambda,X^(3)(s_X(t))]
       = Res_(s=s0) D_lambda(s)
       = Res_(s=s0) A_lambda(s)-ord_(s0) Xi_lambda.      (8)
The right-side known-factor residue is explicitly calculable.
If A is regular at s0 it is zero, so the negative of the finite
arithmetic limit is precisely the actual zero multiplicity.
Otherwise subtract the limit from the known residue of A.
This is a pointwise finite-arithmetic Riesz multiplicity readout,
rather than only the original AHVRPNT fixed-compact-test
weak zero-measure convergence. It uses RH in the forward proof;
no standalone converse from (8) alone is asserted.

## 6. Proposed endpoints and relation to the selected conjecture

  UNIVERSAL_RIESZ_HORIZONTAL_SPECTRAL_DEFECT
    exact growth identity (3), with no RH premise.
  UNIVERSAL_RIESZ_QQRH_HVR_DEFECT_TRANSPORT
    the equalities (3)--(4) on the actual realization.
  UNIVERSAL_RIESZ_HALF_LOG_EXPONENTIAL_DECAY
    the strengthened forward rate (6) under URH.
  UNIVERSAL_RIESZ_TWO_CUTOFF_MULTIPLICITY_READOUT
    identity (8) under URH, including the known-factor correction.

On the specified analytic realization the previously selected
USCED_R3 (log power 5/2) is equivalent to URH: the sharper forward
bound gives USCED_R3, and its t=0 instance for every datum and
its dual gives paired subpolynomial response in (3).
The same equivalence holds if one replaces the log power by
1/2, with the same exponential factor. Neither version is
established for an abstract universal family lacking the actual
analytic realization. These are B-Tier derivations only.

No source or binary was verified in Lean, no previous certified
endpoint was altered, and no new axiom or CI submission is made.
