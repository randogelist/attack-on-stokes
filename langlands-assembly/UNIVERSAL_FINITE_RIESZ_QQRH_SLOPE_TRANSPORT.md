# Universal finite Riesz--QQRH slope transport

Classification: B-Tier mathematical derivation on the analytically realized
UniversalCompletedLFamily. This extends
UNIVERSAL_RIESZ_BERNSTEIN_CAYLEY_EQUIVALENCE.md (2bb68d374b09dbe2ed03863b810727648315f9db).
No additional research axiom, Lean build, provider-pin adoption, project-goal
change, or evidence promotion. The selected moving-boundary Riesz decay
target remains unchanged.

## 1. Retained actual arithmetic realization

Retain the entire order-at-most-one actual completions Xi_lambda, their
dual/reflection relation Xi_lambda(1-s)=epsilon_lambda Xi_dual(s), their
Dirichlet logarithmic derivatives and finite known pole corrections, and
exact identification of designated nontrivial zeros with completion zeros.
Use the same adaptive absolute-convergence anchor a=a_lambda>0 from the
preceding note. It is chosen without RH, and is regular:
Theta_lambda(a^2)!=0, where
  Theta_lambda(z^2)=Xi_lambda(1/2+z) Xi_lambda(1/2-z).
Its zero multiset consists of y_rho=(rho-1/2)^2, with appropriate
multiplicities; even pairing introduces no zero cancellation.

The earlier actual paired logarithmic-derivative germ is
  J(w)=a^2 Theta'(a^2(1-w))/Theta(a^2(1-w)),
  u_l=[w^l]J(w).
Use J_X(w) from the literal third-order Riesz cutoffs of the datum and
its dual, including their known completion-factor contributions, with
u_l^(X)=[w^l]J_X(w). The previous absolute-convergence argument gives
  sup_(|w|<=1/2)|J_X(w)-J(w)|<=C_lambda/X                 (1)
and holomorphy on a neighborhood of that compact disk. Constants may
depend on the actual datum and its anchor, not on X or the slope.
No RH or unproved coefficient-size conjecture is used in (1).

In what follows z is the new complex disk variable, not a centered zero.

## 2. Exact slope transport and literal finite coefficient formula

For 0<m<infinity set theta=theta_m=(2/pi) arctan(m), so 0<theta<1.
Also allow theta=1 as the full-right-half-plane limit, and theta=0 as
the constant-anchor limit when taking bounds. Put
  T(z)=(1+z)/(1-z),
  Psi_theta(z)=1-T(z)^(2 theta),
where the holomorphic principal logarithm of T(z) on the unit disk
defines the power. We have Psi_theta(0)=0.

The exact meromorphic slope response is
  H_theta(z) =
    (d/dz Theta(a^2 T(z)^(2 theta))) / Theta(a^2 T(z)^(2 theta))
    = -Psi_theta'(z) J(Psi_theta(z)).                    (2)
Here the derivative quotient is meant; no global branch of log Theta
is assumed. For theta>0 the map z -> a T(z)^theta is a conformal
bijection of the disk onto the centered right wedge of angle
theta*pi/2. Squaring is injective on that wedge. Therefore the poles
of (2) inside the disk are precisely the mapped zeros in the two-sided
QQRH wedge |Im rho|<m|Re rho-1/2|. The left wedge is included through
even pairing; zeros on the wedge boundary are not counted. Central
zeros remain outside the open wedge. All poles are genuine, since a
logarithmic derivative has a nonzero positive integer residue at each
zero, even if several original zeros give the same squared zero.

Let c_(theta,k)=[z^k]H_theta(z). For X_k=ceil(exp(4k)), form
  Q_(lambda,theta,k) =
    -sum_(l=0)^k u_l^(X_k) [z^k](Psi_theta' Psi_theta^l)
    =-sum_(l=0)^k u_l^(X_k) (k+1)/(l+1)
                            [z^(k+1)] Psi_theta^(l+1).   (3)
Only l<=k contributes because Psi_theta(0)=0. The coefficient identity
comes from differentiating Psi_theta^(l+1). Formula (3) is exactly
the kth coefficient of -Psi_theta' J_(X_k)(Psi_theta) as a germ at
zero. Its definition involves only finite arithmetic Riesz coefficients
and fixed elementary slope kernels, not zeros.

The finite Bernstein row B_(k,j)^(X_k) of the preceding note determines
those same moments:
  u_l^(X_k) = sum_(j=l)^k [choose(j,l)/choose(k,l)]
                                     B_(k,j)^(X_k).      (4)
Indeed
  q^l=sum_(j=l)^k [choose(j,l)/choose(k,l)]
                   choose(k,j) q^j (1-q)^(k-j).
This follows from choose(j,l)choose(k,j)
=choose(k,l)choose(k-l,j-l) and the binomial theorem.
Apply the polynomial functional sending q^d to u_d^(X_k).
No positivity or actual measure is needed for (4).

Thus a single finite Riesz/Bernstein row at the adaptive anchor
produces every slope's arithmetic coefficient of the selected order.
No evaluation of the prime expansion at an arbitrary smaller anchor
is required. Only the local germ composition is used in (3).

## 3. Uniform diagonal cutoff error

On |z|<=1/16 the logarithm series gives
  |log T(z)|<=2|z|/(1-|z|)<=2/15.
For every theta in [0,1],
  |2 theta log T(z)|<=4/15,
  |Psi_theta(z)|<=exp(4/15)-1<=4/11<1/2.
The middle bound follows from exp(x)<=1/(1-x) for 0<=x<1.
Moreover
  Psi_theta'(z)=-4 theta T(z)^(2 theta)/(1-z^2),
  |Psi_theta'(z)| <= 4*(15/11)*(256/255)<6.
By (1),
  sup_(theta in [0,1], |z|=1/16)
     | -Psi_theta' J_X(Psi_theta)-H_theta(z) |
      <=6 C_lambda/X.
Cauchy's estimate and X_k>=exp(4k) give
  |Q_(lambda,theta,k)-c_(theta,k)|
    <=6 C_lambda 16^k/X_k
    <=6 C_lambda (16 exp(-4))^k,                         (5)
uniformly over the entire slope interval, including the full
half-plane limit. The universal factor eta=16 exp(-4)<1.
This handles the joint cutoff and coefficient limit, rather than
assuming an exchange of two independent limits.

## 4. Fixed-slope exact pole radius

For a completion zero rho in the open two-sided wedge, let
  z_rho=rho-1/2,
  xi_rho=z_rho if Re z_rho>0, and -z_rho otherwise.
The chosen xi_rho has positive real part and
|arg xi_rho|<arctan(m). Then its image is
  p_(rho,theta) =
     [ (xi_rho/a)^(1/theta) - 1 ]
       / [ (xi_rho/a)^(1/theta) + 1 ].
It lies in the disk and is nonzero (the anchor is regular).
Define the capped closest pole radius
  d_(lambda,m)=inf({1} union
                 {|p_(rho,theta_m)| : rho in the open wedge}).
It is positive because the meromorphic response is holomorphic near
zero. Any infimum less than 1 is attained by a pole, since zeros
cannot accumulate in a compact subset of the disk. If there are no
wedge zeros it equals 1.

Cauchy--Hadamard applied to H_theta gives
  max(1, limsup_k |c_(theta,k)|^(1/k))=1/d_(lambda,m).
When d<1 this is the exact radius of convergence, by the genuine
pole. When d=1 the radius is at least 1, not necessarily exactly 1.
An additive error of order eta^k with eta<1 preserves every
capped root-growth rate >=1. Thus (5) proves the exact identity
  max(1, limsup_k |Q_(lambda,theta_m,k)|^(1/k))
      =1/d_(lambda,m).                                  (6)
In particular the literal project two-sided slope predicate
from GrandRHEquivalences.lean is equivalent to
  QQRH_lambda(m) iff limsup_k |Q_(lambda,theta_m,k)|^(1/k)<=1.
This is direct finite arithmetic QQRH, not merely a fixed-anchor
criterion detecting a restricted angular region.

## 5. All slopes simultaneously, with exact uniform growth

At theta=1, the disk maps to the entire centered right half-plane.
Define the capped nearest-pole distance
  d_lambda=inf({1} union
       {|(xi_rho-a)/(xi_rho+a)| : Re rho!=1/2, Xi_lambda(rho)=0}),
with xi_rho chosen as above. The full response H_1 is meromorphic
on the disk and holomorphic on |z|<d_lambda. Its interior poles
correspond to all off-critical zeros, regardless of which side
of the line they originally occupied. The analogue of (6)
holds for theta=1.

Define
  omega_theta(z)=(T(z)^theta-1)/(T(z)^theta+1).
This maps the disk to itself and fixes 0, including theta=0,1.
The chain rule gives the exact composition identity
  H_theta(z)=omega_theta'(z) H_1(omega_theta(z)).
By Schwarz's lemma |omega_theta(z)|<=|z|. On every |z|<=r<1
the derivatives omega_theta' are bounded uniformly in theta:
for instance apply Cauchy's estimate on the larger disk
|z|< (1+r)/2, where |omega_theta|<=1. For every 0<r<d_lambda,
H_1 is bounded on |z|<=r. Consequently
  sup_theta |c_(theta,k)|<=C_(lambda,r) r^(-k).
The same bound for Q with another constant follows from (5).
Conversely, for each fixed k the finite expression (3) depends
continuously on theta in [0,1]. Since theta_m tends to 1,
  sup_(m>0) |Q_(lambda,theta_m,k)| >= |Q_(lambda,1,k)|.
The same lower bound holds if m is restricted to positive integers
or any fixed cofinal sequence tending to infinity. Taking kth roots
and letting r tend up to d_lambda proves
  Gamma_C(lambda)
    :=max(1, limsup_k [sup_(m>0)|Q_(lambda,theta_m,k)|]^(1/k))
     =1/d_lambda.                                       (7)
This identity still holds for a cofinal sequence of slopes.
The limsup is over positive k. The capped convention handles
zero-free and even empty-zero completions without asserting a
spurious pole at the unit-circle boundary.

In particular, on the full actual analytic family realization,
  UNIVERSAL_RH_PLUS
  iff forall lambda, Gamma_C(lambda)=1
  iff forall lambda, forall b>1, exists C>=0,
                    forall m>0,k>=0, |Q_(lambda,theta_m,k)|<=C b^k
  iff forall lambda, forall 0<r<1,
            sum_(k>=0) r^(2k) sup_(m>0)|Q_(lambda,theta_m,k)|^2
              < infinity.
The last equivalence uses the elementary weighted-l2 root criterion:
a geometric bound with b<1/r gives summability, and summability
bounds each term, so the root limsup is <=1/r for every r<1.
This is uniform in slope for each datum; no uniformity across
different L-data or conductor is asserted.
It agrees with the project's Subexponential and weighted-l2
receiving architecture but is not an asserted native theorem
about the registered unsmoothed finitePrimeLaguerre sequence.

## 6. Exact Bernstein-to-Cayley growth transport

Recall the previous finite Bernstein variation rate (capped below):
  Gamma_B(lambda)=max(1,
          limsup_N (sum_j |B_(lambda,N,j)^(X_N)|)^(1/N)).
The earlier exact row-rate theorem and geometric error bound give
  Gamma_B(lambda)
    =max(1, sup_(Xi_lambda(rho)=0)
        (a^2+|rho-1/2|^2)/|a^2-(rho-1/2)^2|).
The empty supremum is taken as zero here. For a critical-line zero
the individual factor is 1. For an off-line zero with xi_rho
oriented into the right half-plane, put
  t_rho=|(xi_rho-a)/(xi_rho+a)| in (0,1).
A direct calculation gives
  (a^2+|rho-1/2|^2)/|a^2-(rho-1/2)^2|
     =(t_rho+t_rho^(-1))/2.
Since (t+t^(-1))/2 is decreasing for 0<t<=1, its supremum
is attained in the limiting closest-pole distance d_lambda,
including the capped case d_lambda=1. Equations (7) and the
Bernstein-rate identity therefore give the exact cross-inference
  Gamma_B = (Gamma_C + Gamma_C^(-1))/2,
  Gamma_C = Gamma_B + sqrt(Gamma_B^2-1).                   (8)
Both rates are finite for each fixed realization and regular
anchor. This holds regardless of RH. It quantifies exactly
how the arithmetic Bernstein cancellation growth transports
to worst-slope QQRH Taylor growth, rather than just giving an
equivalence of the thresholds equal to 1.

## 7. Endpoint selection and scope

Proposed endpoint:
  UNIVERSAL_FINITE_RIESZ_QQRH_SLOPE_TRANSPORT

The genuinely new parts of this construction are the finite
Bernstein-to-slope triangular transport, the simultaneous uniform
diagonal cutoff error, the fixed-slope exact closest-pole radius,
the all-slope uniform growth identity and the quantitative
Bernstein--Cayley rate relation. They use the actual previous
Riesz realization and its local absolute-convergence estimate.
They do not require Universal RH as an input to the arithmetic
definitions or to these equivalences.

The selected moving-boundary
UNIVERSAL_SHARP_CUTOFF_EXPONENTIAL_DECAY_R3 remains the target.
Equivalence with that separate rate retains its analytic contour,
exact pole correspondence and reverse Volterra obligations.
This note does not prove that the newly characterized growth
rates equal 1 for the actual universal family, nor that the
abstract UniversalCompletedLFamily already has all realizations.
No claim of native compilation or final certification is made.
