# O2 — compact-time signed normal form with an energy-paid remainder

Status: on-paper identities, all-dimensional uniform error estimates,
and a sharpened d=5 receiver. The quartic depletion premise remains
OPEN. No universal periodic admission or native verification is claimed.

This develops O2_SIGNED_TRIAD_MEMORY.md and
O2_QUARTIC_NORMAL_FORM_OBSTRUCTION.md. The mathematical objects are
the actual original native periodic LH path and its Fourier modes.
All rearrangements of the quartic source below specify their order
of summation; no unrestricted quartic Fubini assertion is made.

Fix d>=5, q=d-4, nu>0, an admissible datum a and one native path u.
Let I=[S,S+1], S>=1, and let kappa bound ||u(t)||_2² for
t in [S-1,S+1]. Uniform exponential kinetic depletion makes such a
kappa arbitrarily small at late S, uniformly in the native path
family. Also

    int_I g(t) dt <= kappa/(2nu),       g=||grad u||_2².       (0)

Indeed choose a good later-energy starting time in [S-1,S] and
apply the actual energy inequality at S+1. No good-time selection
of S itself is required.

## 1. Compact time test and actual kinetic defect

Write e(t)=||u(t)||_2². The native later-energy inequality states
that, for a.e. s>=0 and every t>=s,

    h(t)<=h(s),   h(t)=e(t)+2nu int_0^t g(r) dr.

Both terms in h are locally integrable. For any nonnegative
C^1 compactly supported time test w in (0,infinity), and tau>0,
h(t+tau)<=h(t) for a.e. t in the support of w. Multiply by w,
integrate, divide by tau, and change variables. Letting tau tend
to zero gives

    -int w' h <= 0.

The limit is justified by locally integrable h and the bounded
compactly supported difference quotients of w. The absolutely
continuous primitive of g can be integrated by parts. Hence

    A_w = int w' e - 2nu int w g >= 0.                    (1)

This is the actual compact-time kinetic defect, not the
one-ended defect kineticDefect(q,S,p) defined in the previous
receiver. The new choice is made to eliminate both boundary
corrections. No pointwise energy equality is assumed.

Choose an integer b>=2 and, on I, put

    w(t) = [4(t-S)(S+1-t)]^b,

extended by zero outside I. It is nonnegative, at most one, and
C^(b-1) on the real axis. On the central half-window
I_mid=(S+1/4,S+3/4), w>=(3/4)^b. Its derivatives through order
b-1 vanish at both endpoints. Since S>=1, (1) applies.

## 2. Defect-preserving cap balance with no endpoint traces

For R>=1 define m_R(k)=min(rho_k^q,R^q), and put

    E_R=sum_k m_R(k) A_k²,
    D_R=sum_k m_R(k) rho_k² A_k²,
    V_R=int_I w D_R,

where A_k=|u_hat(k)|. The cap gradient sum is finite at a.e.
gradient time and integrable on I for fixed R. Define
ell_R(k)=R^q-m_R(k), which has finite spectral support.

For a nonzero triad x=(k,j), l=k-j, set

    c_R(x)=(m_R(k)-m_R(l))/2,
    W_R=sum_x c_R(x) T_x.

The native signed pairing identifies W_R with the negative
finite-complement modal work using ell_R. The sum is absolutely
convergent at each fixed R and time; its absolute sum is bounded
on I by the finite-row kinetic estimate from
O2_SIGNED_TRIAD_MEMORY.md.

Multiply the finite-complement energy identity by w, integrate
by parts with zero boundary values, and subtract it from R^q
times (1) in its defining equality. The result is exact:

    2nu V_R + R^q A_w = int_I w' E_R + int_I w W_R.      (2)

The zero mode contributes nothing. There is no terminal E_R term.

If 2(b-1)>=q, the time rate is absorbed pointwise in frequency:

    w' m_R(k) <= nu w rho_k² m_R(k) + C_(b,q,nu).       (3)

To prove this, set x=t-S in [0,1]. When w'-nu*w*rho²<=0
there is nothing to prove. Otherwise w'>0, x<1/2, and

    w'/w = b(1-2x)/(x(1-x)) <= b/x.

Hence x < b/(nu*rho²) for rho>0. Also w'<=b*4^b*x^(b-1).
Use m_R<=rho^q and split at rho=1. For rho>=1,

    (w'-nu*w*rho²) m_R
        <= b*4^b*(b/nu)^(b-1)*rho^(q-2(b-1))
        <= b*4^b*(b/nu)^(b-1).

For rho<1 use the bound b*4^b. One may therefore take
C_(b,q,nu)=b*4^b*max(1,(b/nu)^(b-1)).

Multiply (3) by A_k², sum using actual Parseval, and integrate
over the unit window. Equation (2) gives

    nu V_R + R^q A_w <= C_(b,q,nu) kappa + int_I w W_R. (4)

## 3. Exact higher-order time normal form

Let x=(k,j) be a triad with three nonzero slots k,j,l=k-j.
Set Lambda_x=rho_k²+rho_j²+rho_l² and a_x=nu Lambda_x>0.
The actual fixed-triad evolution is

    T_x'+a_x T_x=Q_x,

with all three projected replacement terms in Q_x, as constructed
in O2PeriodicTriadEvolution and described on paper in the previous
notes. At each fixed triad T_x is absolutely continuous on I
and Q_x is integrable there.

Choose an integer p>=1 and b>=p+1. Applying integration by
parts successively with w,w',...,w^(p-1) gives

    int_I w T_x
       = sum_(r=0)^(p-1) a_x^(-r-1) int_I w^(r) Q_x
         + a_x^(-p) int_I w^(p) T_x.                    (5)

All boundary terms vanish. This is an exact finite-triad
identity, not an asymptotic expansion. It uses no differentiation
of Q_x and no higher PDE time-regularity assumption.

For a finite set of triads, multiply by c_R and sum.
The following sections establish the legitimate infinite limit.

## 4. All-dimensional unconditional bound for the cubic remainder

Let M_x=max(rho_k,rho_j,rho_l), lambda_m=2^m, and partition
triads by lambda_m<=M_x<2 lambda_m, m>=0. Every nonzero
lattice radius is >=1. At each physical slice,

    |c_R T_x| <= M_x^(q+1) A_j A_l A_k,
    a_x >= nu lambda_m².

For a fixed j, sum A_l A_k over k using Cauchy-Schwarz and
the bijective shift l=k-j. This costs at most e(t).
The smallest requirement here is only kinetic Parseval.
The finite lattice count # {rho<2 lambda_m} <= (5 lambda_m)^d
gives

    sum_(rho_j<2 lambda_m) A_j
         <= 5^(d/2) lambda_m^(d/2) sqrt(e(t)).

Consequently any finite subset of this triad block obeys

    sum |c_R T_x|/a_x^p
        <= 2^(q+1) 5^(d/2) nu^(-p)
             lambda_m^(q+1+d/2-2p) e(t)^(3/2).          (6)

Choose p such that 2p>q+1+d/2, for example
p=floor((q+1+d/2)/2)+1. The geometric sum converges uniformly
in R. In particular with

    C_p = 2^(q+1) 5^(d/2) nu^(-p)
              / (1-2^(q+1+d/2-2p)),

the cubic series is absolutely convergent at every time and

    sum_x |c_R T_x|/a_x^p <= C_p e(t)^(3/2).

The sum of its weighted time integrals therefore satisfies

    |Rem_R| = |sum_x c_R a_x^(-p) int_I w^(p) T_x|
             <= C_p ||w^(p)||_infinity kappa^(3/2).      (7)

This is independent of every cap radius and every path with the
same late kinetic bound. It holds without an H^1 readout at the
observation time or a critical Sobolev norm.

A lower-order choice is possible by paying two largest slots
from ordinary gradient energy instead of kinetic energy.
At a good gradient time the two largest actual radii are
>=lambda_m/2. For their amplitudes x1,x2,

    x1*x2 <= (2/lambda_m²)
              (rho_1²*x1²+rho_2²*x2²).

Fix the smallest slot, sum over the free high slot by injective
shifts, then sum the small amplitude by the same lattice count.
There are at most three choices of smallest slot. With
g_m=sum_(h in S_m) rho_h² A_h², g_(-1)=0, this gives

    sum_(block m) |c_R T_x|/a_x^p
        <= C_(d,q) nu^(-p) sqrt(e)
             lambda_m^(q-1+d/2-2p) (g_(m-1)+g_m).

If 2p>=q-1+d/2, summation costs at most twice the full g,
rather than a divergent count of shells. By (0) this version
also yields an O_(d,q,nu,w)(kappa^(3/2)) bound for the
integrated remainder. It requires the a.e. native gradient
calibration, but uses fewer integrations by parts.
For d=5,6 one may take p=2 by this sharper estimate.

## 5. The combined signed quartic moment is well-defined

Define the combined moment with the order of summation fixed:

    J_R^(p) = sum_x c_R(x) int_I
                  [sum_(r=0)^(p-1) w^(r)(t)/a_x^(r+1)] Q_x(t) dt.

The inner sum is finite. Integrate first at each fixed triad.
Identity (5) says that its term equals

    c_R int_I w T_x - c_R a_x^(-p) int_I w^(p) T_x.

For each fixed R, the first series has an integrable absolute
sum by the native finite-complement/paired-row argument. The
second has one by (7), or by its gradient-paid version.
Thus the combined series of TIME-INTEGRATED quartic terms
is absolutely convergent. We obtain the exact identity

    int_I w W_R = J_R^(p) + Rem_R.                      (8)

This does NOT establish separate absolute convergence of the
instantaneous quartic sums, or allow their absolute Fubini
interchange. The temporal combination in (8) is essential
to this justification.

For comparison, sufficiently high-order individual quartic
corrections ARE bounded outright. The physical forcing bound
|F_h|<=rho_h e yields

    |Q_x| <= 2 M_x² e (A_l A_k+A_j A_k+A_j A_l).

Any two named slots uniquely determine the third. The sum
of each pair of amplitudes in the block is at most
(5 lambda_m)^d e by Cauchy-Schwarz. Hence

    sum_(block m) |c_R Q_x|/a_x^(r+1)
       <= 3*2^(q+2)*5^d nu^(-r-1)
            lambda_m^(q+d-2r) e².

For r>=d-1 this is summable with a uniform O(e²) bound.
This does not pay the low-order quartic terms, in particular r=0.

## 6. Exact conditional admission receiver

Insert (8) and the uniform remainder bound into (4):

    nu V_R + R^q A_w
       <= C_(b,q,nu) kappa + C_(p,b,d,q,nu) kappa^(3/2)
          + J_R^(p).                                  (9)

The new sufficient condition, CompactNormalFormQuarticDepletion,
is the following:

  For every admissible datum a there is eta in [0,1) such that,
  for every eps>0 and S0>=1, some common finite H>=S0+1 exists
  and every native path with datum a has a unit window
  I=[S,S+1] inside [S0,H] on which, for cofinal R>=1,

      J_R^(p) - R^q A_w <= eta nu V_R + eps.             (10)

The integers p,b and the translated compact weight shape
are fixed for the dimension; one may use the kinetic-paid
or gradient-paid sufficient p above. This hypothesis uses
the actual compact defect, not the one-ended kinetic defect.
There is no claim of equivalence between the two hypotheses.

Absorb eta in (9) and choose S0 sufficiently late to make the
unconditional errors small uniformly. The cofinal nonnegative
cap limit gives the same bound on

    int_I w ||u||_(dot H^((d-2)/2))².

Since w>=(3/4)^b on I_mid of length 1/2, the unweighted
critical charge integral there is at most (4/3)^b times this
bound. Every such interval lies inside (0,H). For every D>0
one can choose kappa and eps to put the integral strictly
below half the native critical threshold (nu/(2D))² with a
common strict margin. The native supremum of essential infima
then gives exact periodic HilbertAdmission(d,D,nu).
The common-horizon quantifier has not been weakened.

## 7. Sharpened d=5: only the leading quartic moment

There is a stronger estimate in dimension five. Put d=5,
q=1, beta=3-d/2=1/2, p=1, b=2. The preceding simple
unconditional remainder bounds do not apply with p=1.
Instead retain the actual capped dissipation in the two
largest slots.

On block m, let L=lambda_m, with smallest amplitude a
and the two larger amplitudes x,y. Both larger radii are
>=L/2 and <2L. From the cap ratio estimate,
|c_R T_x|<=2L*m_R(2L)*a*x*y, and 2xy<=x²+y², obtain
the convenient nonsharp bound

    |c_R T_x|/a_x <= (8*4^q/(nu L³))*a
                     (d_R(h1)+d_R(h2)),

where d_R(h)=m_R(h)rho_h² A_h² and a_x=nu Lambda_x.
For a fixed smallest slot frequency the other two frequencies
range by injective shifts. They lie in S_(m-1) union S_m.
Sum first over that free slot, then the smallest frequency
using the lattice count and kinetic Cauchy-Schwarz, and include
at most three smallest-slot choices. With D_m the capped
dissipation of shell m, D_(-1)=0, this gives

    sum_(block m) |c_R T_x|/a_x
       <= C_* sqrt(e) L^(-beta) (D_(m-1)+D_m),

where C_*=48*4^q*5^(d/2)/nu suffices.

Let delta=min(t-S,S+1-t), so 0<=delta<=1/2.
For w=[4(t-S)(S+1-t)]^b,

    |w'|<=b*4^b delta^(b-1),     w>=(2delta)^b.

If delta>=L^(-beta), then |w'| L^(-beta)<=b*2^b w.
If delta<L^(-beta), then |w'| L^(-beta)<=b*4^b L^(-beta*b).
Here beta*b=q=1. Since rho<2L on the two shells,

    L^(-q)(D_(m-1)+D_m) <= 2^q (g_(m-1)+g_m).

In either case,

    |w'| L^(-beta)(D_(m-1)+D_m)
       <= b*2^b*w (D_(m-1)+D_m)
          + b*4^b*2^q (g_(m-1)+g_m).

Summing m costs at most two copies of D_R and g.
Multiply by C_* sqrt(e), integrate and use (0). Therefore

    |Rem_R^(1)| <= C_1 sqrt(kappa) V_R
                          + C_2 kappa^(3/2),            (11)

where C_1=2 C_* b*2^b and C_2=C_* b*4^b*2^q/nu.

The fixed-cap integrability and the identity with p=1 show
that J_R^(1)=sum_x c_R/a_x int_I w Q_x converges absolutely
as a series of time-integrated signed terms. No extra
high-order quartic moments are required in d=5.

The resulting estimate is

    (nu-C_1 sqrt(kappa)) V_R + R^q A_w
       <= C_(b,q,nu) kappa+C_2 kappa^(3/2)+J_R^(1).

For any fixed eta<1, choose S0 late enough that
C_1 sqrt(kappa)<(1-eta)nu/2. The leading quartic condition
J_R^(1)-R^q A_w<=eta nu V_R+eps then closes the same
compact-time admission receiver by cofinal caps. The cubic
rate correction does not require independent critical control.

This is specific to the positive frequency gain beta=1/2
used here. It cannot be extended to d>=6 by declaring
beta positive: beta=0 at d=6 and is negative above it.

## 8. Exact evidence boundary

The unconditional content is the compact physical defect
inequality, the fixed-triad integration formula, the
uniform-in-cap cubic remainder estimates and the existence
of the signed integrated quartic combination. The receiver
still requires the nonlinear estimate (10), or its sharper
d=5 version. Neither is proved by the integration formula.

The earlier static quartic obstruction remains valid for
instantaneous absorption. The new calculation avoids that
unjustified absorption and uses signed temporal integrals
with a compact time test. It gives no unconditional d>=5
critical admission.

No compiler execution, hashing, branch change, provider
pin adoption or certification is performed by this note.
