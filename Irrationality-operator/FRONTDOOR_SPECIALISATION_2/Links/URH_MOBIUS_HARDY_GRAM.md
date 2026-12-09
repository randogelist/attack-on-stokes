# KINGS_LINKS_URH_MOBIUS_HARDY_GRAM

Branch: main. B-Tier analytical continuation; not native-verified.
Exact source base: b52b95f2ab22e80505954a1b853acf5c987c50ad.
Donor: Li_58--Li_62, URH_DILATION_FILTER.md.
Provider observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no provider pin adoption, compiler assignment or execution.
Scope: Li_63--Li_67. Preserve all prior Links, King, Royal Court and
Master targets, original project goal, and source-bound evidence.

## Scope and normalization

This theorem is for each fixed primitive Dirichlet character chi of
conductor q, including the conductor-one principal character.
Use its actual Dirichlet L-function, usual meromorphic continuation,
Euler product, and exact reflected nontrivial-zero symmetry.
Let beta_chi=max(1/2,sup Re rho) over actual nontrivial zeros,
with the supremum clipped below at 1/2 also for an empty set.
Let delta_chi=beta_chi-1/2. Then 1/2<=beta_chi<=1 and GRH_chi
is equivalent to delta_chi=0. Exact coverage of the original
abstract universal completed-L family U remains a separate input.

The following arithmetic coefficient choice is a companion, not
a change to the original Li_48 or Li_61 mollifiers:
  - For a nonprincipal primitive character use a_U(d)=mu(d) for
    d<=U and zero otherwise. The mean of chi is zero, so neither
    of the two principal moment conditions is needed.
  - For conductor one use the original two-moment Li_48 a_U,
    with sum a_U(d)/d=0 and sum a_U(d)log(d)/d=-1.
Both agree with mu on d<=U and are supported on d<=D_U=4U.
Put b_U=epsilon-a_U*1 and K_U=1+sum_d|a_U(d)|.
Then b_U(m)=0 on m<=U, |b_U(m)|<=K_U, and
K_U<<U(1+log U)^2. The actual Dirichlet inverse mu*1=epsilon
and complete multiplicativity of chi are essential here.

For a fixed smooth real taper tau, equal to one on [0,1],
zero on [2,infinity), and 0<=tau<=1, take
    M_U=ceil(q D_U U (1+log U)^6), U>=2.
Use the finite entire Dirichlet polynomial
    R_U(s)=sum_(U<m<=2M_U) b_U(m)chi(m)tau(m/M_U)m^(-s).
The same construction and lower-bound results hold for the
original two-moment and optional Li_61 choices for nonprincipal
characters, with D_U=O_q(U). The exact single-character upper
exponent below uses the simpler character-specific choice
just specified; do not silently assert the upper exponent
for all prior moving moment-adjusted mollifiers.

These coefficients can be reconstructed from the original
King character coordinates using Li_22: recover the actual
Dirichlet coefficients chi(n), then their Dirichlet inverse
mu(n)chi(n). This is arithmetic reconstruction, not an
inequality derived from King's transcendence-degree result.

## Li_63 -- fixed-zero symbol stability and Hardy evaluation

The twisted residual prefix satisfies, for every Y>=1,
    sum_(m<=Y)b_U(m)chi(m)
      =1-sum_d a_U(d)chi(d)sum_(k<=Y/d)chi(k)
      =O(qK_U).
For the nonprincipal character use bounded period sums;
for the principal character use the floor formula and
the exact zero harmonic moment. Thus its residual series
converges locally uniformly on Re s>0 and equals
    R_U^infty(s)=1-A_U(s)L(s,chi),
    A_U(s)=sum_d a_U(d)chi(d)d^(-s).
For the principal character the product A_U(s)zeta(s)
extends through 1 with value 1, by A_U(1)=0, A'_U(1)=1
and the unit residue of zeta. These are precisely the
stable-symbol arguments of Li_59, which need no moment
adjustments for a nonprincipal character.

Partial summation of the smooth tail gives, sigma=Re s>0,
    |R_U(s)-R_U^infty(s)|
       <= C_tau q K_U M_U^(-sigma)(1+|s|/sigma).
Indeed the derivative of (1-tau(y/M_U))y^(-s) has integral
bounded by the factor M_U^(-sigma)(1+|s|/sigma), and
the prefix bound is independent of Y. At every genuine
fixed zero rho with Re rho>=1/2 this proves
    R_U(rho)=1+O_(chi,rho)(1/(1+log U)).
The estimate is also uniform on compact zero sets.

Define the positive critical energy
    H_chi(U)=(1/(2 pi))integral_R
           |R_U(1/2+it)|^2/(1+t^2)^3 dt.
Set z=s-1/2 and consider the Hardy function
    F_U(1/2+z)=U^z R_U(1/2+z)/(1+z)^3.
Because all residual terms have m>U, this is precisely
the Laplace transform of an L2 causal finite sum
    f_U(v)=sum_(m>U) c_m/sqrt(m) h(v-log(m/U)),
    c_m=b_U(m)chi(m)tau(m/M_U),
    h(v)=1_(v>=0) v^2 exp(-v)/2.
Here L[h](z)=(1+z)^(-3). Plancherel, with Fourier convention
exp(-itv), gives ||f_U||_2^2=H_chi(U). For any s with
sigma>1/2 Cauchy--Schwarz against exp(-(s-1/2)v) yields
    H_chi(U)>=2(sigma-1/2) |F_U(s)|^2
       = 2(sigma-1/2) U^(2sigma-1)|R_U(s)|^2/|s+1/2|^6.
This proves the needed Hardy point evaluation directly,
without an additional Hardy-space theorem premise.

In particular for each genuine rho=b+i gamma, b>1/2,
    H_chi(U)>=2(b-1/2)U^(2b-1)|R_U(rho)|^2/|rho+1/2|^6
             >>_(chi,rho) U^(2b-1)
for ALL sufficiently large U. Hence
    liminf_(U->infinity) log(1+H_chi(U))/log U >=2 delta_chi.
If beta_chi is not attained, apply the lower bound to
each fixed zero and take the supremum; no rightmost
zero need exist. If delta_chi=0, nonnegativity suffices.
The lower bound remains valid for the prior normalized
mollifiers, not just the companion choice.

## Li_64 -- sharp upper exponent using the actual Mertens abscissa

For fixed primitive chi write M_chi(Y)=sum_(n<=Y)mu(n)chi(n).
The classical reciprocal-L argument gives
    M_chi(Y)=O_(chi,eps)(Y^(beta_chi+eps)), every eps>0.
For clarity we record why the bound is valid with the
actual rightmost abscissa, not only under GRH.

If beta_chi=1, use |mu(n)chi(n)|<=1. Otherwise fix any
b in (beta_chi,1). On Re s>beta_chi the nonprincipal
L(s,chi) is holomorphic and zero-free; for the principal
case use F(s)=(s-1)zeta(s)/(s+1), holomorphic and
zero-free there including the removable value at 1.
For the nonprincipal case set F=L. Choose the analytic
logarithm of F matching the Euler-product branch on
Re s>1 and the analytic logarithm of the rational
factor in the principal case. Its values on Re s=2
are uniformly bounded. On every closed strip with
lower real endpoint positive, F has polynomial growth:
for nonprincipal chi this follows from partial summation
of bounded character prefixes, and for zeta from the
floor-function integral for its continuation, removing
the pole at 1. Thus Re log F=log|F|=O(log(2+|Im s|))
as an upper bound on such strips.

Choose beta_chi<a<b. Borel--Caratheodory on disks
centered at 2+it, with outer radius strictly between
2-a and 2-beta_chi, gives
    |log F(s)|<<_(chi,a) log(2+|Im s|)
uniformly for a<=Re s<=2. The disks lie in the
zero-free half-plane; use the bounded log value at
their centers. Apply the three-lines theorem to
log F(s) exp((s-iT)^2) on this strip. Its left
supremum is O(log(2+|T|)) and right supremum O(1)
by Gaussian decay in Im s-T. At height T this gives,
uniformly for b<=Re s<=2,
    |log F(s)|<<_(chi,a,b) (log(2+|T|))^theta,
    theta=(2-b)/(2-a)<1.
Therefore 1/L(s,chi)=O_(chi,b,eta)((2+|t|)^eta)
on b<=Re s<=2 for every eta>0. For the principal
case the factor (s-1)/(s+1) is bounded there.
No zero-free region beyond the definition of beta_chi
is claimed.

Use the elementary truncated Perron formula for the
absolutely convergent series 1/L(s,chi), on
Re s=1+1/log X, with X a large half-integer and
height T=X. Its error is O(log X) (or the weaker
O(log^2 X) suffices): coefficients have modulus <=1;
near n=X bound the usual Perron error by
O(X/T) times the harmonic sum of 1/|n-X|, and away
from [X/2,2X] use absolute convergence at the initial
line and |log(X/n)| bounded away from zero.
Shift to b; there is no pole in the rectangle.
The vertical integral is O(X^b X^eta) and the
horizontal integrals are O(X^eta), using the
reciprocal-L estimate and the 1/s Perron kernel.
Choose b sufficiently close to beta_chi and eta
sufficiently small for any specified eps. This
proves the displayed Mertens bound at half-integers,
hence at all real Y by the step function property.

The standard GRH specialization is recorded, for example,
in Peng Gao and Liangyi Zhao, Mean squares of quadratic
twists of the Mobius function, J. Number Theory 247
(2023), 1--14, introduction (1.2),
https://doi.org/10.1016/j.jnt.2022.12.007 .
The preceding proof spells out the fixed-character
rightmost-abscissa variant used here; it does not rely
on a zero-density conjecture.

Partial summation now gives, on s=1/2+it,
    |sum_(d<=U) mu(d)chi(d)d^(-s)|
       <<_(chi,eps) (1+|t|) U^(delta_chi+eps).
This proves the bound for the nonprincipal companion.
For the principal two-moment corrections, if beta_chi<1
use the just-proved Mertens bound with beta_chi+eps<1.
The convergent reciprocal series and its derivative at
1 have values 0 and 1, respectively. In the Li_48 notation
    A0(U)=sum_(d<=U)mu(d)/d=O(U^(beta_chi-1+eps)),
    B0(U)+1= sum_(d<=U)mu(d)log(d)/d+1
             =O(U^(beta_chi-1+eps)log(2U)).
The formulas for the two correction entries at 2U,4U
give entries O(U^(beta_chi+eps)log(2U)).
After multiplication by d^(-1/2) they have the same
bound O_eps(U^(delta_chi+2eps)) as the truncated series.
If beta_chi=1, the trivial Li_48 coefficient bound
already gives the same exponent with any eps margin.
Thus, changing eps when absorbing logarithms,
    |A_U(1/2+it)|<<_(chi,eps) (1+|t|)U^(delta_chi+eps)
for both chosen mollifiers.

On the same line the continuation formulas above give
|L(1/2+it,chi)|<<_chi(1+|t|). The stable symbol error
from Li_63 is O_chi((1+|t|)/(1+log U)).
It follows that
    |R_U(1/2+it)|<<_(chi,eps)(1+|t|)^2 U^(delta_chi+eps).
Its square is integrable against (1+t^2)^(-3).
Rescaling eps gives the exact upper power envelope
    H_chi(U)<<_(chi,eps) U^(2 delta_chi+eps).

Combining with the ALL-cutoff lower bound in Li_63
proves the ordinary limit, including nonattained
rightmost abscissae:
    lim_(U->infinity) log(1+H_chi(U))/log U = 2 delta_chi.
In particular
    GRH_chi iff liminf log(1+H_chi(U))/log U=0.
One cofinal subsequence with subpower H suffices. For
example, there may be constants C and k and a sequence
U_j->infinity with H_chi(U_j)<=C(1+log U_j)^k:
this is a sufficient criterion, not a necessity asserted
at a fixed logarithmic power. The exact equivalence is
with a subpower subsequence, i.e. a subsequence on which
the clipped growth exponent tends to zero.
The upper envelope uses the actual beta_chi, not an
independent improvement of its numerical value.

## Li_65 -- explicit finite arithmetic Gram and height truncation

For v_m=c_m/sqrt(m), expansion of the finite square gives
    H_chi(U)=sum_(m,n>U, m,n<=2M_U)
                  v_m conjugate(v_n) K(log(m/n)),
    K(y)=(1/16) exp(-|y|)(y^2+3|y|+3).
Indeed K is the inverse Fourier transform
(1/(2 pi)) integral_R exp(-ity)/(1+t^2)^3 dt;
differentiate the elementary transform of (a^2+t^2)^(-1)
twice in a, then set a=1. The kernel is positive definite
by this strictly positive Fourier density (strictly
positive on nonzero finite vectors at distinct log m,
since the corresponding exponential polynomial cannot
vanish identically unless all coefficients vanish).

The expression is a completely finite Gram form,
with length O_chi(U^2(1+log U)^6); it requires no
evaluation of L(s) or its zeros. Positivity supplies
nonnegativity, not a subpower upper bound.

Trivially |R_U(1/2+it)|<=C K_U sqrt(M_U)
<<_chi U^2(1+log U)^5, uniformly in t. Consequently
    0<=H_chi(U)-(1/(2 pi))integral_(-U)^U
                |R_U(1/2+it)|^2/(1+t^2)^3 dt
      <<_chi (1+log U)^10/U=o(1).
Thus the ordinary growth limit and the subsequential
criterion are exactly preserved by this explicit
bounded-height restriction. No numerical evaluation
of the Gram form is performed in this work batch.

For a finite-region certificate, take 0<eta<=1/2
and H>=0. Suppose the computable stable-symbol bound
from Li_63 satisfies
    C_tau q K_U M_U^(-1/2-eta)
       [1+(1+H)/(1/2+eta)] <=1/2.
Then any actual zero rho=b+i gamma with
b>=1/2+eta, |gamma|<=H would have |R_U(rho)|>=1/2
and the Hardy estimate would force
    H_chi(U)>=eta U^(2eta)/(2(9/4+H^2)^3).
An upper bound strictly below this threshold would
exclude all such zeros. This is a conditional
finite-region receiving test; its constants and
arithmetic inequalities have not been numerically
certified, and it supplies no new verified zero range.

## Li_66 -- unconditional starting contraction and classical gain

For every fixed primitive chi the classical zero-free
region and reciprocal-L Perron estimate give the
strong Mertens bound
    M_chi(Y)<<_chi Y exp(-c_chi sqrt(log Y)), Y>=2,
for some c_chi>0. A possible exceptional real zero
is strictly below 1 for the fixed character, and its
fixed power contribution is absorbed by the bound
as Y tends to infinity. Constants are not claimed
uniform or effective over varying conductors.
This is classical input (see Montgomery--Vaughan,
Multiplicative Number Theory I, the reciprocal-L
estimate and exercise 11.3.7; also the fixed-modulus
Mobius Siegel--Walfisz statement at
https://kokunoyumeto.github.io/open-math-courses-public/courses/NT-DIRL/NT-DIRL-11.html).

Partial summation on the critical line, splitting
the integral at sqrt(U), gives
    |sum_(d<=U)mu(d)chi(d)d^(-1/2-it)|
      <<_chi (1+|t|)sqrt(U)exp(-c'_chi sqrt(log U)).
For the principal case the reciprocal series and
its first derivative converge at 1 with the same
values 0 and 1 as in Li_64. The tails satisfy
    |A0(U)|+|B0(U)+1|
       << exp(-c'' sqrt(log U)),
by integration of exp(-c sqrt(log y)) times powers
of log y against dy/y; absorb polynomial log factors
by reducing the positive constant. The Li_48
moment adjustments have coefficients
O(U exp(-c''' sqrt(log U))) after absorbing the
extra log U, so their critical-line contributions
obey the same bound as the truncated series.
The stable-symbol error is negligible compared
with this upper envelope. As in Li_64, multiply
by the O_chi(1+|t|) bound for L and integrate.
This gives the unconditional improvement over the
trivial power-size estimate:
    H_chi(U)<<_chi U exp(-k_chi sqrt(log U))
for some positive k_chi.

There is also a genuine unconditional boundary
contraction: R_U(s)->0 locally uniformly on the
closed half-plane Re s>=1, at an exp(-k sqrt(log U))
rate on each compact. Indeed the strong Mertens
bound controls the tails of the inverse Dirichlet
series and its first derivative at sigma>=1 on
compact sets, by partial summation. The normalized
principal correction coefficients give errors of
the same rate there. The principal difference
1/zeta(s)-A_U(s) vanishes at 1 exactly, and the
first-derivative tail bound bounds its quotient
by s-1 on compact neighborhoods within Re s>=1,
using the segment from 1 to s. Hence multiplication
by zeta preserves the rate through the pole.
For nonprincipal characters no pole is present.
The finite-tail symbol error on sigma>=1 is smaller,
O_compact(qK_U/M_U). This extends the Li_62
unconditional local convergence from Re s>1 to
its boundary. It does NOT prove contraction on
any fixed larger half-plane Re s>sigma0 with
sigma0<1. The critical energy's upper exponent
is still no better than 1 from this estimate alone.

## Li_67 -- receiving theorem and remaining arithmetic frontier

The sharp finite Gram exponent and Li_53 yield
    GRH_chi
     iff the actual prime-window growth exponent is zero
     iff lim_(U->infinity) log(1+H_chi(U))/log U=0
     iff liminf_(U->infinity) log(1+H_chi(U))/log U=0.
There is no need to prove a uniform-in-U cancellation
bound as a separate input: one cofinal small-energy
subsequence for the fixed character suffices.
Using a character-specific unadjusted mollifier when
q>1 avoids requiring the Riemann hypothesis for zeta
merely to control the moment adjustments in a
single nonprincipal-character converse.
The old Li_58--Li_62 chain and Li_61 option are preserved.

The exact finite arithmetic target is
    KINGS_URH_COFINAL_MOBIUS_HARDY_GRAM:
       for every fixed primitive chi,
       liminf_(U->infinity) log(1+H_chi(U))/log U=0
with the coefficient choice specified in this companion.
Its new virtue is a finite divisor-only quadratic form,
an all-large-U lower bound from every off-line zero,
and a cofinal subsequence receiver. It is still
equivalent to primitive Dirichlet GRH. We have not
proved the required upper bound, not even for conductor
one. King's independence gives no bound on these finite
quadratic forms. The unconditional estimate of Li_66
does not lower the power exponent below 1.
No new fixed zero-free strip is established.

For the literal Universal RH target, one still needs
exact analytic coverage of each intended completed L
object and its corresponding arithmetic estimates;
the primitive Dirichlet result alone cannot prove URH.

KINGS_URH_MOBIUS_HARDY_GRAM_CHAIN_PREPARED_B_TIER is the
scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native work pass,
final certification, database admission or binary publication.

## Successor local Möbius Gram chain

[Li_68–Li_73](URH_LOCAL_MOBIUS_GRAM.md) replaces isolated principal corrections with bounded block coefficients, shortens the finite divisor and height cutoffs, preserves exact zero-jet lower bounds, and isolates the remaining off-diagonal arithmetic estimate. Universal RH is not proved.
