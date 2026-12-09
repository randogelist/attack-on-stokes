# KINGS_LINKS_URH_RIESZ_LAGUERRE

Branch: main. B-Tier analytical strengthening, no native verification.
Exact source parent: ff2729f8729218ae23cb0937af8db79297edeaed.
Scope: Li_27--Li_31, extending Li_22--Li_26, preserving the original
King, Links, Master, Royal Court and project-goal targets.
Workflow observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
NOTE-0051 read; no provider-pin adoption or compiler authorization.

## Scope of the universal receiving theorem

The literal UNIVERSAL_RH_PLUS U in UniversalGrandRHBridge.lean
quantifies over the abstract predicate U.nontrivialZero. A theorem
for actual L-objects requires exact analytic coverage of that predicate.

For each admitted object in this extension require:
  1. a normalized Dirichlet series L(s)=sum A(n)n^(-s), A(1)=1,
     absolutely convergent at least at sufficiently large real s,
     with -L'/L(s)=sum_(n>=2) lambda(n)n^(-s) absolutely convergent
     on Re(s)>1;
  2. a nonzero entire completion F(s) of order <=1, with exact
     correspondence between its zero set and the literal nontrivial
     zeros, all zeros in 0<=Re(s)<=1, and symmetry under
     rho -> 1-conjugate(rho);
  3. a correction C(s) holomorphic on Re(s)>1/2, so the meromorphic
     continuation of E(s)=sum lambda(n)n^(-s)-r/(s-1) satisfies
         E(s)=C(s)-F'(s)/F(s).
     On each closed vertical strip inside Re(s)>1/2 require
     C(s)=O((1+|Im(s)|)^(1+epsilon)) for each epsilon>0.
     Here r is the exact principal pole order, or zero. The
     correction must remove every artificial completion pole.

For primitive Dirichlet characters the usual entire completion,
with polynomial pole removal for zeta, has these properties;
lambda(n)=Lambda(n)chi(n). The archimedean correction is explicit
in Li_25 and has at most logarithmic growth in these strips.
The new general theorem is for each object satisfying 1--3.
The existing King family covers primitive Dirichlet samples, not
arbitrary automorphic L-values. Extension of that donor and exact
analytic coverage of an intended U are separate obligations.

Define beta_L=max(1/2,sup Re(rho)), with beta_L=1/2 when the
zero set is empty. The strip gives beta_L in [1/2,1].
Reflection gives the horizontal defect delta_L=beta_L-1/2.

## Li_27 -- King-weighted log derivative preserves zero obstructions

Recover the actual A(n) from the King coordinate family using Li_22
within its primitive Dirichlet scope. More generally, whenever the
corresponding generalized samples are available, the same recovery
works for an absolutely convergent normalized Dirichlet series.
Dirichlet convolution L*(-L'/L)=-L' gives

    lambda(1)=0,
    lambda(n)=A(n)log n
       -sum_(d|n,d<n) lambda(d)A(n/d).

This is coefficient-level recovery, not an assertion that the
logarithmic derivative of the deformed L-series is the deformation
of the original logarithmic derivative.

Use the original King weight W_c(n)=1+sum_j a_j n^(-2j-2),
a_j=c_j/d_(j+1), with 0<=W_c(n)-1<=n^(-2).
Define, initially Re(s)>1,

    E_c(s)=sum_(n>=2) lambda(n)W_c(n)n^(-s)-r/(s-1).
    Phi_c(s)=E_c(s)-E(s)
            =sum_(n>=2) lambda(n)(W_c(n)-1)n^(-s).

Absolute convergence of the original log-derivative series on
Re(s)>1 implies that Phi_c is holomorphic on Re(s)>-1.
On each strip with lower real boundary >-1 it is bounded by the
convergent majorant sum |lambda(n)| n^(-Re(s)-2), uniformly in c
and the imaginary part. Thus E_c and E have identical interior
poles and residues in Re(s)>1/2; each actual completed-L zero
there produces a pole with residue minus its multiplicity.

In the Li_23 Cayley coordinates let H_c(w)=C(s(w))-E_c(s(w)).
Its interior poles are exactly those of H(w)=F'/F(s(w)).
Hence the clipped Taylor growth rates at every safe center are
identical, as are the supremal growth factor R_L and horizontal
defect delta_L. This is a genuine King-weight-invariant analytic
obstruction, not a proof of its absence. In particular every
finite-digit change alters E_c by a holomorphic shift series;
pole-invariance does not imply the distinct Li_18 Master
error-gap vanishing condition.

## Li_28 -- twice-smoothed Riesz threshold theorem

For x>=1 set
    S_c(x)=sum_(2<=n<=x) lambda(n) W_c(n) (1-n/x)^2
            - r integral_1^x (1-u/x)^2 du.

The explicit main term integral is x/3-1+1/x-1/(3x^2).
Use the *original* principal correction in every deformation.
The undeformed S uses W=1. Since sum |lambda(n)|/n^2<infinity,
    |S_c(x)-S(x)| <= sum_(n>=2)|lambda(n)|/n^2
uniformly in x and c. For every epsilon>0, absolute convergence
gives S_c(x)=O(x^(1+epsilon)), uniformly in c.

For Re(s)>1 the beta integral and absolute Fubini give

    integral_1^infty S_c(x) x^(-s-1) dx
        = 2 E_c(s)/(s(s+1)(s+2)).

Indeed integral_n^infty (1-n/x)^2 x^(-s-1) dx
= n^(-s) integral_0^1 (1-u)^2 u^(s-1)du
= 2 n^(-s)/(s(s+1)(s+2)), and the identical computation
with the continuous principal measure gives the term r/(s-1).
Absolute convergence, or Mellin/Fourier inversion of the
continuous Riesz kernel, gives the inversion on Re(s)=2:

    S_c(x) = (1/(2 pi i)) integral_(2-i infinity)^(2+i infinity)
             2 E_c(s) x^s/(s(s+1)(s+2)) ds.

For every beta_L<sigma<2 the line can be displaced to Re(s)=sigma.
Here is the necessary vertical estimate rather than an implicit
contour assumption. In sigma<=Re(s)<=2 all zeros are at horizontal
distance >=sigma-beta_L>0. Hadamard genus-one factorization gives
F'/F(s)=B+m0/s+sum_(rho!=0)(1/(s-rho)+1/rho).
The entire order <=1 hypothesis implies zero count
N_F(T)=O_epsilon((1+T)^(1+epsilon)) by Jensen's formula.
For large |s|, the terms with |rho|<=2|s| are bounded by a
constant times N_F(2|s|) using the horizontal gap and the positive
minimum modulus of a nonzero zero. The tail has bound
2|s| sum_(|rho|>2|s|)|rho|^(-2)=O_epsilon(|s|^epsilon)
for 0<epsilon<1. Hence F'/F is O((1+|Im s|)^(1+epsilon))
uniformly across this strip. C has the same bound by assumption,
and Phi_c is bounded uniformly in c. The Riesz denominator
improves this to O((1+|Im s|)^(-2+epsilon)), integrable for
epsilon<1. Horizontal sides vanish, and the shifted vertical
integral proves S_c(x)=O_sigma(x^sigma), uniformly in c.
For sigma>=2 absolute convergence gives the bound directly.

Conversely S_c(x)=O(x^sigma) for sigma>1/2 makes its Mellin
integral holomorphic on Re(s)>sigma. The exact initial identity
then excludes poles of E_c there by meromorphic uniqueness.
Li_27 excludes completed-L zeros there. If instead
    I_c(sigma)=integral_1^infty |S_c(x)|^2 x^(-2sigma-1) dx<infinity,
Cauchy--Schwarz gives absolute Mellin convergence on Re(s)>sigma,
with bound I_c(sigma)^(1/2)/sqrt(2(Re(s)-sigma)), locally uniform.
The same zero-exclusion argument applies.

For beta_L<sigma choose beta_L<sigma'<sigma and use the forward
pointwise bound at sigma' to obtain I_c(sigma)<infinity.
Therefore the exact two threshold equalities are

    beta_L = inf {sigma>1/2 : S_c(x)=O(x^sigma)}
           = inf {sigma>1/2 : I_c(sigma)<infinity}.

No assertion at the threshold itself is required. In particular
this argument works for general objects satisfying 1--3 without
requiring an unsmoothed explicit formula or a Ramanujan bound.

## Li_29 -- exact positive logarithmic-block growth

Define for integer j>=0
    J_c(j)=integral_j^(j+1) e^(-t)|S_c(e^t)|^2 dt.

These are nonnegative, finite arithmetic block energies. With
sigma=1/2+epsilon, I_c(sigma) equals the integral of
e^(-2epsilon t)e^(-t)|S_c(e^t)|^2 over t>=0. Comparing
e^(-2epsilon t) with its values at the block endpoints proves
    I_c(1/2+epsilon)<infinity
      iff sum_(j>=0) e^(-2epsilon j) J_c(j)<infinity.

By the root test and the threshold from Li_28,
    limsup_(j->infinity) log(1+J_c(j))/j = 2(beta_L-1/2).
The added 1 handles bounded, zero or decaying energies and
clips the root at one. Thus the growth exponent exactly detects
the horizontal defect. No convergence assertion on the boundary
of the generating series is needed. This is independent of the
admissible code; the bounded difference of S_c and S also implies
that finiteness of I_c(sigma) is code-independent for sigma>0.

An all-object theorem of subexponential growth for these positive
block energies, with the exact analytic coverage in the scope
section, would prove UNIVERSAL_RH_PLUS. No such arithmetic
estimate has been supplied here.

## Li_30 -- orthogonal Laguerre energy theorem

Fix 1/2<sigma<2 and a=2-sigma>0. Let L_m be the ordinary
Laguerre polynomials, with generating function
    sum_(m>=0) L_m(x) w^m = exp(-x w/(1-w))/(1-w)
and orthogonality integral_0^infty exp(-x)L_m(x)L_k(x)dx=delta_mk.
The normalized functions phi_m(t)=sqrt(2a) exp(-at)L_m(2at)
are an orthonormal basis of L2(0,infinity).
Completeness follows directly: a square-integrable function
orthogonal to all phi_m is orthogonal to exp(-at) times every
polynomial. Its Laplace transform has all derivatives zero at a,
hence vanishes on Re(z)>0; Fourier uniqueness on a vertical
line gives the zero function.

For every m define the finite coefficient
    C_m(sigma)=integral_0^infty S_c(e^t)exp(-2t)L_m(2at)dt.
Absolute convergence follows from S_c(e^t)=O(exp((1+epsilon)t))
for a fixed epsilon in (0,1). Put f(t)=S_c(e^t)exp(-sigma t).
If f is L2, then sqrt(2a) C_m are its orthonormal coefficients.
Parseval gives
    2a sum_m |C_m(sigma)|^2 = I_c(sigma).
Conversely if the series is finite, the basis constructs
g in L2 with the same coefficients sqrt(2a) C_m. The Laplace
transform of f-g is holomorphic on
Re(z)>max(0,1+epsilon-sigma), for a fixed sufficiently small
epsilon>0, a half-plane containing a. All its derivatives at a
vanish by equality of the polynomial moments with exp(-at).
Laplace/Fourier uniqueness gives f=g a.e. Thus the displayed
Parseval identity also holds as an equality of extended
nonnegative quantities when either side diverges.

Let s_sigma(w)=sigma+a(1+w)/(1-w). The generating function
and the exact Mellin identity give the Taylor germ

    sum_m C_m(sigma) w^m
      = 2 E_c(s_sigma(w))/
        ((1-w)s_sigma(w)(s_sigma(w)+1)(s_sigma(w)+2)).

The coefficient extraction is justified on a sufficiently small
circle around 0 in the absolute-convergence half-plane, using
the elementary exponential growth bound and uniform integrable
domination. Thus the coefficients are determined by the actual
King-weighted arithmetic data. They are not an auxiliary encoding
of a precomputed RH truth value.

URH is equivalent, under the analytic coverage assumptions,
to square summability of these coefficients for every object and
every sigma in (1/2,1]. It suffices to prove it on any sequence
sigma_j>1/2 tending to 1/2 because the energy decreases with sigma.
This is the positive Hilbert-space target. It does not assert
that the coefficients are presently square summable there.

References for standard Laguerre identities:
NIST DLMF 18.3 and 18.12.13,
https://dlmf.nist.gov/18.3 ; https://dlmf.nist.gov/18.12.E13.
The particular arithmetic transport and proof above are written
out here; no literature priority claim.

## Li_31 -- unconditional starting energy and local growth gains

For each fixed primitive Dirichlet character, the classical
strong PNT in arithmetic progressions gives
    D(x)=sum_(2<=n<=x) Lambda(n)chi(n)-r(x-1)
        = O_chi(x exp(-k_chi sqrt(log x)))
for some k_chi>0. This is an external classical theorem, not
derived from King's independence. Any exceptional real zero
for a fixed character lies strictly below 1 and its fixed
x^beta term is absorbed in this bound as x->infinity; constants
are not asserted uniform in the conductor.

Integration by parts gives
    S(x)=(2/x) integral_1^x (1-u/x)D(u) du.
Split at sqrt(x) to see S(x)=O_chi(x exp(-k'_chi sqrt(log x))).
The bounded King correction preserves the estimate. Consequently
    I_c(1)=integral_1^infty |S_c(x)|^2 x^(-3) dx < infinity.
For sigma=1, a=1; Li_30 proves unconditionally
    2 sum_m |C_m(1)|^2 = I_c(1)<infinity.
This is a genuine established starting energy, not square
summability at any sigma<1. For the classical PNT input see
Davenport, Multiplicative Number Theory, chapters 20--22
(fixed modulus form; exceptional-zero term absorbed for fixed chi).

There is also an unconditional local improvement of the previous
Cayley factor bound whenever the particular completion has no
zeros on Re(s)=1 (as for primitive Dirichlet characters).
For fixed tau, R_L(tau)<2: the ratio from Li_23 tends to 1 as
|gamma-tau|->infinity, and its maximum over zeros in a bounded
height interval is strictly <2 since there are finitely many
zeros there and beta<1. This is not a uniform-in-tau or
uniform-in-conductor improvement.

Quantitative finite-height application: if all zeros with
|gamma-tau|<=T lie on the critical line, then for every possible
remaining zero with d=beta-1/2>0,
    |w_rho|^(-2)=1+6d/((3/2-d)^2+(gamma-tau)^2)
                 <=1+3/(1+T^2).
Hence R_L(tau)<=sqrt(1+3/(1+T^2)).
For zeta at tau=0, Platt--Trudgian proved RH up to height
T=3*10^12 by rigorous interval computation (Bull. Lond. Math.
Soc. 53 (2021), 792--797, doi:10.1112/blms.12460).
Conjugation handles negative heights; the nontrivial real
interval has no real zeta zeros by the alternating eta series.
This gives the concrete established bound
    R_zeta(0) <= sqrt(1+3/(1+9*10^24))
               < 1+1.67*10^(-25).
This bound is for the clipped limsup root of Taylor coefficients
at one fixed center. It does NOT prove RH, exclude zeros at
higher heights, give a finite-m coefficient bound with a
specified constant, or improve the global supremum over tau.

Source: https://doi.org/10.1112/blms.12460 ;
https://arxiv.org/abs/2004.09765. This published finite-height
result is reused as a separate literature input, not a new
numerical computation or universal-family theorem.

## Remaining frontier and completion signal

The chain has gained an actual pole-preserving King deformation,
exact Riesz growth and energy thresholds, a nonnegative
block-energy expression for the defect, an orthogonal
Laguerre readout, and an unconditional Dirichlet starting
endpoint. Its remaining arithmetic target is

    KINGS_URH_CRITICAL_ENERGY_FINITE:
      for every admitted L, every sigma>1/2,
          integral_1^infty |S_(L,c)(x)|^2 x^(-2sigma-1) dx<infinity.

Equivalently it is the subexponential positive block-energy law
or the Laguerre square-summability law. None is supplied by the
original King transcendence-degree theorem alone. The fixed
character PNT bound is insufficient to move sigma down to
arbitrarily close to 1/2. Exact universal analytic coverage
is still required. No proof of Universal RH is asserted.

KINGS_URH_CHAIN_STRENGTHENED_B_TIER is the scope-limited signal
for this paper derivation, not an A-Tier or proof-closure signal.
No Lean source, local Lean/Lake/kernel audit, native compiler
assignment, request, polling, work pass, final certification,
database admission or binary publication.

## Successor critical Gram chain

[Li_32–Li_36](URH_CRITICAL_GRAM.md) gives an absolutely convergent smoothed zero expansion under an enlarged analytic completion scope, the sharp critical energy criterion and explicit centered prime Gram kernel. It proves an unconditional varying-conductor average and isolates the open fixed-modulus arithmetic variance bound. Universal RH is not proved.
