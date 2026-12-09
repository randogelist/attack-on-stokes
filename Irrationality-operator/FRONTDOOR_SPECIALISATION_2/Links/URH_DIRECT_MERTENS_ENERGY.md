# KINGS_LINKS_URH_DIRECT_MERTENS_ENERGY

Branch: main. B-Tier analytical continuation; not native-verified.
Mathematical donor: a6eb2a0a470cd109058e2bbcae2f50a4142c7e04,
URH_LOCAL_MOBIUS_GRAM.md, Li_68--Li_73, and Li_64/Li_66.
Publication base: a6eb2a0a470cd109058e2bbcae2f50a4142c7e04.
Provider observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no pin adoption, compiler assignment or execution.
Scope: Li_74--Li_78, additive to Links; all prior King, Links, Master,
Royal Court and project-goal targets and source-bound evidence preserved.

## Scope and main result

Fix an actual primitive Dirichlet character chi of conductor q>=1.
For q=1 use zeta. Use its standard Euler product, meromorphic
continuation, critical-strip and reflected nontrivial zero symmetry.
Write beta=max(1/2,sup Re rho) over actual nontrivial zeros (1/2 for
the empty set), delta=beta-1/2. Use the fixed-character Mertens
abscissa estimate M_chi(x)=O_(chi,eps)(x^(beta+eps)) proved in Li_64,
where M_chi(x)=sum_(n<=x) mu(n)chi(n). Its unconditional classical
strong estimate is recorded in Li_66. These inputs are not claims
that beta=1/2.

Define
    E_chi(X)=integral_1^X |M_chi(x)|^2 x^(-2) dx, X>=1.

The following derivation proves the all-cutoff energy obstruction:
for each actual zero rho=1/2+d+i gamma, d>0, of multiplicity r0,
    E_chi(X) >>_(chi,rho) X^(2d)(log X)^(2r0-2)
for EVERY sufficiently large X.
Combining with the actual-abscissa upper bound proves
    lim_(X->infinity) log(1+E_chi(X))/log X=2delta.
This is a refinement of the cofinal receiving criteria in
Li_67/Li_73 using the direct cumulative Mertens energy, not the
divisor residual, compact spline or a dense Gram calculation.
No claim of novelty relative to the analytic-number-theory
literature is made. The standard Mertens characterization of RH
and its usual all-cutoff upper-bound form are classical.
No actual off-line zero is asserted and no new zero-free strip
is proved.

This is only the primitive Dirichlet sector of the intended
URH project. Universal analytic coverage and analogous estimates
for other L-objects remain separate requirements.

## Li_74 -- pole removal without moment normalization

Choose a fixed real C-infinity taper tau:[0,infinity)->[0,1],
tau=1 on [0,1], tau=0 on [2,infinity). For integer U>=2 set
    A_U(s)=sum_n mu(n)chi(n)tau(n/U)n^(-s).
No extra normalization coefficients are inserted, including q=1.
Use epsilon for the Dirichlet convolution identity and 1 for the
constant arithmetic function. On Re s>1,
    1-A_U(s)L(s,chi)=sum_n b_U(n)chi(n)n^(-s),
    b_U=epsilon-(mu(.)tau(./U))*1.
By mu*1=epsilon, b_U(n)=0 for n<=U, and |b_U(n)|<=d(n)+1.
The coefficients are those of the genuine inverse Dirichlet
series, reconstructed from King via Li_22 if desired. Nothing
about their signs or cancellation follows from algebraic
independence alone.

Set
    Q_chi(s)=(s-1)/(s+1/2) for q=1, and 1 for q>1.
The product Q_chi(s)L(s,chi) is holomorphic for Re s>0,
including the removable principal pole at s=1.
Q_chi itself is holomorphic and bounded for Re s>=1/2,
and it is nonzero at every genuine zero rho with Re rho>1/2:
in the principal case s=1 is a pole of zeta, not such a zero.
This rational pole removal replaces both moment constraints
for the present receiver. It does NOT modify the previously
defined principal mollifiers or their dilation identities.

Use z=s-1/2 and put
    F_U(z)=U^z Q_chi(1/2+z)
                [1-A_U(1/2+z)L(1/2+z,chi)]/(1+z)^3.
The function is holomorphic on an open neighborhood of the
closed right half-plane. On 1/2<=Re s<=2 the usual Dirichlet
partial-summation continuation formula bounds
    |Q_chi(s)L(s,chi)|<<_chi 1+|Im s|.
For nonprincipal chi use bounded period sums; for q=1 use
zeta(s)=s/(s-1)-s integral_1^infinity {x} x^(-s-1)dx
and the bounded pole-removal factor. The finite A_U is
bounded on this strip for each fixed U. For Re s>=2,
the residual Dirichlet series and its support n>U give
    |U^(s-1/2)(1-A_U(s)L(s,chi))|
       <= U^(3/2) sum_(n>U)(d(n)+1)n^(-2).
Here (U/n)^(Re s-2)<=1. Thus on Re z>=0,
    |F_U(z)|<=C_(chi,U) (1+|z|)^(-2).
The bound need not be uniform in U. It justifies the
right-half-plane Cauchy formula and its derivatives using
half-disks tending to infinity. In particular with
    H_U=(1/(2 pi))integral_R |F_U(it)|^2 dt
we have
    F_U^(j)(z)=(-1)^j j!/(2 pi)
             integral_R F_U(it)/(z-it)^(j+1) dt.
This formula proves the needed Hardy point and jet evaluation
directly, without presupposing a normality estimate in U.
For d=Re z>0, Cauchy--Schwarz and the elementary beta integral
yield
    |F_U^(j)(z)|^2 <= H_U (2j)!/(2d)^(2j+1), j>=0.
The support gap n>U is the reason U^z can be used without
uncontrolled growth to the right.

At an actual zero rho=1/2+z_rho of multiplicity r0, the
residual minus 1 vanishes to order at least r0.
Write C_chi(z)=Q_chi(1/2+z)/(1+z)^3. For j<r0,
    F_U^(j)(z_rho)=U^(z_rho) sum_(k=0)^j binom(j,k)
                            (log U)^(j-k) C_chi^(k)(z_rho).
Dividing by U^(z_rho)(log U)^j tends to C_chi(z_rho)!=0.
In particular, for j=r0-1,
    liminf_U H_U/[U^(2d)(log U)^(2j)]
        >= (2d)^(2j+1)|C_chi(z_rho)|^2/(2j)! >0.
Unlike Li_71, the fixed rational Hardy kernel does retain a
height-dependent constant. The gain here is removal of all
moment-normalization and residual-spline constructions.

## Li_75 -- direct Mertens energy and all-cutoff growth theorem

Stieltjes partial summation, including the initial n=1 mass,
gives on s=1/2+it
    A_U(s)=s integral_1^infinity M_chi(x)tau(x/U)x^(-s-1)dx
            -integral_1^infinity M_chi(x)tau'(x/U)x^(-s)dx/U.
There is no lower boundary term: the cumulative function
is zero on x<1. Set
    f_U(v)=1_(v>=0) e^(-v/2) M_chi(e^v) tau(e^v/U),
    h_U(v)=1_(v>=0) e^(-v/2) M_chi(e^v) (e^v/U)tau'(e^v/U).
Both functions are compactly supported in [0,log(2U)].
In the Fourier convention exp(-itv) the identity is
    A_U(1/2+it)=(1/2+it)hat f_U(t)-hat h_U(t).
Plancherel bounds
    (1/(2 pi))integral_R |A_U(1/2+it)|^2/(1+t^2)^2 dt
      <= C_tau (||f_U||_2^2+||h_U||_2^2)
      <= C'_tau E_chi(2U).
For the first inequality use
|1/2+it|^2/(1+t^2)^2<=1 and (1+t^2)^(-2)<=1.
For the second use the bounded multipliers tau and y tau'(y)
and substitute x=e^v.

On the boundary |U^(it)|=1, and the bound on Q_chi L
in Li_74 gives
    H_U <= C_(chi,tau)[1+E_chi(2U)].
The constant is uniform in U, in contrast to the auxiliary
Cauchy-contour bound from Li_74.
Thus for every fixed off-line zero rho of multiplicity r0,
    E_chi(2U) >>_(chi,rho,tau) U^(2d)(log U)^(2r0-2)
for all sufficiently large U. The harmless additive constant
is absorbed since d>0. Monotonicity and U=floor(X/2)
give the all-large-X statement in the scope section.

The Mertens bound from Li_64 gives
    E_chi(X)=O_(chi,eps)(X^(2delta+eps))
for every eps>0 by integration (adjust eps before applying
the Mertens bound). The all-cutoff lower bound for every
fixed zero, including zeros arbitrarily close to an
unattained rightmost abscissa, proves
    lim_(X->infinity) log(1+E_chi(X))/log X=2delta.
When delta=0 use the nonnegative liminf. In particular,
    GRH_chi iff liminf log(1+E_chi(X))/log X=0.
One cofinal subpower prefix-energy subsequence suffices.
A single small value of M_chi(X) does not give this
prefix-energy bound; no such inference is made.
The classical weak Mertens bound E_1(X)=O(log X)
is stronger than RH alone in known consequences (including
simplicity of zeta zeros); it is sufficient here, but
not asserted necessary. See Nathan Ng, The distribution
of the summatory function of the Mobius function, Proc.
Lond. Math. Soc. (3) 89 (2004), 361--389, introduction,
https://www.cs.uleth.ca/~nathanng/RESEARCH/mobius2b.pdf .

The unconditional classical strong Mertens estimate in
Li_66 gives E_chi(X)<<_chi X exp(-c'_chi sqrt(log X)):
split the integral at sqrt(X), use the trivial bound for
the first interval, and reduce c_chi in the second.
This retains a subexponential gain but still has power
exponent 1. No fixed-character power improvement is
obtained here.

## Li_76 -- exact finite prefix Gram, diagonal and coprime-core reduction

For integer N>=2 the exact finite receiver is
    E_chi(N)=sum_(k=1)^(N-1) |M_chi(k)|^2/[k(k+1)].
It follows by integrating the constant values on [k,k+1).
One running prefix sum and one running weighted sum
evaluate the expression with O(N) arithmetic updates
once the mu(n)chi(n) data are given. This is an arithmetic
operation count, not a bit-complexity or numerical
certification claim. It eliminates the dense shifted-spline
Gram and even the near-linear divisor-residual convolution.

For real X>=1 set u_n=mu(n)chi(n).
Finite Fubini gives the equivalent Gram
    E_chi(X)=sum_(m,n<=X) u_m conjugate(u_n)
                          (1/max(m,n)-1/X).
Indeed the kernel is the integral of x^(-2) times the two
prefix indicators. Its diagonal is exactly
    D_chi(X)=sum_(n<=X) mu(n)^2 1_((n,q)=1)(1/n-1/X).
The squarefree counting function coprime to fixed q has
    S_q(y)=sum_(n<=y,(n,q)=1) mu(n)^2=kappa_q y+O_q(sqrt y),
    kappa_q=(1/zeta(2)) prod_(p|q)(1+1/p)^(-1).
Proof: expand mu(n)^2=sum_(d^2|n)mu(d), restrict (d,q)=1,
and count the remaining integers coprime to q with
phi(q)y/(q d^2)+O_q(1). The sum of the O_q(1) errors is
O_q(sqrt y); the tail of the absolutely convergent d^(-2)
Euler product gives the same order. Integrating S_q(x)/x^2
therefore proves
    D_chi(X)=kappa_q log X+O_q(1).
The identity holds including q=1.
The off-diagonal is the real cumulative correlation
    O_chi(X)=2 Re sum_(2<=n<=X)
                   u_n conjugate(M_chi(n-1))(1/n-1/X).
The entire prefix energy is D+O, nonnegative. Since
D=O_q(log(2X)),
    lim_X log(1+max(0,O_chi(X)))/log X=2delta.
No cancellation of O at the required scale has been proved.

There is also an exact coprime-core expansion. For n=g a,
m=g b with gcd(a,b)=1, a!=b, only squarefree g,a,b,
gcd(g,abq)=1 can contribute (and chi(a)chi(b) is zero if
a or b is not a unit). Write V=max(a,b), Y=X/V. Define
    H_Q(Y)=sum_(g<=Y,(g,Q)=1) mu(g)^2/g,
    S_Q(Y)=sum_(g<=Y,(g,Q)=1) mu(g)^2.
Then the off-diagonal is exactly
    O_chi(X)=sum_(a,b<=X,gcd(a,b)=1,a!=b)
      mu(a)chi(a) conjugate(mu(b)chi(b))
            [H_(qab)(X/V)/V-S_(qab)(X/V)/X].
This follows from multiplicativity on coprime squarefree
factors; the shared factor contributes mu(g)^2|chi(g)|^2.
The inner bracket is nonnegative, but the outer factors
are signed or complex. For each fixed core it is explicit,
and the elementary squarefree count above also applies
with Q=qab (its error constant depends on Q).
No uniform error in growing Q is inferred.

Two unconditionally removable classes can now be isolated.
For P>=1 the total absolute contribution of all ordered
off-diagonal pairs with |m-n|<=P is O(P log(2X)), since for
each larger index n there are at most P smaller indices
and the kernel is at most 1/n. Similarly the absolute
contribution of pairs with reduced core V<=P is
O(P log(2X)): group by V, use at most 2V ordered cores
per V, and bound the bracket by (1+log(X/V))/V.
Thus for a fixed polylogarithmic P these two classes, or
their union, are unconditionally subpower. The remaining
off-diagonal can be restricted to pairs with both
|m-n|>P and max(m,n)/gcd(m,n)>P. The latter exclusion
also removes pairs with gcd(m,n)>=X/P. Deleting these
classes does not change the clipped positive-part
exponent, since the total absolute deletion is subpower
and E_chi itself has the exact exponent.
It does not control the remaining large-core and
large-shift correlations; periodic character
orthogonality alone cannot cancel the Mobius signs.

## Li_77 -- exact fixed-modulus Mobius variance and imprimitive transport

For a fixed modulus q and each reduced residue a modulo q set
    M_(q,a)(x)=sum_(n<=x,n=a mod q) mu(n),
    V_q(X)=integral_1^X sum_(a unit mod q)|M_(q,a)(x)|^2 x^(-2)dx.
Orthogonality of all characters modulo q gives exactly
    V_q(X)=(1/phi(q))sum_(chi mod q) E_chi(X).
This uses cumulative residue sums, not the prime-count
variance and continuous main-term corrections of Li_36.

To treat induced characters, let chi_* be the primitive
inducer of chi, of conductor q_*|q, and let S be the set
of primes dividing q but not q_*. The exact Euler identity is
    1/L(s,chi)= (1/L(s,chi_*))
                        prod_(p in S)(1-chi_*(p)p^(-s))^(-1).
On Re s>1 its coefficient identity expresses
    M_chi(x)=sum_(d<=x) h(d) M_chi_*(x/d),
where h is supported on positive integers having all prime
factors in S, with |h(d)|<=1, and h(1)=1.
For fixed X the sum is finite. Extend M to zero below 1.
Minkowski in L2([1,X],x^(-2)dx) and substitution y=x/d give
    sqrt(E_chi(X)) <= sqrt(E_chi_*(X)) sum_(d>=1)|h(d)|/sqrt d
        <= sqrt(E_chi_*(X)) prod_(p in S)(1-p^(-1/2))^(-1).
The reverse coefficient relation uses the finite polynomial
prod_(p in S)(1-chi_*(p)p^(-s)), and the same argument gives
    sqrt(E_chi_*(X)) <= sqrt(E_chi(X)) prod_(p in S)(1+p^(-1/2)).
Thus these energies are comparable with constants depending
on q, for every X. No imprimitive zero coverage is assumed;
all additional Euler factors have been treated explicitly.

Every primitive character of conductor dividing q occurs
as an inducer modulo q. The finite-family sum then gives
    lim_X log(1+V_q(X))/log X
      = 2 max_(chi_* primitive, cond(chi_*) divides q) delta_(chi_*).
In particular GRH for all primitive characters of conductor
dividing q is equivalent to one cofinal subpower subsequence
of the explicit nonnegative fixed-modulus residue energy.
This includes the conductor-one object. Taking all fixed q
yields precisely the primitive Dirichlet GRH family.
It does not prove a single fixed-modulus bound.

## Li_78 -- unconditional conductor average and remaining direct frontier

The classical multiplicative large sieve says
    sum_(q<=Q) q/phi(q) sum_(chi mod q)^* |sum_(n<=x)a_n chi(n)|^2
          <= (Q^2+floor(x)-1) sum_(n<=x)|a_n|^2 .
Use a_n=mu(n), sum |a_n|^2<=floor(x)<=x, and integrate
x^(-2)dx on [1,X]. This proves unconditionally
    sum_(q<=Q) q/phi(q) sum_chi^* E_chi(X)
           <= Q^2 log X + X-1.
Reference for the external sieve input: K. Kedlaya,
Analytic Number Theory notes, Theorem 16.2,
https://kskedlaya.org/ant/chap-largesieve2.html .
The integration above is specific to the direct Mertens energy.
Restrict to the dyadic conductor block (Q,2Q] and drop the
weights q/phi(q)>=1. Li_45's elementary primitive-character
count gives order Q^2 characters in that block. Consequently
their mean direct Mertens energy is
    << log(2X)+X/Q^2,
which is O(log(2X)) for 2<=X<=Q^2 log(2Q).
This is a smaller averaged finite-horizon scale than
the log-squared prime-Gram bound in Li_45; it does not
apply to one fixed character at arbitrarily large X.
Markov's inequality can control the exceptional proportion
at each finite horizon. No interchange of fixed-conductor
and varying-conductor limits is permitted.

The precise remaining direct arithmetic target is
    KINGS_URH_COFINAL_DIRECT_MERTENS_ENERGY:
      for every fixed primitive chi,
      liminf_(N->infinity)
        log(1+sum_(n<N)|sum_(k<=n)mu(k)chi(k)|^2/[n(n+1)])
                    /log N = 0.
Equivalently impose the clipped positive off-diagonal
subpower law after removing the polylogarithmic small-shift
and small-core classes of Li_76, or impose the fixed-modulus
variance law of Li_77 for every fixed modulus.
The exact cofinal exponent is established analytically
using genuine reciprocal L data. The principal rational
pole removal, all-cutoff multiplicity obstruction, running
sum formulation, diagonal, coprime-core expansion and
conductor average are proved on paper. They do not prove
the fixed-character subpower estimate.
The direct receiver is simpler and needs fewer coefficients;
no theorem of GRH or URH or new numerical zero-free region
is supplied. Exact universal analytic coverage and
non-Dirichlet estimates remain open.

KINGS_URH_DIRECT_MERTENS_ENERGY_STRENGTHENED_B_TIER is the
scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native work pass,
final certification, database admission or binary publication.

## Additive stronger extremal PNT target

[Li_79–Li_83](MONTGOMERY_MAXIMAL_PNT.md) records the selected Montgomery conjecture for ordinary zeta, whose upper envelope implies the ordinary RH case of this direct Mertens receiver. The two extremal proof directions and RH are not established.
