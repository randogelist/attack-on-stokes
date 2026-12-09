# KINGS_LINKS_URH_CRITICAL_GRAM

Branch: main. B-Tier analytical continuation; no native verification.
Exact source base: 69db684550290690fcde9f879171b329be2a6586.
Donor: Li_27--Li_31 at b1ca9bbf1a5a90d9449ac0cd79e2ad8338688770.
Workflow authority observed at workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78;
patch notes read, no pin adoption or execution.
Scope: Li_32--Li_36, additive to Links, preserving all existing goals.

## Scope and normalization

Keep all hypotheses of URH_RIESZ_LAGUERRE.md. For Li_32--Li_33
add the hypothesis that the corrected completion term C(s) extends
holomorphically to Re(s)>kappa for some 0<kappa<1/2, with the
same O((1+|Im s|)^(1+epsilon)) growth on closed vertical strips
inside this enlarged half-plane. Set theta=(kappa+1/2)/2.
For primitive Dirichlet completions this holds for kappa=1/4,
theta=3/8, from the explicit gamma and pole corrections of Li_25.
No such extension is presumed for arbitrary objects merely because
their zero predicates occur in the universal family U. Exact
analytic coverage of U remains an explicit separate requirement.

Use the actual log-derivative coefficients lambda_L(n), principal
pole order r_L, King weight 1<=W_c(n)<=2,
0<=W_c(n)-1<=n^(-2), and
    E_c(s)=sum_(n>=2) lambda_L(n) W_c(n)n^(-s)-r_L/(s-1),
    K(s)=2/[s(s+1)(s+2)].
Keep the twice-smoothed discrepancy S_c(x) and its Mellin
transform K(s)E_c(s) from Li_28. Let F be the exact nonzero
entire order <=1 completion, with strip and reflected zero set.
Let beta=max(1/2,sup Re rho), with beta=1/2 for the empty set.
Let delta=beta-1/2. All zero sums below run over distinct zeros
with multiplicity m_rho explicitly included.

## Li_32 -- absolutely convergent zero expansion and sharp exponent

Hadamard factorization, with subtraction at the safe center 2,
gives the locally normally convergent regularized expansion
    F'(s)/F(s)=F'(2)/F(2)
        +sum_rho m_rho[(s-rho)^(-1)-(2-rho)^(-1)].
This includes a possible zero at 0, with its ordinary multiplicity.
The summability sum_(rho != 0) m_rho/|rho|^2<infinity follows
from the order <=1 condition. Jensen gives
N_F(T)=O_epsilon((1+T)^(1+epsilon)) counting multiplicities.

Separate the zero set Z_k={rho: Re rho>=kappa}. Write
    E_c(s)=H_c(s)
        -sum_(rho in Z_k) m_rho[(s-rho)^(-1)-(2-rho)^(-1)],
where H_c is obtained from the completion correction, the
bounded King perturbation of Li_27, the constant reference value,
and the regularized sum over the remaining zeros. H_c is
holomorphic on Re s>kappa. On theta<=Re(s)<=2 the remaining
zeros are separated horizontally by theta-kappa. Splitting
their regularized sum into |rho|<=2|s| and its complement
gives H_c(s)=O_epsilon((1+|Im s|)^(1+epsilon)) for 0<epsilon<1.
The constant is uniform in admissible King codes c, using the
uniform bound on the perturbation from Li_27.

On the safe line Re s=2 the sum of absolute values of the
regularized terms over Z_k obeys that same growth bound:
for |rho|<=2|s| use Re rho<=1 and |2-rho|>=1; for larger
|rho| use O(|s-2|/|rho|^2) and the zero-counting estimate.
Consequently multiplication by K(s) yields an integrable
majorant on this line. Absolute Fubini permits termwise
Mellin inversion of the Z_k sum, without shifting a contour
through the unknown zeros.

For rho in Z_k the rational inverse Mellin integral is exactly
    (1/(2 pi i)) integral_(2-i infinity)^(2+i infinity)
       x^s K(s)[1/(s-rho)-1/(2-rho)] ds
      = K(rho)x^rho
        +sum_(q in {0,-1,-2}) b_q x^q
            [1/(q-rho)-1/(2-rho)],
where b_0=1,b_(-1)=-2,b_(-2)=1 are the residues of K.
This follows by elementary rational residues (or convolution
of the Mellin kernels). It holds for x>=1; continuity covers x=1.
The extra three coefficients summed over rho are absolutely
summable, since the bracket is O(|rho|^(-2)) at large height
and no rho in Z_k equals 0,-1,-2. Their total contribution is
O(1) uniformly in x>=1. The H_c Mellin integral can be moved
from 2 to theta: the growth bound times K gives integrable
O((1+|Im s|)^(-2+epsilon)) on vertical lines and vanishing
horizontal integrals. It contributes O(x^theta).

Thus the exact asymptotic expansion is
    S_c(x) = -sum_(rho in Z_k) m_rho K(rho)x^rho
                 + O_L(x^theta).
All implied bounds here are uniform in c for the fixed object
and selected kappa. The series converges absolutely for
every x>=1: the coefficients
    k_rho=m_rho K(rho)=2m_rho/[rho(rho+1)(rho+2)]
are summable in absolute value, by the zero count and the
third-power denominator (and the finite set of low zeros).
In particular
    sum_(rho in Z_k, |Im rho|>Y)|k_rho|
      = O_(L,epsilon)(Y^(-2+epsilon)), Y>=2.
The expansion gives the unconditional exact endpoint
    S_c(x)=O_L(x^beta)
for objects in the enlarged analytic scope. No upper bound
beta<1 or beta=1/2 follows from it. Conversely the Mellin
argument of Li_28 excludes zeros with Re rho>a if S_c=O(x^a),
a>=1/2. In particular RH is equivalent to S_c=O(sqrt(x)).
This removes the epsilon loss in the forward smoothed bound
but not the arithmetic zero-exclusion problem.

## Li_33 -- boundary spectrum and sharp mean-square constant

Put g_c(t)=e^(-beta t) S_c(e^t) and
    B_beta(t)=-sum_(Re rho=beta) k_rho e^(i Im(rho)t).
By absolute summability and dominated convergence,
    g_c(t)=B_beta(t)+o(1), t->infinity,
uniformly in c. The terms with Re rho<beta decay individually
and have a common summable majorant. The remainder is
O(e^(-(beta-theta)t)). If beta is not attained, B_beta=0.
For any finite zero-height cutoff Y the tail of the boundary
series is uniformly O(Y^(-2+epsilon)). Distinct zeros on the
same vertical line have distinct ordinates, so the exact
boundary energy is
    M_beta=sum_(Re rho=beta)|k_rho|^2.
The mean-square limit is
    lim_(T->infinity) (1/T) integral_0^T |g_c(t)|^2 dt
      = M_beta.
Indeed for a finite sum of exponentials, all cross-frequency
integrals divided by T tend to zero; then use the uniform
summable-tail bound. The o(1) remainder changes the mean
by o(1). Uniformity in c follows from the uniform remainder.
For the boundary series itself convergence of the mean-square
also holds uniformly over translated intervals [A,A+T]:
each cross-frequency integral is at most 2/|gamma-gamma'|,
independent of A. This yields a positive lower bound over
every sufficiently long fixed-length sliding interval when
M_beta>0, also for g_c on sufficiently late intervals.

At beta+epsilon, Li_28 gives finite I_c(beta+epsilon), and the
Abelian mean identity (Tonelli and the preceding Cesaro limit)
gives the exact renormalized boundary law
    lim_(epsilon->0+) 2 epsilon I_c(beta+epsilon) = M_beta.
If M_beta>0 then I_c(beta)=infinity. If M_beta=0 no inference
on convergence or divergence of I_c(beta) is made.

Define the critical truncated energy
    Q_c(X)=integral_1^X |S_c(x)|^2 x^(-2) dx.
Under RH, beta=1/2 and all nontrivial zeros are included;
therefore
    lim_(X->infinity) Q_c(X)/log X
      = sum_rho 4 m_rho^2/|rho(rho+1)(rho+2)|^2.
The sum may be zero for a zero-free completion. The constant
is independent of the King code. Moreover
    Q_c(X)=O(1+log X) iff RH,
    Q_c(X)=O((1+log X)^k) for some finite k>=0 iff RH.
For the converses, write q(T)=Q_c(e^T); Tonelli gives
    I_c(1/2+epsilon)
       = 2 epsilon integral_0^infinity e^(-2 epsilon T)q(T)dT
in extended nonnegative quantities. Any such polylogarithmic
bound yields finite energies for all epsilon>0 and then Li_28.
The forward implication uses the explicit expansion.
Equivalently I_c(1/2+epsilon)=O(1/epsilon) as epsilon->0+
(the forward assertion follows from Q=O(log X), the reverse
also follows from Li_28). The sharp logarithmic law is an
endpoint consequence, not merely a reformulation using
an encoded zero predicate.

If beta>1/2 and is attained, then for every large X
    Q_c(X) is bounded above and below by positive multiples
    of X^(2 beta-1).
Use the uniform sliding-window lower bound on |g_c|^2 for
the last fixed-length interval before T=log X and the positive
exponential weight e^((2 beta-1)t). The upper bound follows
from g_c bounded. If beta>1/2 is not attained, g_c->0 implies
Q_c(X)=o(X^(2 beta-1)); Li_28 still gives the critical
exponential limsup threshold, but this case provides no
positive constant or convergence claim at beta itself.

Finally, by |S_c(x)-S(x)|<=B_L=sum |lambda_L(n)|/n^2,
    |sqrt(Q_c(X))-sqrt(Q(X))|<=B_L
for all X>=1. This follows by the reverse triangle inequality
in L2([1,X], x^(-2)dx). Hence the energy criteria and critical
constant do not depend on King deformation, although the
deformation retains the exact arithmetic source.

## Li_34 -- explicit finite positive critical Gram kernel

For real u,v>=1 and X>=1 let
    P_X(u,v) = integral_1^X x^(-2)
       (1-u/x)_+^2 (1-v/x)_+^2 dx.
This is a positive semidefinite kernel on real positive inputs,
being a Gram of real functions in L2([1,X],x^(-2)dx).
If m=max(u,v)<=X, a substitution y=1/x gives
    P_X(u,v)=integral_(1/X)^(1/m) (1-u y)^2(1-v y)^2 dy.
If m>X, P_X=0. Thus it is an explicit degree-five primitive
evaluated at two endpoints, not an unknown analytic kernel:
    F_uv(y)= y-(u+v)y^2
       +(u^2+4uv+v^2)y^3/3
       -uv(u+v)y^4/2+u^2v^2 y^5/5.
The diagonal and the infinite-cutoff kernel are
    P_X(n,n)=(1-n/X)^5/(5n), n<=X,
    P_infty(u,v)=(1/m)(1/3-a/6+a^2/30),
       m=max(u,v), a=min(u,v)/m.
(The latter is obtained by integration on [0,1/m].)

Define the finite complex signed arithmetic measure
    nu_X = sum_(2<=n<=X) lambda(n)W_c(n) delta_n
              - r_L 1_[1,X](u) du.
Then the exact critical energy identity is
    Q_c(X)= integral integral P_X(u,v) dnu_X(u)
                                    d(conjugate nu_X)(v).
Finite Fubini proves this identity from the literal S_c.
For a_n=lambda(n)W_c(n), the expanded form is
    D_c(X)=sum_(2<=n<=X) |a_n|^2 P_X(n,n),
    O_c(X)=sum_(2<=m,n<=X,m!=n) a_m conjugate(a_n) P_X(m,n)
           -2 Re [r_L sum_n a_n integral_1^X P_X(n,u)du]
           +r_L^2 integral_1^X integral_1^X P_X(u,v)dudv,
    Q_c(X)=D_c(X)+O_c(X)>=0.
The off-diagonal expression is real by conjugate symmetry.
All terms and the continuous principal subtraction are explicit.
This is an actual arithmetic Gram identity, not merely the
unweighted King moment positivity of Li_02. The PSD property
provides nonnegativity, not the upper cancellation estimate.

## Li_35 -- unconditional Dirichlet diagonal, sharp open cancellation

For a fixed primitive Dirichlet character chi of conductor q,
lambda(n)=Lambda(n)chi(n). From the classical PNT theta(x)~x
and partial summation,
    sum_(p<=X) (log p)^2/p ~ (1/2)(log X)^2.
For completeness, write this sum as the Stieltjes integral
of (log t)/t against theta(t), and integrate by parts using
theta(t)=t+o(t). The leading integral is (log X)^2/2;
the error is o((log X)^2) after splitting at a fixed large t.
Prime powers with exponent >=2 contribute a bounded amount
to sum Lambda(n)^2/n, since sum_p (log p)^2/(p(p-1))<infinity.
Removing primes dividing fixed q likewise has bounded effect.
The fixed conductor restriction is essential for the following
asymptotic (the finite omitted prime set is held fixed).

King weight variation changes this diagonal by O(1), since
0<=W_c^2-1<=3/n^2 and sum (log n)^2/n^3<infinity.
The factor (1-n/X)^5 changes the sum by O(log X):
use 0<=1-(1-n/X)^5<=5n/X and
sum_(n<=X) Lambda(n)^2 <= (log X) sum_(n<=X)Lambda(n)
= O(X log X), by the classical Chebyshev bound.
Consequently, uniformly in c for each fixed chi,
    D_(chi,c)(X) = (1/10)(log X)^2 + o((log X)^2).
For the standard classical input see the Chebyshev-function
PNT, https://mathworld.wolfram.com/ChebyshevFunctions.html .
The diagonal calculation and following equivalences are derived here.

Combining Li_33 and Li_34, the exact new arithmetic target is
    GRH_chi iff
      O_(chi,c)(X) = -(1/10)(log X)^2 + o((log X)^2).
Proof of the reverse: this asymptotic and the unconditional
diagonal give Q_c=o((log X)^2), sufficient by Li_33.
Forward: GRH yields Q_c=O(log X), so subtract the diagonal.
A simpler sufficient and necessary (but weaker asymptotic)
bound is
    O_(chi,c)(X) <= C_chi(1+log X)^2 for all X>=1.
Indeed this upper bound with the diagonal proves Q_c=O(log^2 X);
the reverse follows under GRH. The sharp leading cancellation
above is then also forced by the exact critical law.

This isolates actual prime-coefficient cross correlations,
with the required principal centering, as the remaining
arithmetic task. Bounding just the positive diagonal cannot
prove that upper bound. In particular a prime-only uncentered
Gram positivity claim cannot replace the principal subtraction.
No RH, GRH or new fixed-conductor zero-free region is proved.

## Li_36 -- unconditional averaged arithmetic bound and its limitation

For a prime modulus q>X>=2 and all q-1 Dirichlet characters mod q,
consider the uncentered smoothed prime sum
    U_chi(x)=sum_(2<=n<=x) Lambda(n)chi(n)W_c(n)(1-n/x)^2,
    1<=x<=X.
Every n<=X is a unit modulo q; distinct n,m in this interval
are distinct residues. Orthogonality gives the exact identity
    (1/(q-1)) sum_chi integral_1^X |U_chi(x)|^2 x^(-2)dx
          = D_all,c(X),
where D_all,c is the diagonal of Li_35 with chi=1. For
q prime all nonprincipal characters are primitive and their
corrected discrepancy equals U_chi. Removing the nonnegative
uncentered principal energy therefore gives the unconditional
bound, uniform for q>X and admissible c,
    (1/(q-2)) sum_(chi!=principal) Q_(chi,c)(X)
      <= ((q-1)/(q-2)) D_all,c(X)
      = O((1+log X)^2).
For q>=3 Markov gives that the fraction of these nonprincipal
characters with energy exceeding A(1+log X)^2 is at most
C/A, with an absolute constant uniform in c and q>X.
This is an unconditional *varying-conductor* arithmetic
energy estimate at the GRH-sufficient polylogarithmic scale.
It does not control any one fixed character at all cutoffs.

For a fixed arbitrary modulus q>=2 and unit residue a define
    V_a(x)=sum_(2<=n<=x, n=a mod q)
         Lambda(n)W_c(n)(1-n/x)^2
            - (1/phi(q)) integral_1^x (1-u/x)^2du.
The corrected character sums
    S_chi^(q)(x)=sum_(2<=n<=x) Lambda(n)chi(n)W_c(n)(1-n/x)^2
                  -1_(chi principal) integral_1^x (1-u/x)^2du
are their finite character Fourier transforms.
Orthogonality yields exactly
    (1/phi(q))sum_chi integral_1^X |S_chi^(q)(x)|^2 x^(-2) dx
        = integral_1^X sum_(a unit mod q)|V_a(x)|^2 x^(-2)dx.
Each imprimitive chi differs from its inducing primitive
character only at prime powers with primes dividing q; their
total smoothed contribution is O_q(1+log x). The principal
subtractions agree because the principal conductor is 1.
The corresponding difference has uniformly bounded critical
L2 norm in X, since integral_1^infty (1+log x)^2 x^(-2)dx
is finite. The critical energy criteria therefore transfer
exactly between the imprimitive and inducing primitive sums.

It follows that, for fixed q, GRH for all primitive characters
of conductor dividing q (including zeta) is equivalent to
    integral_1^X sum_(a unit mod q)|V_a(x)|^2 x^(-2)dx
                     = O_q((1+log X)^2).
It is then O_q(1+log X) by Li_33 and the finiteness of the
character family. The converse uses nonnegativity and the
finite-family identity to bound each character's energy.
This gives a literal arithmetic variance target: prove the
fixed-modulus bound, not a limit with q moving beyond X.
The obstruction is collisions of distinct integers in one
residue class at fixed modulus; orthogonality alone cannot
remove them. The q>X average does not imply the fixed q bound.

## Remaining frontier and completion signal

The exact sharp energy and Gram kernel are now derived on paper.
The strongest new direct arithmetic target in the primitive
Dirichlet sector is
    KINGS_URH_FIXED_MODULUS_CRITICAL_GRAM:
       for every fixed modulus q>=2 and X>=2, the preceding
       centered integrated residue-class variance is
       O_q((1+log X)^2).
Equivalently one can prove the fixed-character centered
off-diagonal upper bound of Li_35. A proof of either would
establish all primitive Dirichlet GRH, including RH, but is
not presently supplied. Universal RH additionally needs
appropriate log-derivative and exact analytic coverage of
every intended completed L-object; a Dirichlet-only result
cannot silently be promoted to URH.

KINGS_URH_CRITICAL_GRAM_CHAIN_PREPARED_B_TIER is the
scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native pass, final
certification, database admission or binary publication.

## Successor compact prime-window chain

[Li_37–Li_41](URH_LOCAL_PRIME_WINDOW.md) localizes the arithmetic obstruction to one compact prime-only B-spline test per fixed character. It also derives an unconditional larger conductor average. The fixed-character estimate and universal analytic coverage remain open.
