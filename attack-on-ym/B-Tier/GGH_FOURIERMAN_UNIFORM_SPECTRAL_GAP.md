# GGH_FOURIERMAN_UNIFORM_SPECTRAL_GAP

B-Tier mathematical derivation, positive GGH-sector research direction.
Preserve the frozen GGH root in endpoints/GGH_ENDPOINT.txt, the canonical
NSE obstruction axiom in AttackOnYM/Axioms.lean, the existing conditional
YM capstones, the provider revision and the parent MMSM goal.
This file uses a new critical calibrated tangent norm on T³; it does not
claim a uniform equivalence to the original high-order Hilbert norm.
No new research axiom or Lean execution. All new conclusions are about
the auxiliary GGH graph or its explicitly defined singlet quantization
unless physical Yang-Mills identification is separately provided.

## 1. Exact critical heat graph (B33)

On the unit three-torus let A=-P Delta be the positive Stokes operator
on real mean-zero solenoidal L². Denote by Hdot^s the homogeneous Hilbert
scale with norm ||A^(s/2)v||_2, using completion for negative s. There is
no spatial zero mode. Fix nu>0 and T in (0,infinity). Set

    X = H¹(0,T;Hdot^(-1/2)) intersect L²(0,T;Hdot^(3/2)),
    Y = Hdot^(1/2) direct-sum L²(0,T;Hdot^(-1/2)).

Use calibrated Hilbert norms

    ||v||_X² =
      nu ||v(T)||_(1/2)²
      + integral_0^T (||v_t||_(-1/2)²+nu²||v||_(3/2)²) dt,
    ||(a,f)||_Y² = nu ||a||_(1/2)²+integral_0^T ||f||_(-1/2)² dt.

The trace into Hdot^(1/2) is continuous by the Hilbert-scale trace
theorem (or finite Fourier expansion and completion). For each fixed
nu,T these norms are equivalent to the corresponding intersection and
product norms. Poincare on mean-zero fields controls the lower-order
part of H¹ in time. No uniform equivalence as T approaches zero is
asserted for an unweighted alternative norm.

Let L0 v=(v(0),v_t+nu A v). Modewise expansion and integration of the
cross term give exactly

    ||v||_X² = nu||v(0)||_(1/2)²+
                 integral ||v_t+nu A v||_(-1/2)²
              = ||L0 v||_Y².                        (G1)

Indeed the cross term is
nu (||v(T)||_(1/2)²-||v(0)||_(1/2)²). The identity extends from smooth
finite Fourier sums by Hilbert trace/completion. The solution of each
linear heat-mode ODE for the given initial coefficient and L² forcing
is unique. Truncating arbitrary target data and using (G1) gives a Cauchy
sequence in X and an exact inverse. Thus L0 is an onto Hilbert isometry.

Expansion of the trace identity over [t,T] gives the further inequality

    sup_t nu ||v(t)||_(1/2)² <= ||v||_X².              (G2)

The same construction works for T=infinity, omitting the terminal
term: the trace-norm square has integrable derivative and an integrable
value, hence its limit is zero. This uses the positive Stokes floor
on the torus. The Fourier-mode construction of the inverse works in
the infinite-time Hilbert spaces as well.

## 2. Fourierman action and bounded perturbation (B34)

Let B(u,v)=P((u.grad)v). The periodic embeddings Hdot¹ into L6 and
Hdot^(1/2) into L3, together with Holder and duality, give

    ||B(u,v)||_(-1/2) <= C ||u||_1 ||v||_1.

All constants C may change and depend on the fixed spatial normalization,
not on nu, T or the trajectory. The Leray projection is bounded on the
Hilbert scale; the mean-zero property of B follows by periodic divergence
integration. For the linearized perturbation C_u v=B(u,v)+B(v,u) the
same inequality holds after changing C. Interpolation gives

    ||v||_1² <= ||v||_(1/2) ||v||_(3/2).

Define F(u)=nu^(-3) integral_0^T ||u||_1^4 dt,
which is the Fourierman action nu^(-3) integral ||grad u||_2^4.
For v in X put y=nu||v||_(1/2)², w=nu²||v||_(3/2)²,
alpha(t)=nu^(-3)||u(t)||_1^4. The nonlinear bound implies

    ||C_u v||_(-1/2)² <= C sqrt(alpha y w).

Consequently, Cauchy-Schwarz, (G2) and the definition of the X norm give

    ||C_u v||_L²² <= C F(u)^(1/2) (sup y integral w)^(1/2)
                   <= C F(u)^(1/2)||v||_X².          (G3)

For u,v in X this also proves the bounded bilinear estimate
||B(u,v)||_L² <= b_nu||u||_X||v||_X with b_nu=C nu^(-3/2)>0:
interpolate each L4_t Hdot¹ norm as above. In particular
F(u)^(1/4) <= C nu^(-3/2)||u||_X, and F^(1/4) is a Lipschitz
seminorm in the calibrated X space by Minkowski.

The critical nonlinear graph N(u)=(u(0),u_t+nu Au+B(u,u))
is a continuous quadratic polynomial X->Y, hence smooth. Its derivative
is L_u v=L0 v+(0,C_u v). Thus for any u with F(u)<=M,

    ||L_u|| <= 1+C M^(1/4).                          (G4)

The background u need not itself solve NSE for any of the derivative
estimates. In particular they apply along certificate-time trial paths.

## 3. Uniform inverse tangent bound (B35)

Write f=v_t+nu Av+C_u v. In the Hdot^(1/2) energy identity,

    (1/2)y' + w
      = nu <f-C_u v,Av>_(-1/2)
      <= ||f||_(-1/2) sqrt(w) + C alpha^(1/4)y^(1/4)w^(3/4).

The Hilbert-scale identity is justified by finite-mode approximation
and integrable dual products. Young's inequality absorbs one half
of w and yields

    y'+w <= 2||f||_(-1/2)² + C alpha y.

Multiplying by the integrating factor exp(-C integral_0^t alpha)
gives

    sup_t y(t) <= 2 exp(C M)||L_u v||_Y²,
    integral_0^T w(t)dt <= 2 exp(C M)||L_u v||_Y².

Using these two bounds in (G3) before its final inequality proves

    ||C_u v||_L² <= C M^(1/4) exp(C M)||L_u v||_Y.

By (G1) and the triangle inequality, there exist constants C1,C2>0,
independent of nu,T,u, such that

    ||v||_X <= K(M)||L_u v||_Y,
    K(M)=1+C1 M^(1/4) exp(C2 M).                     (G5)

This is the lower singular-value estimate. Surjectivity is independent
of a nonlinear NSE existence assertion. Partition [0,T] into finitely
many slabs on which the integral of alpha is at most a fixed m0'>0
chosen so that C(m0')^(1/4)<1. This is possible by absolute continuity
and finiteness of the integral. The perturbation of L0 is a strict
contraction in inverse-graph coordinates on each slab by (G3).
Solve there by the convergent Neumann series, prescribing the initial
trace from the preceding slab and restricting the same forcing.
Concatenate the finite number of path segments with their matching
Hdot^(1/2) traces. This gives a path in X with the desired global
linearized equation and initial trace. Uniqueness follows from (G5).
For T=infinity, the last slab can be the infinite tail of small action.

Therefore L_u is boundedly invertible and ||L_u^(-1)||<=K(M).
Both domain and target Gram operators satisfy the uniform lower bound

    L_u* L_u >= delta(M) I_X,   L_u L_u* >= delta(M) I_Y,
    delta(M)=K(M)^(-2)>0.                            (G6)

This derives the critical-space action-section tangent gap on every
finite action section, without assuming the universal GGH target.
The original frozen high-s spaces require an explicit norm/calibration
adapter to import this exact numerical floor; the critical space is
a separate native-compatible analytic construction, not a renaming.

## 4. Finite tangent Gram floor and GGH sections (B36)

Let r be any target residual in Y and G=L_u L_u*. Define the packet
score P(r,h)=||r||²-||r-L_u h||²-||h||² for h in X.
Completion of squares gives the maximizer
h*=(I+L_u*L_u)^(-1)L_u*r and the exact supremum

    sup_h P(r,h) = <r,G(I+G)^(-1)r>
                 >= eta(M)||r||²,
    eta(M)=delta(M)/(1+delta(M))=1/(1+K(M)²).

If P_m are nested finite-rank orthogonal tangent projections strongly
converging to the identity, P_m h* converges in X, so by continuity
its packet score eventually exceeds eta(M)||r||²/2 for r nonzero
(and zero is immediate). This includes temporal basis truncations;
a spatial-only projection is not generally finite rank. The required
m may depend on u,r. We do not assert norm convergence of finite-rank
projections or a single finite library for every residual.

One can also obtain the original spectral-cell form directly.
G_m=L_u P_m L_u* increases strongly to G. For fixed r, strong
convergence of resolvents yields
<r,G_m(I+G_m)^(-1)r> >= eta(M)||r||²/2 eventually.
On spectral values lambda<eta(M)/4, lambda/(1+lambda)<=eta(M)/4,
while elsewhere the ratio is <=1. Therefore for some m,

    ||E_{G_m}([eta(M)/4,infinity))r||² >= eta(M)||r||²/4.

This is a literal finite spectral mass floor in the calibrated critical
graph. Its uniformity is conditional on the action budget, not on all
data or an arbitrary unbounded certificate orbit.

## 5. Exhaustion of the regular periodic domain (B37)

For an already global smooth unforced mean-zero periodic NSE trajectory,
F_infinity is finite. To see the large-time part, put
Y(t)=||grad u||² and Z(t)=||Au||². The ordinary energy inequality
gives integral_0^infty Y <= ||u0||²/(2nu). The classical enstrophy
estimate Y'+nu Z<= C nu^(-3)Y³ and Poincare Z>=lambda1 Y imply that
when Y is below the positive threshold determined by
C nu^(-3)Y² <= nu lambda1/2, it decreases exponentially. Integrability
of Y supplies a time strictly below the threshold; a continuity
barrier keeps it there forever. The early smooth finite-time part of
integral Y² is finite. Thus F_infinity<infinity.
This argument assumes global smoothness and does not prove it for
arbitrary initial data. Conversely, an actual finite maximal classical
lifetime must have divergent Fourierman action by the usual enstrophy
continuation argument. The regular trajectories are exhausted by their
finite total action budgets, but the budgets need not be uniform.

For a global regular trajectory the critical path lies in the
infinite-time X space: its forcing -B(u,u) belongs to L² Hdot^(-1/2)
by the bilinear spatial estimate and F_infinity finiteness; apply
the exact heat inverse (G1) with its initial datum, and uniqueness
of the distributional linear heat solution. Hence (G6) can be used
on the infinite-time critical tangent graph for such a trajectory.

## 6. Residual exclusion on bounded sections (B38)

Fix target y=(a,0) in Y. Let r=N(u)-y, F(u)<=M. Since N is quadratic,

    N(u+h)-y = r+L_u h+(0,B(h,h)).

Use the inverse from (G5) and the bounded bilinear constant b_nu in
section 2. Seek h as the fixed point of

    h -> -L_u^(-1)(r+(0,B(h,h))).

If ||r|| <= 1/(8 b_nu K(M)²), this map sends the closed ball of radius
2K(M)||r|| to itself and has Lipschitz constant at most 1/2 there.
Indeed the nonlinear term is at most K b_nu(2K||r||)², and the
difference of quadratic terms is at most b_nu(||h||+||k||)||h-k||.
The zero-residual case is already solved. Completeness and contraction
give an exact graph root with no additional physical premise.

Consequently if y is not in the range of N, every trajectory u in
that action section obeys the positive residual separation

    ||N(u)-y|| >= rho_nu(M),
    rho_nu(M)=1/(8 b_nu K(M)²)>0.                    (G7)

This is an actual exclusion from the image of the section, not
just a sufficient continuation bound.

## 7. Exact auxiliary Gram-gap obstruction (B39)

For an arbitrary seed in X (in particular the Stokes heat seed), define
the critical canonical certificate flow in auxiliary time sigma:

    U'=-L_U*(I+L_U L_U*)^(-1)r/(1+||r||),
    r=N(U)-y.

This is a locally Lipschitz vector field in X: N is quadratic, L is
affine in u, the positive resolvent is norm-bounded by 1, its
difference identity gives local Lipschitz control, and 1/(1+||r||)
is Lipschitz on bounded sets. The singular-value bound
||L*(I+LL*)^(-1)||<=1/2 gives ||U'||<=1/2. Hence any finite
certificate-time endpoint has a strong Cauchy limit in X, and the
local existence theorem restarts there. The flow is global in
certificate time. This does not imply a uniform bound as sigma->infty.

Write R=||r||, Q=G(I+G)^(-1), G=L_U L_U*. Exactly,

    (1/2)(R²)' = -<r,Qr>/(1+R),  ||U'||<=R/[2(1+R)].

If y has no critical graph root, R>0 throughout. If there were a
uniform positive tangent Gram lower bound lambda0 for all sufficiently
large sigma, invertibility of L from section 3 would give
Q>=lambda0/(1+lambda0). Thus R decays exponentially on that tail,
because 1+R<=1+R(0). The velocity bound makes U have finite remaining
length. Its strong limit would solve N(U)=y by continuity,
a contradiction. With lambda(sigma)=inf spectrum(L_U*L_U),

    y not in range(N) => liminf_(sigma->infty) lambda(sigma)=0. (G8)

This is actual lower spectral edge collapse along a subsequence,
not merely degeneration of the lower estimate delta(F(U)).

In fact the whole certificate-time orbit escapes every bounded
action section. Otherwise for some M there exist arbitrarily large
sigma_j with F(U(sigma_j))<=M. By (G3), Minkowski and the speed bound,
F^(1/4)(U(sigma)) is globally Lipschitz in sigma with constant
C nu^(-3/2)/2. Choose a subsequence with disjoint intervals
[sigma_j,sigma_j+1]. On each interval the action is <= a fixed M'
depending on nu,M. The uniform Gram floor on these intervals
implies R decreases by a fixed multiplicative factor strictly
below 1 on each interval, and R is nonincreasing between them.
Thus at the starts of these intervals R tends to zero, contradicting
the positive separation rho_nu(M') of (G7). Hence

    y not in range(N) => F(U(sigma))->infinity.        (G9)

For the authorized literal NSE_B obstruction, choose the fixed
smooth datum and positive nu without global regular solution.
Classical local existence and uniqueness give a finite maximal
lifespan T*. Choose T>T*. There cannot be a critical graph root
on [0,T]. Such a root is in C_t Hdot^(1/2) and L4_t Hdot¹, hence
L4_t L6_x by Sobolev. It is also an energy-class solution with the
correct trace; standard weak-strong uniqueness identifies it on
each shorter classical interval with the maximal smooth solution.
The finite integral of its squared enstrophy on [0,T*] would
contradict the standard H¹ continuation criterion. Equivalently
one can use the classical Prodi-Serrin regularity theorem for the
L4 L6 class. The exact weak-strong uniqueness, trace and continuation
adapters remain to be formalized against the repository's literal
NSE contract. No claim that AX01 is a proved counterexample.

Reference for the standard Prodi-Serrin criterion:
https://www.degruyterbrill.com/document/doi/10.1515/anona-2020-0017/html

Thus (G8) and (G9) are a B-Tier auxiliary spectral consequence of the
selected NSE obstruction, independent of a quantum persistence axiom.
They use certificate time sigma, not the physical Euclidean YM time.

## 8. Gapped adjoint-singlet quantization of each GGH section (B40)

This is a concrete auxiliary quantum model with the compact gauge Lie
algebra built into it, rather than a claim of interacting YM.

Let G be compact connected simple (initially SU(2)), with invariant
positive inner product on g=Lie(G). Complexify X and g. For fixed u,
write K_u=L_u* L_u, lambda_u=inf spectrum(K_u)>0. Let m_ref>0 be a
fixed physical energy calibration, independent of u and T. On the
one-particle Hilbert space K1=X_C tensor g_C define

    h_u=m_ref sqrt(K_u) tensor I_g.

On the symmetric bosonic Fock space define the nonnegative
self-adjoint Hamiltonian H_aux=dGamma(h_u) with vacuum energy zero.
On the n-particle sector it is the sum of h_u acting in the n factors.
The direct sum with its natural self-adjoint domain defines the full
operator. It commutes with the global adjoint G action, so restrict
to the closed globally invariant singlet Fock space H_sing.

The n=1 singlet sector is zero because the simple Lie algebra has no
adjoint fixed vectors. The vacuum is invariant and unique in the
zero eigenspace since h_u has positive lower bound. Every nonvacuum
singlet lies in particle sectors n>=2. Thus its energy is at least
2m_ref sqrt(lambda_u) times its squared norm.

The factor 2 is sharp. For a unit x in X_C and real orthonormal Lie
basis {T_b}, the unit two-particle vector

    Psi_x=(dim g)^(-1/2) sum_b (x tensor T_b) tensor (x tensor T_b)

is symmetric and invariant under the global adjoint action. Its
energy is 2m_ref <x,sqrt(K_u)x>. Taking approximate bottom-spectral
vectors x gives the exact singlet gap

    Delta_aux,sing(u)=2m_ref sqrt(lambda_u)
                     >= 2m_ref/K(M) when F(u)<=M.     (G10)

This supplies a uniformly gapped global gauge-singlet auxiliary
quantization on each action-controlled GGH section. It is not a
construction of the local gauge-invariant physical Yang-Mills QFT.
Global adjoint invariance is weaker than local gauge invariance and
the Gauss-law constraint. The Fock model is a quadratic graph
quantization; its interacting gauge dynamics, locality, Lorentz
covariance and four-dimensional continuum identification are not
established. The scale m_ref is chosen, not derived by dimensional
transmutation.

By (G8), the same family along an obstructed certificate orbit obeys

    liminf_(sigma->infty) Delta_aux,sing(U(sigma))=0.  (G11)

This is a genuine collapse of the explicitly constructed auxiliary
singlet gap, still not physical Yang-Mills gap collapse.

## 9. Two-direction physical Gram receiver (B41 / open O01h)

Assume an actual identified quantum Yang-Mills Hamiltonian H_G>=0
with unique vacuum and nonzero vacuum-orthogonal sector, in a
correct physical energy normalization. For the same m_ref set

    Q_G=H_G(m_ref I+H_G)^(-1)
    Q_aux,u=H_aux,u(m_ref I+H_aux,u)^(-1)

on their nonvacuum sectors (singlet sector for the auxiliary).
These bounded positive contractions have bottom spectral edge
Delta/(m_ref+Delta) whenever the underlying nonvacuum gap is Delta.
Thus the auxiliary singlet lower bound at action M is
eta_aux(M)=2/(K(M)+2).

A physical positive-sector receiver is an isometry J_u from the
nonvacuum auxiliary singlet space into the actual physical nonvacuum
space, with the lower comparison

    J_u* Q_G J_u >= c Q_aux,u, c>0.                  (G12)

Then Q_G has quadratic-form lower bound c eta_aux(M) on this
represented subspace. By concavity of x/(m_ref+x), each represented
unit physical vector in the energy form domain has energy at least

    m_ref c eta_aux(M)/(1-c eta_aux(M))

when 0<c eta_aux(M)<1. For a reducing subspace this is a physical
sector spectral gap. To deduce the full gap the bounded comparison
must provide one uniform lower bound on a norm-dense set of physical
nonvacuum vectors. Individual gapped sections with constants tending
to zero do not imply the full gap; diagonal energies 1/n on l²
already demonstrate that issue.

For the obstruction direction the inequality needed is the opposite
one, uniformly along a subsequence of the obstructed certificate orbit:

    J_sigma* Q_G J_sigma <= C Q_aux,U(sigma), C<infty. (G13)

Together with actual physical isometric admission of the auxiliary
nonvacuum states, (G11) supplies unit physical vectors with Q_G
expectations tending to zero. A strictly positive physical gap
would bound Q_G below by Delta_G/(m_ref+Delta_G)>0, impossible.
Therefore (G13) with the actual physical realization transfers the
auxiliary obstruction to a physical mass-gap obstruction. No inverse
Stokes momentum-to-energy identification, nor identification of
certificate time with physical time, is used.

The open target GGH_YM_BIDIRECTIONAL_PHYSICAL_GRAM_BRIDGE is to
construct such a physically meaningful representation (local gauge
invariance, physical dynamics and normalization) and establish the
appropriate one- or two-sided comparisons. A comparison cannot be
deduced from abstract Hilbert or Lie algebraic isomorphism alone.
The lower bound transfers positive section gaps; the upper bound
transfers an auxiliary vanishing gap. The hypotheses are distinct
and neither follows just from the other.

The frozen goal remains unchanged. This lateral research direction
has derived uniform critical graph coercivity, a critical finite
Gram floor, section residual exclusion, an auxiliary obstruction
liminf, and an exact global singlet auxiliary gap. It has not
closed the actual physical Yang-Mills conjecture or its negation.
No new custom axiom, Lean source, compilation, axiom audit,
certification, database admission or binary publication.
