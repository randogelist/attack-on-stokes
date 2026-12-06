# GGH_YM_POLYNOMIAL_PACKET_COERCIVITY

B-Tier extension of GGH_YM_LOCAL_GAUGE_SINGLET_ADMISSION.md (B42--B47)
and VACUUM_COLOR_LOCALIZATION.md (B27--B28). It strengthens the physical
finite-lattice packet estimates from exponential to polynomial dependence
on the local log-density bound. It also derives a restricted obstruction to
the first-moment comparison and a concrete collective fourth-moment route.
All claims refer to the selected finite SU(2) Kogut-Susskind regulator and
round S³ link metric (or fixed equivalent convention). No new custom
axiom, Lean compilation, provider-pin change, or parent goal change.

## 1. Local vacuum averaging (B48)

Use the actual ground state Omega_h and probability mu_h=Omega_h² dHaar,
with c_h=g_h²/(2h), K_h=H_h-E0_h. Retain the on-paper B27 estimate
and its conditional density consequence B28:

    |log rho_l(q|W)-log rho_l(q'|W)| <= B_h d(q,q'),
    B_h=C_G/min(1,g_h²).

Here W fixes all other link variables, and rho_l is normalized relative
to Haar. Constants C_G>0 and c_G>0 can change between estimates and
depend only on the group metric and the fixed local plaquette stencil.

For r<=r0, a sufficiently small fixed geometric radius, let A_r be the
normalized Haar ball-average operator on S³. Haar balls have the same
volume at every center, and their membership relation is symmetric.
For any nonnegative measurable H and conditional density rho with
log-Lipschitz bound B, Fubini gives

    integral A_r H(q) rho(q)dq
      = integral H(y) A_r rho(y)dy
      <= exp(B r) integral H(y) rho(y)dy.               (P1)

Take r_h=r0'/(1+B_h), where 0<r0'<=min(r0,1).
Then B_h r_h<=1. All local estimates of ball averages transfer to
conditional vacuum integrals with a fixed factor exp(-1).
This uses only one link at a time, not exponential comparison of the
joint k-link density. Conditioning on a selected chord with the other
links fixed is equivalent to conditioning on its fundamental holonomy,
because their relation is a left/right translation, possibly with
inversion, an isometry of round SU(2). This is B43's construction.

## 2. Quadratic jet coercivity (B49)

Write a unit quaternion q=(a,v) in S³, v in R³, and consider the
single-fiber quadratic polynomial

    F(q)=m |v|² + 2 b.v + d,

where m,d are complex and b in C³. First take real coefficients; complex
estimates follow by summing those for real and imaginary parts.
For tangent w=(alpha,z) at q, so a alpha+v.z=0,

    grad_S F = 2 P_T(0,m v+b),
    Hess_S F[w,w] =
       2m |z|² - 2 v.(m v+b) |w|².                      (P2)

These identities follow by projecting the ambient gradient and subtracting
the radial gradient times the second fundamental form. The constant d
does not enter either derivative.

If a!=0 and grad_S F=0, then (0,m v+b) is parallel to q, which implies
m v+b=0. If Hess_S F also vanishes, a nonzero tangent direction with
z!=0 forces m=0 and hence b=0. If a=0, then |v|=1 and grad_S F=0
implies b=t v. Evaluate the Hessian on (1,0) and on (0,z) with z
unit and orthogonal to v: the values are -2(m+t) and -2t, respectively.
Thus simultaneous vanishing again forces m=t=0. By compactness of S³
times the unit coefficient sphere, and homogeneity, there is c_G>0 with

    |grad_S F|²+||Hess_S F||_HS² >= c_G (|m|²+|b|²)     (P3)

uniformly q. The intrinsic derivatives of orders one through three
are bounded above in norm by C_G (|m|²+|b|²)^(1/2).

Use geodesic normal coordinates z in the tangent ball of radius r.
Parallel transport the gradient at exp_q z back to q. Its Taylor
expansion is grad F(q)+Hess F(q)z+O(|z|² (|m|²+|b|²)^(1/2))
with uniform error. Under normalized Euclidean ball integration, the
constant and linear parts are orthogonal; the mean squared linear
part is r²||Hess F(q)||_HS²/5, since the tangent dimension is three.
The geodesic Haar density relative to Euclidean measure is a fixed
bounded positive factor for r<=r0, using the round sphere Jacobian
(sin |z|/|z|)². Using |A+E|²>=|A|²/2-|E|², choose r0 small enough
to absorb the O(r⁴) squared remainder into (P3). This proves

    A_r (|grad F|²)(q) >= c_G r² (|m|²+|b|²).            (P4)

There is also a local variance estimate: for every complex constant d0,

    A_r (|F-d0|²)(q) >= c_G r⁴ (|m|²+|b|²).             (P5)

For completeness, write the Taylor expansion of F in normal coordinates
as F(q)+grad F(q).z+(1/2)Hess F(q)[z,z]+O(|z|³||coeff||).
The variance of the degree-two Taylor polynomial in the normalized
Euclidean ball is the sum of the variances of the odd linear part
and even quadratic part. The linear variance is r²|grad F(q)|²/5.
The covariance norm of the quadratic part is a positive definite
quadratic form on symmetric Hessians, times r⁴, since a quadratic
homogeneous polynomial constant on an open ball is identically zero.
This gives a fixed positive multiple of r²|grad F|²+r⁴||Hess F||².
The centered remainder has L² norm O(r³||coeff||), and the same
squared triangle estimate absorbs it for r0 small. The result holds
for any constant d0 by the variance minimum over constants.
Comparing Euclidean to Haar ball integrals proves (P5).

Applying (P1) to (P4) and (P5) with r=r_h gives the actual conditional
one-link bounds

    E[|grad_l F|² | W] >= c_G r_h² (|m|²+|b|²),
    Var(F | W) >= c_G r_h⁴ (|m|²+|b|²).                (P6)

No restriction on the conditioned coefficients m,b is needed.
The same reasoning applies to the vector coordinate v(q):
the trace of Dv Dv*=I_3-vv^T is >=2 everywhere. Its first-order Taylor
polynomial has vector variance >=2r²/5 and remainder O(r²) in norm.
Consequently, for every constant vector b0 in C³,

    E[|v-b0|² | W] >= c_G r_h².                        (P7)

P7 follows by local averaging on the chord and P1, and is not a claim
of a uniform positive lower bound for each individual scalar-coordinate
variance. For fixed b0 complex, its imaginary part cannot reduce the
real vector variance.

## 3. Polynomial covariance and physical energy floor (B50)

Retain the B43--B45 gauge-invariant polynomial for symmetric complex
M on k selected fundamental chords:

    f_M = sum_(i,j) M_ij v_i.v_j.
    b_i = sum_(j!=i) M_ij v_j,
    S_h(M) = sum_i (|M_ii|²+E_mu |b_i|²).

Conditioning on every link except chord i gives exactly the polynomial
in section 2 with m=M_ii and b=b_i. The other selected holonomies
do not involve chord i. Thus (P6) gives, after summing and integrating,

    E_mu Gamma_h(f_M) >= c_G r_h² S_h(M).               (P8)

All tree-link derivatives omitted here are nonnegative contributions.
The pointwise Cauchy-Schwarz inequality, using |v_i|<=1, yields

    |f_M|² =
      |sum_i v_i.(M_ii v_i+b_i)|²
      <= k sum_i |M_ii v_i+b_i|²
      <= 2k sum_i (|M_ii|²+|b_i|²).

In particular

    Var_mu(f_M) <= 2k S_h(M).                           (P9)

For the covariance lower bound, choose any j!=i and condition on all
links except chord j. Then b_i=M_ij v_j+b_i_rest, with b_i_rest fixed.
Equation (P7) gives E_mu |b_i|²>=c_G r_h² |M_ij|² (immediate if
M_ij=0; otherwise divide by M_ij). Taking the maximum over j and
bounding it below by the average gives, also for k=1,

    S_h(M) >= c_G r_h² ||M||_F²/k.                     (P10)

For each i, the law of total variance gives
Var_mu(f_M)>=E_mu Var(f_M | all links except i).
Average these k inequalities and apply (P6) to obtain

    Var_mu(f_M) >= c_G r_h⁴ S_h(M)/k
                >= c_G r_h⁶ ||M||_F²/k².              (P11)

Also Var_mu(f_M)<=k²||M||_F² since |f_M|<=sum_ij |M_ij|.
Hence the actual vacuum covariance C_h=I_h*I_h from B45 has polynomial
bounds

    c_G r_h⁶/k² I <= C_h <= k² I.

In particular no exponentially small covariance lower bound is
necessary for this finite-degree polynomial packet class.

For I_h M=(f_M-E_mu f_M)Omega_h, the exact ground-state transform
(B13) and (P8)--(P9) give the strengthened form-energy bound

    <I_h M,K_h I_h M>/||I_h M||²
      >= c_G c_h r_h²/k    (M!=0).

Equivalently the covariance-whitened isometry J_h=I_h C_h^(-1/2)
has actual compressed physical Hamiltonian

    A_h=J_h* K_h J_h >= c_G g_h²/[h k(1+B_h)²] I.       (P12)

Here constants absorb r0'² and the factor 1/2 in c_h.
When 0<g_h²<=1, B_h=C_G/g_h² gives

    A_h >= c_G g_h^6/(h k) I.                          (P13)

This bound is independent of lattice volume. It is a restricted
form-energy floor, not the spectral gap of the physical Hamiltonian.

## 4. Improved physical second-moment receiver (B51)

The polynomial covariance bound gives ||C_h^(-1/2)||<=C_G k r_h^(-3).
Let L_h be the number of distinct links in the supports of the k
fundamental loops. As in B46, each such loop uses each tree link
at most twice and each chord once; its first and second invariant
derivatives in a given direction are bounded by fixed group constants.
The ground-state transformed generator is
    T_h f=-sum_l Delta_l f-2 sum_l grad_l log Omega_h . grad_l f.
Thus ||K_h I_h M||<=C_G c_h L_h k (1+B_h)||M||_F.
Consequently

    ||K_h J_h|| <= D_h^max := C_G c_h L_h k² r_h^(-4).

The constants absorb the fixed factor between r_h^(-1) and 1+B_h.
No bound on L_h under continuum refinement is assumed.

Let alpha_h=c_G c_h r_h²/k from P12. The two-moment sandwich B46
then gives an explicit polynomial lower bound for the compressed
bounded spectral operator, for any reference energy m_ref>0:

    J_h* q(K_h) J_h >=
       alpha_h²/[m_ref D_h^max+(D_h^max)²] I,
    q(x)=x/(m_ref+x).

Indeed, ||A_h||<=||K_h J_h|| and
||(K_h J_h)* (K_h J_h)||<=||K_h J_h||². Invert the resulting upper
bound on m_ref A_h+B_h^(2), and use A_h²>=alpha_h² I in B46.
This bound remains positive at fixed parameters but need not be
uniform when g_h² decreases, k increases, or paths grow. In
particular P12 alone does not give a lower bound on the bounded
spectral operator q(K_h) without controlling spectral leakage.

## 5. Restricted no-go for bare-packet moment matching (B52)

To test the previous first-moment comparison, impose the conditional
weak-coupling scaling law, in fixed length units,

    g_h² comparable to 1/log(h0/h) as h->0.

This is a test of the usual logarithmic scaling regime, not a proof
of that scaling law for a constructed continuum quantum Yang-Mills
theory. It is not a new standing research axiom. P13 then implies

    A_h >= c_G/[h k_h log³(h0/h)] I.                    (P14)

For k_h fixed, or k_h=o(1/[h log³(h0/h)]), every unit vector in
the bare quadratic packet subspace has diverging form energy.
A sequence of such unit vectors with form energy tending to zero
necessarily satisfies h k_h log³(h0/h)->infinity.

On a bounded Fourierman-action GGH section, the B34 operator upper
bound ||L_u||<=1+C M_budget^(1/4) gives an upper bound on the
auxiliary two-particle Ritz operator independent of the regulator.
Thus the B47 uniform upper first-moment comparison to that operator
cannot hold for fixed-dimensional bare Wilson-loop packets under
the test scaling. The same issue excludes a uniform upper energy
comparison to auxiliary soft vectors with energy tending to zero
if k_h remains below the required collective scale.

These conclusions are about this restricted trial class, not
about whether the physical mass gap is zero or positive. Diverging
form energies alone do not rule out a small bounded q(K_h) expectation
due to high-energy spectral tails. The bound also does not apply
without modification to arbitrary higher-degree, smeared, renormalized,
or spectrally filtered observables.

## 6. Coherent rank-one packets and connected fourth moment (B53)

Let x=(x_1,...,x_k) be real with sum_i x_i²=1, and M_x=x x^T.
This is the rank-one GGH two-particle singlet direction in B40.
Its bare physical polynomial is

    V_x=sum_i x_i v_i,
    f_x=|V_x|²=f_(M_x).

Here use the individually normalized centered physical vector
psi_x=(f_x-E_mu f_x)Omega_h/sqrt(Var_mu(f_x)), not the image
J_h M_x of the full covariance-whitened isometry; whitening
need not preserve a rank-one coefficient matrix. For the
obstruction direction a sequence of unit physical vectors
is enough, so this directionwise admission is legitimate.
The covariance positivity from P11 ensures nonzero variance.

Define the connected fourth-to-second moment ratio

    I_h(x)=Var_mu(|V_x|²)/E_mu |V_x|² > 0.

For M_x, the coefficient response satisfies

    S_h(M_x)=sum_i x_i^4
            +sum_i x_i² E_mu |V_x-x_i v_i|²
          >= (1/2) E_mu |V_x|²,

since |A-B|²>=|A|²/2-|B|² and |v_i|<=1.
P8 therefore gives the lower electric form bound
E Gamma_h(f_x)>=c_G r_h² E f_x.

For the upper bound, on a selected chord i we have
grad_i f_x=2 x_i Dv_i* V_x. The coordinate projection has
operator norm <=1 on tangent vectors, so sum_i |grad_i f_x|²
<=4 f_x. For tree links define the explicit dressing overlap

    D_h(x)=1+sum_(tree links l)
                 (sum_(i:l in support(gamma_i)) |x_i|)²,

where gamma_i is the chosen fundamental based loop. An invariant
derivative of v_i in a tree-link direction is bounded by a fixed
group constant when that link occurs, and vanishes otherwise.
The occurrence multiplicity is at most two. Hence the product
and triangle rules give sum_(tree links) |grad_l f_x|²
<=C_G (D_h(x)-1) f_x. Together with the chord bound,

    E_mu Gamma_h(f_x) <= C_G D_h(x) E_mu f_x.

No cancellation of common tree paths is required for this bound;
exact cancellations can improve the dressing estimate.

Therefore the physical first moment of the normalized state has
the explicit sandwich

    c_G c_h r_h² / I_h(x)
       <= E_h(x):=<psi_x,K_h psi_x>
       <= C_G c_h D_h(x) / I_h(x).                     (P15)

In particular I_h(x)<=||x||_1²<=k since 0<=f_x<=||x||_1² and
Var(f_x)<=E f_x²<=||x||_1² E f_x. Thus merely duplicating a finite
packet without enhancing its normalized vacuum fluctuations cannot
evade the lower bound. If a fixed-physical-energy or vanishing-energy
upper comparison holds, the coherent effective support ||x||_1²
must obey the corresponding bound from P15. Under the test law
of section 5, vanishing energy requires
h ||x||_1² log³(h0/h)->infinity.

The ratio can be expressed through a connected fourth cumulant.
The actual gauge-invariant vacuum makes V_x invariant in law under
the global adjoint rotations, so E V_x=0 and E V_x V_x^T=
(E |V_x|²/3) I_3. Put Q2=E |V_x|² and
    Q4_conn=E |V_x|⁴-(5/3) Q2².
The Gaussian fourth moment with the same isotropic covariance is
(5/3)Q2² (three real components). Hence exactly

    I_h(x)=(2/3)Q2 + Q4_conn/Q2.                        (P16)

This is an algebraic decomposition, not an assumption that the
Yang-Mills vacuum is Gaussian. The connected non-Gaussian term
may have either sign.

## 7. Physical transfer target on GGH soft directions (O01j)

Let u_j=U(sigma_j) on the critical GGH certificate orbit for the
selected obstructed NSE datum and horizon. B39 gives a subsequence
with inf spectrum(L_u_j*L_u_j)->0. Choose real unit tangent vectors
x_j, represented in finite tangent libraries, with auxiliary
two-particle energy
    omega_j=2 m_ref <x_j,sqrt(L_u_j*L_u_j) x_j> -> 0.
The tangent coordinates and their chord assignments must be
physically identified; merely labeling loops by these coordinates
does not relate classical and quantum dynamics.

For a matched regulator diagonal and the individually normalized
rank-one physical states psi_x_j, P15 implies the necessary
condition for E_h_j(x_j)->0

    I_h_j(x_j)/(c_h_j r_h_j²) -> infinity.              (P17)

A sufficient condition is the stronger estimate

    I_h_j(x_j)/(c_h_j D_h_j(x_j)) -> infinity.           (P18)

For the sharper first-moment comparison E_h_j(x_j)<=b omega_j
with uniform b, P15 requires
    I_h_j(x_j) >= c_G c_h_j r_h_j²/(b omega_j).
A sufficient estimate instead has c_G r_h_j² replaced by
C_G D_h_j(x_j). These are a quantitative necessary/sufficient
sandwich, not an asserted equivalence between P17 and P18.

The new open target is
GGH_YM_COHERENT_QUARTIC_SUSCEPTIBILITY_TRANSFER:
derive P18 (or a sharper exact electric numerator estimate)
from the selected NSE_B obstruction and physically identified
GGH soft directions in the actual interacting vacuum. Supply
normalized fixed-time continuum witness survival as in B19.
The latter and E_h_j->0 imply physical mass-gap obstruction
using 1-exp(-tau x)<=tau x for x>=0. A full Clay counterexample
also requires the appropriate universal/unique physical
identification.

The previous finite-dimensional local gauge invariance and
admission results stand. The polynomial lower bounds strengthen
the positive finite-regulator statement but expose a restriction
on extrapolating bare low-dimensional Wilson-loop packets to
finite physical energies. The next step is a truly collective,
renormalized, or otherwise physically smeared realization,
not merely relabeling the GGH tangent directions. P16 provides
a concrete connected quantum fourth-moment interface, whose
relationship to the divergent classical Fourierman action
is still unproved.

Status: on-paper finite-regulator derivations conditional on
the established B-Tier ground-state and single-link estimates.
No new research axiom, Lean source, execution, final certification,
database admission, or provider-pin change. The round SU(2)
metric, polynomial packet class, radius and conditional
logarithmic scaling test are explicit construction choices.
