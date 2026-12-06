# NSE_YM_GROUNDSTATE_CAPACITY_TRANSFER

B-Tier derivation. Status: exact finite-regulator identities and conditional
physical obstruction criterion; actual NSE-to-vacuum shell transfer OPEN.
This extends CANONICAL_GP_FRONTIER.md without changing the project goal or
introducing a custom axiom. No new Lean execution, work pass or certification.

## 1. Physical Hamiltonian at a finite spatial regulator

Let G initially be SU(2), with a finite periodic cubic spatial lattice of
spacing h, link configuration manifold G^E, product Haar probability dU,
and the gauge-invariant Hilbert space in L²(dU). Use natural units and a
fixed invariant metric convention. The positive electric coefficient is
c_h = g_h²/(2h). The pure gauge Kogut–Susskind Hamiltonian has the form

    H_h = -c_h sum_alpha D_alpha² + V_h(U),

where alpha ranges over links and Lie algebra orthonormal directions,
D_alpha are invariant vector fields and V_h is the smooth gauge-invariant
magnetic plaquette potential. At a finite connected compact regulator,
ellipticity and positivity improvement give a smooth strictly positive
normalized ground state Omega_h, unique up to phase. Its positivity and
uniqueness imply gauge invariance. Write E0_h for its energy and
mu_h = Omega_h² dU. All energy gaps below are in physical units.

For real gauge-invariant Lipschitz f, set K_h=H_h-E0_h. Integration by
parts and the ground state equation give the form identity

    <f Omega_h,K_h f Omega_h>
       = c_h integral sum_alpha |D_alpha f|² dmu_h.

For smooth f, expand the derivative of f Omega_h, then subtract the
ground-state equation tested against f² Omega_h. Extend by the H¹ form
closure on the compact configuration manifold. The normalized centered
trial vector is psi_h=(f-mu_h(f))Omega_h/sqrt(Var_mu_h(f)).
Its energy is c_h integral Gamma_h(f) dmu_h / Var_mu_h(f), where
Gamma_h(f)=sum_alpha |D_alpha f|². The variational principle bounds
the finite-regulator physical gap from above by this energy.
This is the ground-state law of the interacting Hamiltonian, not an
auxiliary Wilson configuration sampling law or the classical NSE measure.

Reference for the Hamiltonian and physical electric normalization:
https://link.springer.com/article/10.1140/epjc/s10052-025-15120-x
https://scoap3-prod-backend.s3.cern.ch/media/files/84451/10.1103/PhysRevD.109.074501.pdf

## 2. Concrete gauge-covariant GP regulator

A possible explicit regulator for the classical GP curvature observable:
use adjoint-valued discrete k-forms based at lattice sites, with product
inner product weighted by h³. The shift S_i^U acts by the adjoint
parallel transport of the value at x+h e_i back to x. It is unitary.
Let nabla_i^U=(S_i^U-I)/h and d_{U,k}=sum_i e_i wedge nabla_i^U.
Define the nonnegative self-adjoint covariant Hodge matrix on 2-forms

    L_h(U) = d_{U,2}* d_{U,2} + d_{U,1} d_{U,1}*.

Sitewise gauge transformations conjugate this matrix by the unitary
adjoint action. Since each shift is unitary and wedge by e_i has norm
at most one, ||d_{U,k}|| <= 6/h and ||L_h|| <= 72/h², independently of
volume. Take F_h from the antisymmetric Lie-algebra projection of
the based plaquette holonomy, divided by h²:
F_{h,ij}(x)=pr_g((U_{p(x,i,j)}-U_{p(x,i,j)}*)/(2h²).
This is a smooth covariant array. This regulator is a choice, not a
proof of renormalized continuum curvature identification.

Fix a spectral scale a>0. Put R=(I+L_h/a)^(-1), P=3R²-2R³.
Then 0<=R<=I, R²<=P<=I, and P=f(L_h/a) for
f(s)=(1+3s)/(1+s)^3. Smoothly regularize at zero curvature:
choose zeta>0 in curvature-norm units and use the extended vector
Ftilde=(F_h,zeta), Ltilde=L_h direct-sum 0, with trivial gauge action on
the scalar. Set Y=||F_h||² and

    Z = (<F_h,P F_h>+zeta²)/(Y+zeta²) = <v,Ptilde v>,
    v=Ftilde/||Ftilde||, X=1-Z.

Then Z is globally smooth and gauge invariant, 0<=Z<=1, and its
difference from the unregularized Z at nonzero F is at most zeta²/Y.

## 3. Ground-state shell-capacity upper bound (B13)

For 0<=l<r<=1 set f_{l,r}(U)=clip_{[0,1]}((r-Z(U))/(r-l)).
It is one on A={Z<=l}, zero on B={Z>=r}. Let p-=mu_h(A),
p+=mu_h(B), and suppose both are positive. Independent sampling gives
Var(f)=1/2 integral (f(x)-f(y))² d(mu_h tensor mu_h) >= p- p+.
The Lipschitz chain rule gives the energy upper bound

    Delta_h <= c_h integral_{l<Z<r} Gamma_h(Z) dmu_h
                     / ((r-l)² p- p+).

Level sets at the clipping endpoints cause no extra weak derivative:
Gamma_h(Z)=0 almost everywhere on any level set of smooth Z.

## 4. Exact optimized one-coordinate capacity (B14)

Let w_{h,a}(s) ds be the pushforward of Gamma_h(Z) mu_h by Z. By coarea
for a smooth Z on the finite configuration manifold, this is absolutely
continuous; the density on regular levels is the surface integral of
Omega_h² times |grad Z|. Let R_eta=integral_l^r ds/(w(s)+eta), eta>0.
The profile equal to one below l, zero above r, and with derivative
-1/[R_eta(w+eta)] in between is Lipschitz and admissible. Its energy
is at most c_h/R_eta; its variance is at least p- p+.
Consequently

    Delta_h <= c_h / (p- p+ R),
    R=integral_l^r ds/w(s),

interpreting the inverse of an infinite R as zero. Let eta decrease to
zero. Conversely, Cauchy–Schwarz yields integral w |phi'|² >= 1/R
for every absolutely continuous profile joining 1 at l to 0 at r.
Thus c_h/R is the exact infimum of the one-coordinate condenser energy
among these profiles, with the regularized sequence attaining the
infimum in the limit. No claim is made that GP-coordinate profiles
exhaust the full physical algebra.

Sufficient regulator obstruction: (2h/g_h²) p- p+ R -> infinity along
a diagonal family, with normalized continuum witness survival below.
This is a static resistance criterion, not a deduction of its divergence.

## 5. Joint NSE concentration (B15)

Use the fixed obstructed datum and the selected canonical Fourierman
witness on its fixed finite horizon T. The source reduction chooses T
past the QFB cutoff; T need not equal the maximal classical lifetime.
Let E=||u0||²>0, M=E²/(2nu), Y_n=||F_{B_n}||²,
D_n=integral_0^T Y_n², and eta_n(dt)=Y_n² dt/D_n.
The canonical Galerkin family is defined globally at finite cutoff.
Its energy inequality gives integral Y_n <= E/(2nu).
For every L>0,

    eta_n{Y_n <= L} <= L E/(2nu D_n).

The GP estimate gives integral Z_n d eta_n <= Ma_n/D_n=e_n².
Use the canonical scales e_n^4 D_n=Ma0 and a_n e_n²=a0 on the
divergent tail. Fix L0>0 in curvature-energy units and let
L_n=L0/e_n³. Then

    eta_n{Y_n < 2 L_n or Z_n > e_n/4}
        <= (2 L0/(E a0)+4) e_n.

This follows from the preceding energy inequality and Markov's inequality.
It is a joint high-curvature/high-frequency occupation concentration
result, not a quantum vacuum probability estimate. The scalar extension
in section 2 changes the deficit by at most zeta²/(2L_n)=O(e_n³) on
this inner region, so the regularized classical deficit is <=e_n/2
there for sufficiently large n.

## 6. Gauge electric derivative of the GP deficit (B16)

For each invariant derivative D_alpha,

    D_alpha R = -R (D_alpha L_h) R / a.

Differentiate the normalized expectation Z. Since Ptilde²<=Ptilde,
||(Ptilde-Z)v||² <= Z(1-Z). The derivative through Ftilde is therefore
bounded in magnitude by
2 sqrt(Z(1-Z)) ||D_alpha F_h||/sqrt(Y+zeta²).
For the derivative through Ptilde, expand
D P = 3((D R) R + R (D R))
      -2((D R)R² + R(D R)R + R²(D R)).
Every term has a resolvent factor on each outside vector. Since
||Rtilde v||²<=Z and ||Rtilde||<=1, its absolute quadratic-form value
is bounded by Z ||D_alpha L_h||/a before the coefficients 3 and 2.
The sum of their absolute coefficients is 12. Thus

    |D_alpha Z| <=
      2 sqrt(Z(1-Z)) ||D_alpha F_h||/sqrt(Y+zeta²)
       + (12 Z/a) ||D_alpha L_h||_op.

Let A_h=sum_alpha ||D_alpha F_h||² and
B_h=sum_alpha ||D_alpha L_h||_op². Squaring with (x+y)²<=2x²+2y² gives

    Gamma_h(Z) <= 8 Z(1-Z) A_h/(Y+zeta²) + 288 Z² B_h/a².

This pointwise finite-dimensional identity/inequality uses the gauge
electric derivatives, not NSE time derivatives. It applies to the actual
covariant regulator in section 2.

## 7. Mixed high-curvature GP trial state (B17)

At regulator h and NSE index n use e=e_n, a=a_n, L=L_n, and set
f=clip((e-Z)/(e/2)) * clip((Y-L)/L), where clip is onto [0,1].
The inner set A={Z<=e/2, Y>=2L} has f=1. The exterior
B={Z>=e or Y<=L} has f=0. Set p-=mu_h(A), p+=mu_h(B).
Assume p-p+>0. Define the transition shells

    V_Z={e/2<Z<e, Y>L},
    V_Y={L<Y<2L, Z<e}.

The product rule, |factors|<=1, and the previous derivative estimate
give Gamma_h(f) <= 8/e² 1_{V_Z} Gamma_h(Z)
                     + 2/L² 1_{V_Y} Gamma_h(Y).
Here Gamma_h(Y)<=4 Y A_h. On V_Z use Y>L and Z<e; on V_Y use Y<2L.
It follows that the centered unit trial state has energy at most

    C_{h,n} = g_h²/(2h p- p+) *
      [64/(e L) integral_{V_Z} A_h dmu_h
       +2304/a² integral_{V_Z} B_h dmu_h
       +16/L integral_{V_Y} A_h dmu_h].

Equivalently substitute the canonical scales:

    C_{h,n} = g_h²/(2h p- p+) *
      [(64/L0)e_n² integral_{V_Z} A_h dmu_h
       +(2304/a0²)e_n⁴ integral_{V_Z} B_h dmu_h
       +(16/L0)e_n³ integral_{V_Y} A_h dmu_h].

This is a concrete finite-regulator sufficient physical input, not a
renaming of persistence. It includes the electric coefficient, actual
gauge derivatives and actual vacuum weighted shell probabilities.
The three small powers of e_n are genuinely derived from NSE
divergence and the localizer identity. No uniform bounds on the
vacuum ratios, A_h or B_h as h->0 follow from the classical estimate.

## 8. Necessary resolution constraint (B18)

Since f(s)>=1/(1+s)² and ||L_h||<=72/h², the regularized deficit is
Z >= (1+72/(a h²))^(-2) at every configuration. If the inner set
Z<=e/2 is nonempty for 0<e<1, necessarily

    h² <= 72/[a(sqrt(2/e)-1)].

For a=a0/e² this requires h=O(e^(5/4)) as e->0 in fixed units.
Thus a fixed regulator cannot realize the proposed increasingly narrow
GP witness. This is a necessary resolution bound, not a sufficient
condition for nontrivial vacuum mass or physical energy collapse.
In particular the electric factor g_h²/h and link derivatives can
grow as the regulator is refined.

## 9. Continuum survival at fixed physical time (B19)

Suppose a diagonal h_n->0 (and physical volumes tending to infinity)
is in a correctly matched physical Yang–Mills construction. Let
psi_{h_n,n} be the centered normalized trial state above and assume
C_{h_n,n}->0. The spectral inequality 1-exp(-tau x)<=tau x for
x>=0 gives, for fixed physical tau>0,

    1-<psi_{h_n,n}, exp(-tau K_{h_n}) psi_{h_n,n}>
       <= tau C_{h_n,n}.

To pass to the actual continuum, require unit vacuum-orthogonal physical
states psi_n with the fixed-time correlation mismatch bounded by
delta_n->0 relative to the already-normalized finite-regulator states.
Then every continuum lower gap bound Delta obeys

    1-exp(-tau Delta) <= tau C_{h_n,n}+delta_n -> 0.

A matching normalization of physical time and Hamiltonians is required.
The same reasoning applies to the optimized shell profiles in section 4.
Merely observing finite-regulator gaps tending to zero, or convergence
of unnormalized correlators, is not sufficient. Unique/universal
identification is additionally needed if claiming a counterexample to
the full Clay existence-and-gap assertion.

## 10. Locked open physical target

NSE_YM_GROUNDSTATE_CAPACITY_TRANSFER:

    From the selected literal NSE_B obstruction, construct an actual
    Yang–Mills regulator diagonal and the identified gauge-curvature
    observables for which p-p+>0 and C_{h_n,n}->0, with normalized
    fixed-time continuum witness survival.

An alternative is the weaker-profile resistance route of section 4.
The sole custom research axiom remains AX_NSE_B_T3_OBSTRUCTION.
No claim that the actual physical vacuum or its shell integrals follow
from the NSE occupation law has been made. The positive-gap abstract
countermodel in CANONICAL_GP_FRONTIER.md still applies to purely
kinematic transfer attempts.

The new derivation narrows the missing physics to an equilibrium
variational estimate of actual gauge derivatives and vacuum mass. It
does not close the NSE-only implication. This is B-Tier preparation,
not an A-Tier proof, compiler pass, axiom audit or final certificate.
