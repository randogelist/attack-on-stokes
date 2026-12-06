# NSE_YM_LOCAL_ELECTRIC_RESPONSE

B-Tier analytical extension of GROUNDSTATE_CAPACITY_TRANSFER.md.
Status: finite-regulator locality, exact Lie-current identity, spectral
variance and scale bounds derived; physical vacuum shell transfer OPEN.
No new Lean compilation, custom axiom, provider-pin change or parent goal
change. The sole selected research axiom remains literal NSE_B failure.

## 1. Fixed regulator and local curvature derivative (B20)

Keep the preceding SU(2) cubic spatial lattice, product Haar measure,
Kogut–Susskind Hamiltonian, actual normalized positive ground state Omega_h,
vacuum law mu_h=Omega_h² dU, and physical electric coefficient g_h²/(2h).
All discrete form inner products use h³ times the site sum. All constants
C_G below may change from line to line; they depend only on the fixed compact
group, invariant metric and local stencil, not on h or the spatial volume.

F_h is the Lie-algebra projection of the antisymmetric based plaquette
holonomy divided by h². A single invariant link derivative D_{ell,b}F_h
is supported on a bounded number of neighboring base sites. Its amplitude
is bounded by C_G h^(-2), since the group is compact and each plaquette
is a product of four link variables. Consequently its weighted norm is
bounded by C_G h^(-1/2).

Let Pi_ell be the orthogonal spatial projector onto a sufficiently enlarged
fixed-radius stencil neighborhood of link ell, including all relevant form
components. These neighborhoods have bounded overlap independently of
volume: sum_ell Pi_ell <= C_G I. For each curvature test vector w,

    |<w,D_{ell,b}F_h>_h|²
       <= C_G h^(-1) ||Pi_ell w||_h².

Sum over links and the fixed orthonormal Lie basis to obtain the operator
bound

    sum_{ell,b} |<w,D_{ell,b}F_h>_h|²
       <= C_G h^(-1) ||w||_h².                       (L1)

In particular, for Y=||F_h||², D_alpha Y=2<F_h,D_alpha F_h>,
so Gamma_h(Y)<=4 C_G h^(-1)Y. This improves the global derivative
sum from the previous derivation. It has no lattice-volume loss.

## 2. Exact covariant electric current (B21)

Use left-invariant link variations U_ell(s)=exp(s T_b) U_ell.
For ell=(x,i), the derivative of the parallel shift has support only at x:

    D_{ell,b}(S_i^U q)(x)=[T_b,(S_i^U q)(x)].

Let iota_i denote contraction adjoint to wedge by e_i. For a (k+1)-form
p and a k-form q define the Lie-algebra current at the tail of the link:

    J_ell^k(p,q) = sum_I [(S_i^U q)_I(x),(iota_i p)_I(x)].

The component inner product and Ad-invariance give exactly

    <p,D_{ell,b}d_{U,k} q>_h
       = h² <T_b,J_ell^k(p,q)>_g.                    (L2)

Here the sum runs over the orthonormal k-form component basis, with the
signs included in iota_i. This follows by expanding the single nonzero
derivative of d_{U,k}=sum_i e_i wedge (S_i^U-I)/h and using
<p,[T,q]>=<T,[q,p]>. In particular the h² factor is h³/h.

Write Dcal=(d_{U,2},d_{U,1}*) and L=Dcal* Dcal on two-forms.
For spatial two-forms w,z put

    J_ell(w,z) =
        J_ell^2(d_{U,2}w,z)+J_ell^2(d_{U,2}z,w)
      + J_ell^1(z,d_{U,1}*w)+J_ell^1(w,d_{U,1}*z).

Product differentiation and adjoints give

    <w,D_{ell,b}L z>_h=h²<T_b,J_ell(w,z)>_g.        (L3)

Extend F to Ftilde=(F_h,zeta), L to Ltilde=L direct-sum 0, with fixed
zeta>0 and trivial gauge action on the scalar. Set v=Ftilde/||Ftilde||,
R=(I+Ltilde/a)^(-1), P=3R²-2R³, Z=<v,Pv>. Denote the spatial component
of R^j v by w_j for j=1,2,3. The scalar extension has zero operator
derivative. From D R=-R(D Ltilde)R/a and symmetry,

    <v,D_{ell,b}P v>
      = (h²/a)<T_b,Jcur_ell>_g,

    Jcur_ell = -6 J_ell(w_1,w_2)+4 J_ell(w_1,w_3)
                          +2 J_ell(w_2,w_2).

Thus the squared operator-part electric response is the exact current norm

    Gamma_op(Z)=sum_{ell,b}|<v,D_{ell,b}P v>|²
                 = h^4/a² sum_ell ||Jcur_ell||_g².   (L4)

All currents transform at the link tail by the adjoint gauge action;
their norms and squared response are gauge invariant.

## 3. Abelian cancellation and quantitative local alignment (B22)

At the exact Abelian NSE embedding for SU(2), links have the form
U_ell=exp(theta_ell T) for one fixed generator T, up to a sitewise
gauge transformation. The plaquette curvature is T-valued. The shifts
preserve this neutral sector, so d, d*, L and every resolvent preserve it.
Every local bracket in (L2)–(L4) is therefore zero. In particular

    <R^i Ftilde,(D_alpha Ltilde) R^j Ftilde> = 0

for all positive i,j, even for derivatives pointing outside the neutral
sector. This is an exact vanishing of the operator part of the FIRST
variation, not of the entire derivative or the physical Hamiltonian.
It does not prove that the quantum vacuum is supported near this sector.

For general configurations choose C_br>0 such that
||[b,c]|| <= C_br ||b|| ||c||. Define theta_h in [0,1] as the largest
ratio ||[b,c]||/(C_br ||b|| ||c||) over all individual local component
pairs in the three currents entering Jcur, with zero ratio if one vector
is zero. This is gauge invariant and theta_h=0 on the embedded sector.

With the stencil projections from section 1, define the local resolvent
participation factor

    chi_h = max_{ell, j=1,2,3} ||Pi_ell w_j||_h² / Z.

The scalar extension ensures Z>0, and R²<=P<=I implies 0<=chi_h<=1.
It is a local spatial probability bound on the resolvent images, not
an assumption of extended wave states.

Each elementary bracket sum satisfies
    h²||J_ell^k(p,q)|| <=
       C_G theta_h/h * ||Pi_ell p||_h ||Pi_ell q||_h,
with projections at the relevant enlarged neighborhood. Sum squared terms
using Cauchy–Schwarz and bounded overlap; one factor in every term is a
resolvent image w_j, and the other is d or d* applied to a resolvent image.
For example,

    sum_ell h^4 ||J_ell^2(d_2 w_i,w_j)||²
       <= C_G theta_h²/h² * chi_h Z * ||d_2 w_i||².

For j>=1, the spectral theorem gives
    ||Dcal w_j||² = a <v,(Ltilde/a)R^(2j)v>.
For j=1 use s/(1+s)²<=1/(1+s) and
<v,Rv><=sqrt(<v,R²v>)<=sqrt(Z).
For j>=2 use s/(1+s)^(2j)<=1/(1+s)².
Thus ||Dcal w_1||²<=a sqrt(Z), and
||Dcal w_j||²<=a Z for j>=2. Since 0<Z<=1, every term is bounded
using a sqrt(Z). Applying the finite-sum squared triangle inequality
to (L4) proves

    Gamma_op(Z) <= C_G theta_h² chi_h Z^(3/2)/(a h²). (L5)

Independently, D_alpha L is supported in a bounded expanded neighborhood
and has operator norm O(h^-2). Locality and R²<=P give the alternative
    Gamma_op(Z) <= C_G chi_h Z²/(a² h^4).
The minimum of the two bounds can be used. The first retains exact
Abelian cancellation through theta_h.

## 4. Retain the GP spectral variance (B23)

Define V_h=<v,P²v>-Z²=||(P-Z)v||². Then 0<=V_h<=Z(1-Z).
Direct differentiation gives

    D_alpha Z =
       2 <(P-Z)v,D_alpha Ftilde>/sqrt(Y+zeta²)
       + <v,D_alpha P v>.

Apply (L1) to the spatial part of (P-Z)v and (L5) to the operator part;
the squared norm of the sum is at most twice the sum of squared norms.
After absorbing fixed constants into C_G,

    Gamma_h(Z) <= C_G [
       V_h/(h(Y+zeta²))
       + theta_h² chi_h Z^(3/2)/(a h²)].              (L6)

Unlike the earlier bound, (L6) retains both genuine suppressions:
a single localizer eigenspace has V_h=0, and the embedded Abelian
sector has theta_h=0. Neither is automatically a vacuum statement.

## 5. Mixed trial energy with three relative vacuum costs (B24)

Retain the mixed trial f=clip((e-Z)/(e/2))*clip((Y-L0')/L0'),
where e in (0,1), a>0, L0'=L>0 is the selected curvature threshold.
Let p-=mu_h(Z<=e/2,Y>=2L), p+=mu_h(Z>=e or Y<=L).
Both must be positive. Let V_Z={e/2<Z<e,Y>L},
V_Y={L<Y<2L,Z<e}. Define

    r_var = integral_{V_Z} (V_h/e²) dmu_h / (p- p+),
    r_col = integral_{V_Z} theta_h² chi_h dmu_h / (p- p+),
    r_Y   = mu_h(V_Y)/(p- p+).

These are actual relative vacuum shell costs. The prior ground-state
identity, Var(f)>=p-p+, the Lipschitz product rule,
Gamma_h(f)<=8/e² 1_{V_Z}Gamma_h(Z)+2/L² 1_{V_Y}Gamma_h(Y),
and (L6) give the energy of the normalized centered trial state

    <psi,K_h psi> <= C_G g_h² [
       (r_var+r_Y)/(h² L)
       + r_col/(a h³ sqrt(e)) ].                     (L7)

In deriving (L7), use Y+zeta²>=L and Z^(3/2)<=e^(3/2)
on V_Z, and Y<=2L on V_Y. A sharper option substitutes the exact
current integral from (L4) instead of the r_col term:
    C_G g_h² h³/(a² e² p-p+) *
                integral_{V_Z} sum_ell ||Jcur_ell||² dmu_h.
No global volume factor is needed.

This is a new sufficient quantitative physical target. If both
nonnegative terms of (L7) vanish along an actual matched regulator
diagonal, with normalized fixed-time continuum witness survival,
the physical mass gap is zero. Conversely a positive continuum gap
Delta and normalized correlation mismatch tending to zero imply a
positive lower bound on the liminf of the full right hand side of
(L7): at fixed physical tau it is at least (1-exp(-tau Delta))/tau.
This is necessary for a positive gap along such matched witnesses,
not an assertion that the upper bound is sharp or an equivalent gap
criterion.

## 6. Strengthen classical occupation to spectral variance (B25)

For the fixed obstructed smooth datum, write E=||u0||²>0,
M=E²/(2nu), D_N=integral Y_N² on the selected fixed horizon,
eta_N(dt)=Y_N² dt/D_N. The NSE Fourierman divergence gives D_N->infty.
Retain the classical inverse-curvature estimate integral Z_N d eta_N
<= M a/D_N and integral Y_N <= E/(2nu).

To obtain a smaller relative spectral variance, use an alternative scale
family (do not change the existing canonical-scale Lean endpoint):
fix a0>0, L0>0, set d_N=D_N/(M a0) on its divergent tail and

    e_N=d_N^(-1/6), a_N=a0/e_N², L_N=L0 d_N^(3/4).

Then a_N e_N²=a0, but the old identity D_N e_N^4=Ma0 is intentionally
not retained. Instead integral Z_N d eta_N <= e_N^4.
For the scalar regularization, its extra defect is <=zeta²/Y_N
at nonzero curvature. Hence its occupation mean extra defect is
<=zeta² E/(2nu D_N)=O(e_N^6). Denote the regularized deficit and
spectral variance by Zreg and Vreg. Since Vreg<=Zreg,

    integral Vreg/e_N² d eta_N = O(e_N²).

Markov's inequality and the energy estimate now yield
    eta_N{Y_N<2L_N}=O(e_N^(3/2)),
    eta_N{Zreg>e_N/2}=O(e_N³),
    eta_N{Vreg>e_N³}=O(e_N).

Thus

    eta_N{Y_N>=2L_N, Zreg<=e_N/2, Vreg<=e_N³}
        >= 1-O(e_N).                                (L8)

The corresponding exact embedded Abelian lattice configurations
have theta_h=0 by section 3. A uniform discretization result
connecting the continuum classical spectral readouts in (L8) to
the chosen lattice readouts still has to be proved on a diagonal.
The occupation measure in (L8) is NOT the ground-state vacuum law,
and concentration in the inner region is not a transition-shell
estimate for the vacuum.

## 7. A sharp resolution obstruction to naive power counting (B26)

At canonical Fourier cutoff N+1, the spectral upper bound and the energy
inequality give Y_N(t)<=C (N+1)² E, and therefore

    D_N <= C (N+1)² E²/(2nu).

A regulator fully resolving those Fourier modes, with h(N+1)<=C',
satisfies h^(-2)>=c (N+1)²>=c' D_N in fixed units. Any classical
curvature threshold L_N=o(D_N), as selected by the energy-occupation
argument, then satisfies

    h_N² L_N -> 0.

The same issue appears for any energy-faithful low-pass representation
whose classical curvature bound is Y_h<=C E/h². If it realizes the
inner high-curvature condition Y_h>=2L_N, then
    1/(h² L_N) >= 2/(C E).
In particular a choice of powers designed to make h² L_N tend to
infinity cannot simultaneously preserve that high-curvature region
in such an energy-bounded readout. Coarse graining alone is not a
justification for dropping the resolution cost.

Thus the bare coefficient 1/(h² L_N) in (L7) cannot be made small
under full resolution with L_N=o(D_N). The earlier coarse estimate
V_h<=Z(1-Z) introduces yet another factor 1/e_N on the Z shell.
There is no contradiction with a positive mass gap and no lower
bound on the actual trial energy from these upper bounds. The
running gauge coupling and relative vacuum shell factors must be
included; this argument makes no assumption on their asymptotics.

## 8. Exact remaining physical target

NSE_YM_LOCAL_COLOR_SPECTRAL_SHELL_TRANSFER:

    construct an actual continuum-matched regulator diagonal with
    positive inner/exterior probabilities and
      g_h² (r_var+r_Y)/(h² L_N) -> 0,
      g_h² r_col/(a_N h³ sqrt(e_N)) -> 0,
    together with normalized fixed-physical-time witness survival.

Equivalently one can replace the second condition by the exact
current integral bound from section 5. These are sufficient
conditions, not individually necessary for physical gap collapse.
The new classical concentration and Lie-current cancellation
do not establish the needed quantum shell estimates.

In particular the vacuum of a finite connected compact lattice has
a positive smooth density with respect to product Haar measure.
For SU(2) on a lattice with at least two independent graph cycles,
the gauge orbit family of configurations in a common U(1) torus has
Haar measure zero: after spanning-tree gauge fixing the independent
loop variables must commute; for almost every noncentral first
holonomy its centralizer is a one-dimensional torus, of Haar measure
zero in SU(2). Thus exact classical Abelian alignment alone cannot
be used as a positive-probability vacuum event. Quantitative near-
alignment or direct current control in the actual vacuum shell is
the next mathematical issue.

This result does not prove the NSE-only implication, quantum YM
existence, continuum identification, or universal/unique matching
needed for a full Clay counterexample. No new research axiom.
