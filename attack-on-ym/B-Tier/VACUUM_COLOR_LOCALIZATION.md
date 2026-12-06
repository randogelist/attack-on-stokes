# NSE_YM_VACUUM_COLOR_LOCALIZATION

B-Tier extension of LOCAL_ELECTRIC_RESPONSE.md. This derives bounds on
the actual finite-regulator ground-state vacuum, a restricted no-go
theorem for thin Abelian holonomy tubes, and an alternative collective
susceptibility receiver. It does not derive quantum Yang-Mills existence,
a full mass gap, or the NSE-only obstruction implication. No new custom
axiom, Lean execution, provider-pin change, or parent goal change.

## 1. Physical setup and local potential (B27a)

Keep the finite connected periodic cubic spatial lattice with spacing h,
compact gauge group G=SU(2), invariant link derivatives, and physical
Kogut-Susskind Hamiltonian

    H_h = -c_h sum_l Delta_l + V_h,     c_h = g_h²/(2h),  g_h>0.

Use the unit round S³ metric on SU(2) in the following geometric
calculations. Fixed conventional changes of invariant metric rescale
the electric coefficient and constants by fixed positive factors.
Choose the nonnegative magnetic normalization
V_h = C/(g_h² h) sum_p (2-Re tr U_p), with the fixed positive
normalization C consistent with the chosen Hamiltonian convention.

On the full product G^E of link variables the smooth real Hamiltonian
is elliptic, positivity improving and has a strictly positive smooth
normalized ground state Omega_h, unique up to phase. Gauge transformations
and periodic spatial translations commute with H_h, so uniqueness and
positivity make Omega_h gauge invariant and translation invariant. Hence
this ground state also lies in the physical gauge-invariant sector.
Put E0_h for its energy, K_h=H_h-E0_h, mu_h=Omega_h² dU.

Write the configuration as (x,W), x the selected link l, W all others.
Decompose V_h=V_rest(W)+V_l(x,W), where V_l includes all plaquettes
containing l. Because the number of such plaquettes is bounded and the
group is compact, for constants independent of h, volume and W,

    0 <= V_l <= C_G/(g_h² h),
    |grad_x V_l| <= C_G/(g_h² h).

Here and below C_G can change between estimates. These inequalities are
literal local potential estimates, not ground-state assumptions.

Hamiltonian reference:
https://link.springer.com/article/10.1140/epjc/s10052-025-15120-x

## 2. Single-link vacuum logarithmic gradient (B27)

Let s_h=min(1,g_h²). We prove

    sup_(x,W) |grad_l log Omega_h(x,W)| <= C_G/s_h.       (V1)

This bound is independent of the number of links and assumes no positive
mass gap. All heat times in the proof are rescaled by c_h.

Use the positive semigroup identity
Omega_h = exp(s_h E0_h/c_h) exp(-s_h H_h/c_h) Omega_h.
Feynman-Kac on the product group uses independent Brownian paths in the
links, each with generator Delta_G. Condition on the paths W_t of
the other links. The factor involving V_rest and the exponential
E0_h factor is positive and independent of the initial x. The remaining
x-dependence is

    u_W(s_h,x) =
       E_x[ exp(-integral_0^{s_h} q(t,X_t) dt)
                      Omega_h(X_{s_h},W_{s_h}) ],
    q(t,x)=V_l(x,W_t)/c_h.

For a fixed path W_t, this is the terminal value of the forward
time-reversed-potential equation

    partial_t u = Delta_G u - q(s_h-t,x) u,
    u(0,x)=Omega_h(x,W_{s_h})>0.

The time-dependent potential is continuous in t and smooth in x,
with uniform bounds 0<=q<=b, |grad q|<=b1, b,b1<=C_G g_h^(-4).
One can first smooth the time dependence; the bounds persist under
positive time mollification, and Feynman-Kac gives convergence. No
time derivative of q enters the estimate.

First use the heat evolution for time t0=s_h/2. If p_t denotes the
strictly positive compact-group heat kernel, comparison with the
free heat evolution gives

    exp(-b t0) (inf p_t0) integral u(0) dHaar
       <= u(t0,x)
       <= (sup p_t0) integral u(0) dHaar.

The standard compact-manifold small-time Gaussian lower bound and
diagonal upper bound imply, for 0<t<=1,

    log(sup p_t/inf p_t) <= C_G(1+1/t).

For the upper bound one can also use Cauchy-Schwarz for the heat
kernel semigroup and the diagonal heat kernel asymptotic on the
round S³. The lower bound is the usual Gaussian lower bound.
Consequently, if M=max_x u(t0,x), m=min_x u(t0,x),

    log(M/m) <= C_G(1+1/t0)+b t0.

Now restart the time variable at t0. On the second half, for
0<=t<=t0, comparison gives m exp(-b t)<=u(t,x)<=M.
Let v=log u, w=|grad v|², and
B=partial_t-Delta_G-2 grad v . grad. Direct differentiation and
the Bochner identity on the nonnegative-Ricci group yield

    B v = -w-q,
    B w = -2|Hess v|² -2 Ric(grad v,grad v)
                         -2<grad v,grad q>
         <= 2 b1 sqrt(w).

Thus for F=t w+2(v-log M),

    B F <= -w+2 t b1 sqrt(w)-2q <= t² b1².

Since F(0,x)<=0, the parabolic maximum principle on the compact
boundaryless group gives F(t,x)<=b1² t³/3. At t=t0,

    w(t0,x) <= (2/t0)(log(M/m)+b t0)+b1² t0²/3.

With s_h=min(1,g_h²), the right-hand side is <=C_G/s_h²:
g_h²<=1 gives t0 proportional to g_h², and g_h²>=1 gives
t0 fixed with b,b1 uniformly bounded. This proves a uniform
C_G/s_h log-Lipschitz bound for every conditional path function
u_W(s_h,x), independently of the amplitude of the initial data
and of the path of all other links.

Finally integrate over W-paths with the positive x-independent
weights from the semigroup identity. The pointwise ratio inequality
u_W(s_h,x)<=exp(C_G d(x,x')/s_h)u_W(s_h,x') is preserved by this
integration. The reverse ratio is obtained by swapping x,x'.
Since Omega_h is smooth positive, the resulting log-Lipschitz
bound implies (V1).

References for the standard compact heat kernel estimates:
https://link.springer.com/article/10.1007/s10455-018-9630-4
https://doi.org/10.1090/amsip/047
The conditional-path and Bernstein argument above is the derivation
used here; no assertion that these references state the lattice
vacuum bound is made.

## 3. Conditional vacuum comparison (B28)

The conditional link law given W has density
rho_l(x|W)=Omega_h(x,W)^2 / integral_G Omega_h(z,W)^2 dz
relative to normalized Haar. In particular (V1) yields, uniformly W,

    |log rho_l(x|W)-log rho_l(x'|W)| <= B_h d(x,x'),
    B_h=2 C_G/s_h.                                      (V2)

The total oscillation of log density is at most pi B_h in the unit
round metric. No uniform lower bound on full configuration
probabilities follows: this is a single-link conditional comparison.

## 4. Gauge-invariant holonomy tube and exact Haar fraction (B29)

Choose a spanning tree and a root. For each chord j use the
fundamental loop based at the root, whose holonomy A_j uses tree
links and only chord j. Choose one reference chord 0 with holonomy
B=A_0. For a.e. fixed remaining configuration, B is noncentral
because the vacuum density is smooth positive relative to product Haar.
Its centralizer Z(B) is a maximal torus, a great circle in S³.
Define the tube condition T_{j,r}={d(A_j,Z(B))<=r}. It is gauge invariant
under simultaneous conjugation at the root. Conditional on the other
links, A_j is obtained from its chord variable by left/right translations
and possibly inversion, hence by a Haar-preserving isometry.
For fixed W and noncentral B, the tube can be parametrized by Hopf
coordinates (rho,theta,phi) with
    A=(cos rho e^(i theta), sin rho e^(i phi)),
    0<=rho<=pi/2,
after a fixed isometry. The centralizer is rho=0 and the distance
to it is rho. The metric is
    d rho²+cos² rho d theta²+sin² rho d phi²,
and Haar has radial factor sin rho cos rho. Thus the exact Haar
fraction of a tube of radius r is sin² r.

Take R_h=c_* s_h, where the fixed positive c_* is small enough that
R_h<=pi/8 and B_h R_h<=1/2. Along each radial path the density
ratio between any two points in [0,R_h] is at most exp(B_h R_h).
For 0<r<=R_h, integration in these coordinates gives

    mu_h(T_{j,r}|W)
      <= exp(B_h R_h) (sin² r/sin² R_h) mu_h(T_{j,R_h}|W)
      <= C_G (r/s_h)².                                  (V3)

Also, for 0<2r<=R_h, the adjacent shell has relative conditional
mass bounded below:

    mu_h(T_{j,2r} minus T_{j,r}|W)
      >= exp(-2 B_h r)(4 cos² r-1) mu_h(T_{j,r}|W).

In particular, the ratio is bounded below by a fixed positive
constant. This holds after intersecting with events independent of
the chosen chord (by integration in W), but not after imposing
arbitrary other GP constraints that vary with that chord.

For m distinct nonreference chord variables, their tube conditions
depend only on their own chord and the tree/reference variables.
Condition successively using the uniform estimate (V3). The
intersection therefore satisfies

    mu_h(intersection_(j=1)^m T_{j,r})
       <= min(1,C_G(r/s_h)²)^m.                          (V4)

The exceptional central reference has zero measure; definitions there
may be assigned arbitrarily. This geometry is an explicit test of
global approximate Abelian holonomy, not a proven equivalent of
the local resolvent-current alignment quantity theta_h.

## 5. Electric localization penalty (B30)

Consider a real gauge-invariant form-domain function f supported,
up to null sets, in T_{j,r}, with 0<r<=R_h. Conditional on W use
the same Hopf coordinates. In the tube set the vector field
X=tan(rho) partial_rho. It extends smoothly across rho=0 and
divergence X=2 because
    (sin rho cos rho)^(-1) partial_rho(sin² rho)=2.
Extend it by a smooth cutoff outside the tube. Integration by parts
against f² rho_l, justified first for smooth supported functions
and then in the weak form domain (f² belongs to W^{1,1}), gives

    2 I = -integral 2 f <X,grad f> rho_l
           -integral f² <X,grad log rho_l> rho_l,

where I=integral f² rho_l and J=integral |grad f|² rho_l on the
link fiber. The cutoff is chosen identically one on the support;
weak derivatives vanish a.e. outside the support. Thus

    2 I <= 2 tan(r) sqrt(I J) + B_h tan(r) I.

If I>0 this yields J >= (cot(r)-B_h/2)_+² I, and the same
inequality is immediate if I=0. Integrate over W. For f supported
on all m chord constraints, sum the inequalities for the m distinct
links; no counting of overlapping plaquettes is needed:

    integral sum_l |grad_l f|² dmu_h
       >= m (cot(r)-B_h/2)_+² integral f² dmu_h.        (V5)

The ground-state form identity of B13, with centering and normalization,
then implies for every nonconstant such f,

    <psi_f,K_h psi_f> >= c_h m (cot(r)-B_h/2)_+²,

where psi_f=(f-mu_h(f))Omega_h/sqrt(Var_mu_h(f)).
Indeed, Var(f)<=integral f² dmu_h; centering does not change the
electric derivative. This remains valid though the centered f
itself need not be supported in the tube.

For r<=R_h we have cot r>=1/(2r) and B_h/2<=1/(4r).
Hence

    <psi_f,K_h psi_f> >= m g_h²/(32 h r²).               (V6)

Since r<=c_* min(1,g_h²) and g_h²/min(1,g_h²)^2>=1,
the lower bound is >=m/(32 c_*² h), diverging as h->0.
This conclusion is independent of how the positive bare coupling
runs. It rules out producing low-energy continuum-matched states
by the specified narrow-tube support strategy. It is not a
lower bound on the full finite-volume or continuum spectral gap.

## 6. Soft localization penalty (B31)

The barrier is not restricted to exact support. Let f be a real
vacuum-orthogonal function in L²(mu_h), norm one, in the electric
form domain. The corresponding physical state is f Omega_h.
For one chord let alpha=integral_{T_r} f² dmu_h,
beta=integral_{T_2r minus T_r} f² dmu_h. Assume 2r<=R_h.
Use chi=clip_[0,1]((2r-rho)/r), a fiberwise Lipschitz cutoff.
Apply the one-link estimate to chi f supported in T_2r.
The single-link product inequality yields

    alpha/(64 r²) <= integral |grad_l(chi f)|² dmu_h
                   <= 2 integral |grad_l f|² dmu_h + 2 beta/r².

Only derivatives in the selected chord are needed here, so no
regularity of the reference axis at central B is required.
Consequently

    <f Omega_h,K_h f Omega_h>
        >= (c_h/r²)(alpha/128-beta).                    (V7)

If alpha tends to one at such tube scales, beta tends to zero,
and the physical trial-state energy diverges as h->0. Thus even
approximate concentration of the normalized state in these tubes
cannot produce a low-energy Weyl sequence. This result is about
energy-form trial states; high energy alone does not bound a
fixed-time correlation from above if an arbitrary high-energy
tail has small spectral mass. For a genuine gapless spectral
sequence one may choose unit states with form energy tending to
zero. V7 excludes the thin-tube concentration of such a sequence.

## 7. Collective alternative: static susceptibility (B32)

The local no-go suggests using collective gauge-invariant
observables rather than confining the state to a single near-Abelian
configuration. Keep the actual translation-invariant periodic
finite-lattice vacuum. Let O_h be a real gauge-invariant form-domain
observable depending on a finite set of links E_h (for example
a regularized GP curvature readout on a gauge-covariantly chosen
finite block, whose continuum identification is still open).
For translations x in the finite periodic lattice Lambda_h, let
o_x be the translated O_h minus its vacuum mean. Define

    C_h(r)=integral o_0 o_r dmu_h,
    G_h(r)=integral sum_(l,b) (D_(l,b)o_0)(D_(l,b)o_r) dmu_h.

Both kernels are real, even and positive definite, by translation
invariance and their Gram form. For a character exp(i k.x) of the
finite translation group define

    C_hat_h(k)=sum_r exp(i k.r) C_h(r),
    G_hat_h(k)=sum_r exp(i k.r) G_h(r).

These quantities are real nonnegative. Let M_h=|Lambda_h| and
F_k=sum_x exp(i k.x) o_x. It has zero vacuum mean. Expansion of
the squared norm and electric Dirichlet form gives exactly

    ||F_k||²_(L²(mu_h)) = M_h C_hat_h(k),
    integral sum_(l,b)|D_(l,b)F_k|² dmu_h = M_h G_hat_h(k).

Complex functions are handled by the real/imaginary parts of the
same ground-state form identity. Thus when C_hat_h(k)>0, the
normalized physical state Psi=F_k Omega_h/sqrt(M_h C_hat_h(k))
satisfies the exact energy identity

    <Psi,K_h Psi> = c_h G_hat_h(k)/C_hat_h(k).            (V8)

In particular this bounds Delta_h from above. At zero momentum
C_hat_h(0)=sum_r C_h(r) is the connected equal-time susceptibility,
with the vacuum mean already removed. The numerator is a local
electric response. If E_h and E_h+r are disjoint, G_h(r)=0
pointwise before integration. Cauchy-Schwarz and translation
invariance give |G_h(r)|<=G_h(0). Writing
N_ov(h)=#{r:E_h intersects (E_h+r)}, we obtain

    0<=G_hat_h(k)<=N_ov(h) G_h(0).

This factor may grow as h->0 when a block has fixed physical
size, and must be retained. No spatial independence of the
vacuum has been assumed.

A sufficient collective transfer estimate is therefore

    c_h N_ov(h) G_h(0) / C_hat_h(k_h) -> 0,

or the sharper exact quotient c_h G_hat_h(k_h)/C_hat_h(k_h)->0,
along an actual matched regulator and volume diagonal with
nonzero denominator. This does not require the normalized state
to be supported inside any narrow Abelian tube.

At fixed physical time tau>0, normalized correlation survival
from B19 gives the continuum bound

    1-exp(-tau Delta_G)
      <= tau c_h G_hat_h(k_h)/C_hat_h(k_h) + delta_h,

where delta_h->0 is the correlation mismatch for actual unit
vacuum-orthogonal continuum states. Hence the collective quotient
tending to zero would force Delta_G=0 in that identified theory.
A positive gap conversely bounds this quotient from below along
matched states. A mere divergence of unnormalized susceptibility,
or zero total momentum alone, does not imply small energy.

## 8. Remaining NSE-only research frontier

The prior NSE obstruction supplies a divergent canonical action,
joint GP and spectral-variance concentration on its classical
occupation law, and exact Abelian cancellation of its local
operator current. Those results do not imply any of the quantum
covariances C_h(r). The new actual-vacuum estimate V1 and the
energy penalties V6,V7 rule out simply making a holonomy tube
narrower than a sufficiently small multiple of min(1,g_h²).
They do not rule out small current response by other mechanisms,
near alignment at wider scales, or a genuine collective infrared
effect. In particular small local current theta_h is not asserted
to imply thin global holonomy-tube membership.

Register the alternative open target
NSE_YM_COLLECTIVE_GP_SUSCEPTIBILITY_TRANSFER:

    From the literal selected NSE_B obstruction, construct actual
    identified collective gauge-invariant block GP observables and
    a regulator/volume/momentum diagonal with C_hat_h(k_h)>0 and
    c_h G_hat_h(k_h)/C_hat_h(k_h)->0, plus normalized physical
    fixed-time continuum witness survival.

The actual physical bridge is now a connected vacuum covariance
estimate relative to an electric response that has finite link support.
This is a new sufficient research route, not a proved implication.
The previous local-color-shell target remains open and is not
replaced by an axiom. Full Clay counterexample scope also needs
appropriate universal/unique physical identification.

The sole newly selected research axiom remains literal NSE_B failure.
No new axiom, Lean source, native compilation, final certificate,
database admission, or provider-pin change was made.
