# O2 — Native periodic modal calibration

Scope: all finite d >= 2, physical mean-zero Leray–Hopf witnesses.
Status: on-paper finite-mode identity; Lean source candidates, not a
native work pass or final certification. O2 above dimension four remains
open. No claim of nonlinear depletion follows from this calibration.

## Actual modal equation

For k in Z^d, put K=2*pi*k, rho=|K|, chi=exp(-i K.x),
z_k(t)=int chi(x) u(t,x) dx, and

    f_k(t)=-i int chi(x) (K.u(t,x)) u(t,x) dx.

All spatial integrals are with normalized product Haar measure. These
are exactly the torusFourier and convForce definitions in
O2PeriodicSignedWork. In particular f_k uses the distributional
divergence of u tensor u, not a strong convective derivative.

For a real amplitude b satisfying K.b=0, multiply chi's real and
imaginary parts times b by any smooth compact time test eta on (0,T).
Both resulting real tests are admissible native weak momentum tests:
their spatial divergence vanishes by transversality, and the compact
torus and compact time support give compact spacetime support.
Their derivatives in the native translation coordinates are precisely
the corresponding real/imaginary parts of -i K_j chi.

The spatial weak divergence equation similarly tested against the real
and imaginary parts of chi gives K.z_k(t)=0 at every nonnegative time.
The spatial weak-gradient identity gives
Fourier(grad_j u)=i K_j z_k at a.e. time, by the tests of
O2PeriodicGradientReadout. No higher Sobolev regularity is used.

The weak momentum identity therefore gives, in distributions on (0,T),

    derivative_t (b.z_k) = b.f_k - nu*rho^2*b.z_k.

Testing against a real basis of K-perp and combining the two real
identities gives the vector distributional equation

    z_k' = -nu*rho^2*z_k + P_k f_k

for the orthogonal complex transverse projection P_k.
The zero frequency is omitted in all charges.

## Integrability and exact time endpoints

The physical energy bound gives

    |z_k(t)| <= ||u(t)||_2 <= ||a||_2,
    |f_k(t)| <= rho*||u(t)||_2^2 <= rho*||a||_2^2.

The Fourier coefficient is a continuous linear observable on L2, so the
weak continuity of Witness.U makes each finite-dimensional coefficient
continuous on the nonnegative time half-line. The actual raw velocity
is jointly a.e. measurable. The quadratic integrand defining f_k has
integrable norm on each finite space-time slab by the same L2 energy
bound. Fubini gives measurability and integrability of f_k in time,
with its values agreeing a.e. with the original L2 representatives.

Apply WeakTime.primitive_rep to the modal equation on each [0,T].
Continuity of z_k and its absolutely continuous primitive upgrades
their a.e. equality to equality at every time of that interval,
including both endpoints. Thus the original physical coefficient is
absolutely continuous there. In fact it is Lipschitz on each bounded
slab by the displayed bounds on its derivative.

## Exact translated weighted balance

For q>=0 and a finite frequency set F, excluding zero, set

    E_q,F(t) = sum_{k in F, k!=0} rho_k^q |z_k(t)|^2
    J_q,F(t) = 2 sum_{k in F, k!=0} rho_k^q Re <f_k(t),z_k(t)>.

Because z_k is transverse, <P_k f_k,z_k>=<f_k,z_k>.
The finite-dimensional absolute-continuity chain rule yields

    derivative_t E_q,F + 2 nu E_(q+2),F = J_q,F     a.e.

Every summand is integrable on a bounded slab. In particular this
uses neither the kinetic energy equality of the entire weak path nor
an infinite sum of critical energies.

On any [S,S+1], S>=0, multiply by w(t)=(t-S)^(q+1) and use the
absolutely continuous product rule. Since w(S)=0 and w(S+1)=1,

    E_q,F(S+1) + 2 nu int_S^(S+1) w E_(q+2),F
       = int_S^(S+1) w' E_q,F + int_S^(S+1) w J_q,F.

This is exactly the identity in O2PeriodicLateWindow.WindowBalance.
There is no need to choose a good restart time at S, or to assume any
critical regularity before S. The argument works with every original
physical Witness and every finite F.

## Lean route and evidence boundary

- O2PeriodicModalTests.lean, commit
  14bdf7293a6cc3ea18d7dd3748788c34b17f06b1:
  native transversality, pressure/projection pairing, and compact
  transverse real/imaginary test construction. Source candidate only.
- Remaining formal calibration: extract the distributional modal equation
  from Witness.equation using those tests; prove time measurability and
  integrability using the native product-measure energy bound; invoke
  WeakTime.primitive_rep and match its endpoints by continuity; use the
  absolute-continuity chain and product rules for each finite sum to
  construct NativeWindowBalance. This is a finite-mode formalization
  task, not a new high-dimensional nonlinear estimate.
- Remaining analytical O2 target: LateRelativeDepletion on the actual
  weak trajectories in d>=5. In particular one may not infer smallness
  of the infinite critical norm by bounding every fixed mode separately.
  The static packet obstruction in O2_PERIODIC_RELATIVE_WORK.md remains
  relevant.

No worker assignment, compilation, axiom audit or production admission
is made by this note. The universal O2 closure signal is withheld.
