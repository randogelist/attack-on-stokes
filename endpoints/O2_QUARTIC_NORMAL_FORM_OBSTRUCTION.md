# O2 — exact sweeping cancellation and quartic normal-form obstruction

Status: on-paper identities and a static counterexample to an
instantaneous estimate. Not a counterexample to Navier-Stokes or
eventual critical admission. The existing conditional receiver and
its evidence classification are unchanged.

Scope: d>=5, q=d-4>0, nu>0, periodic real mean-zero solenoidal
fields. For the static analysis use smooth trigonometric
polynomials, so every nonlinear Fourier series appearing below
is finite. The original signed memory route on rough native paths
is retained, with its order of summation.

## 1. Signed quartic notation

For nonzero modes let z_h be the complex velocity coefficient,
kappa_h=2*pi*h, rho_h=|kappa_h|, and let P_h be the orthogonal
projection onto the transverse complex vector space. Put

    B_k(x,y)=(-i <kappa_k,x>_C) y,
    F_h(z)=P_h sum_j B_h(z_j,z_(h-j)),
    C_k(x,y,v)=2 Re <B_k(x,y),v>_C.

The convention for the complex inner product is conjugate-linear
in the first slot. C_k is real trilinear.

Write l=k-j, x=(k,j), and define

    T_x=C_k(z_j,z_l,z_k),
    Q_x=C_k(F_j,z_l,z_k)+C_k(z_j,F_l,z_k)+C_k(z_j,z_l,F_k),
    Lambda_x=rho_k^2+rho_j^2+rho_l^2.

These are precisely the transfer and the projected replacement
terms of O2PeriodicTriadEvolution and O2_SIGNED_TRIAD_MEMORY.md.
At a static polynomial the same expressions are defined without
assuming the field occurs on a chosen native trajectory.

The native signed equation is T_x'+nu Lambda_x T_x=Q_x.
For a finite triad set P avoiding Lambda_x=0, a time weight w
and constant coefficients c_x, integration by parts gives

    int_s^b w sum_(x in P) c_x T_x
      = int_s^b w sum_(x in P) c_x Q_x/(nu Lambda_x)
        + int_s^b w' sum_(x in P) c_x T_x/(nu Lambda_x)
        - [w sum_(x in P) c_x T_x/(nu Lambda_x)]_s^b.  (1)

All terms are actual finite-mode absolutely continuous or
integrable quantities on a native slab. Passing P to the whole
lattice in the individual terms requires a separate argument;
(1) is NOT an unrestricted quartic Fubini assertion.

## 2. Exact cancellation of constant sweeping

Temporarily add a real constant vector b to the velocity, leaving
all nonzero modes unchanged. At h!=0 the extra quadratic forcing
is

    -i (kappa_h dot b) z_h.

Indeed the contribution with advector b is the displayed term;
the contribution with differentiated input b vanishes by
kappa_h dot z_h=0. The remaining term is transverse, so P_h
does not change it.

For a triad of nonzero modes write theta_h=kappa_h dot b.
In the three replacements the respective contributions to the
complex pairing are multiplication by i theta_j, i theta_l,
and -i theta_k. Their sum is zero because theta_k=theta_j+theta_l.

Thus

    C_k(-i theta_j z_j,z_l,z_k)
      +C_k(z_j,-i theta_l z_l,z_k)
      +C_k(z_j,z_l,-i theta_k z_k)=0.                  (2)

The cancellation is before the positive part or absolute value
is taken. It holds for arbitrary transverse complex amplitudes,
including zero amplitudes. It also follows by differentiating
the Galilean phase identity for the three factors.

Consequently, the quartic supply of every nonzero triad is
unchanged by constant sweeping. This is an algebraic comparison;
the native path itself remains mean-zero. Equation (2) does not
assert an estimate for general small but nonzero advecting modes.

## 3. Exact equal-radius square identity

Let m_R(h)=min(rho_h^q,R^q), R>=1, and
m_R(L)=min(L^q,R^q). Define the instantaneous quartic normal form

    N_R,K(z)=sum_(x all-high at K)
          (m_R(k)-m_R(l)) Q_x/(2 nu Lambda_x).

Here all-high means rho_k,rho_j,rho_l>K. Take K>=0, omitting
zero-denominator triads, which have zero transfer. Write N_R
for the unrestricted form.

On real transverse sequences the signed involution
tau(k,j)=(k-j,-j) gives T_(tau x)=-T_x. Since F has the same
reality and transversality, apply this identity to z+epsilon F
and differentiate at epsilon=0. It follows algebraically that

    Q_(tau x)=-Q_x.

Also Lambda_(tau x)=Lambda_x, and the difference of multipliers
changes sign. This justifies pairing missing-tested-slot terms
without invoking a full unweighted cubic series.

Suppose the support of z lies exactly at one angular radius L>0.
If both tested modes k,l are occupied, their weights are equal
and the summand vanishes, regardless of which slot is replaced.
A nonzero remaining summand therefore has precisely one missing
tested mode, with the other tested slot and the advector occupied.
Use the involution to place the missing mode at the output h=k.
The two equal contributions cancel the factor 1/2. For each h
all occupied inputs have radius L, hence the denominator is
rho_h²+2L² and the input multiplier is m_R(L). Only F_h can
replace the missing tested slot.

Summing over its advecting input gives the full unprojected
convection at h paired with the projected forcing F_h. Orthogonal
projection makes that pairing equal to ||F_h||². Thus the exact
identity is

    N_R(z) = (2/nu) sum_h
       ((m_R(h)-m_R(L))/(rho_h²+2L²)) ||F_h(z)||².     (3)

Modes at radius L contribute zero on the right, and F_0=0.
If L>K, the corresponding all-high formula restricts the
output sum to rho_h>K. The two occupied input slots already
satisfy the mask.

In particular (3) is nonnegative if all generated modes have
radius at least L, and strictly positive if some higher mode
with a strictly larger cap weight has nonzero forcing.

Example: take p=e_1, r=e_2 in Z^d, with real coefficients
z_(+/-p)=alpha e_2 and z_(+/-r)=alpha e_3, alpha>0.
The support radius is L=2*pi. Each field is transverse and
real by opposite-frequency symmetry. The same-direction
interactions vanish. The nonzero generated modes are
+/-p +/-r, of radius sqrt(2)L. For each of the four outputs
h, the nonzero advector is +/-p and the result is purely
imaginary along e_3, already transverse:

    ||F_h||=L alpha².

For R>=sqrt(2)L and 0<=K<L, (3) gives exactly

    N_R,K(z)=(2/nu)(2^(q/2)-1) L^q alpha^4 >0.         (4)

Here the entire instantaneous cubic transfer T is zero because
no generated mode is initially occupied. The positive quartic
term reflects generation of new modes. It is not a pressure
artifact or a sign error. For q=0 the normal form vanishes.

The example shows that cancellation (2) cannot be upgraded to a
universal nonpositivity identity for the signed quartic source.

## 4. A dense packet obstruction at the critical scaling

The four-mode example alone does not disprove a bound using
small kinetic energy at arbitrarily high frequencies. To test
that claim in d>=5, use a dense, narrow annular packet.

Work first with a dimensionless continuum variable xi in R^d.
Choose a smooth, even, nonnegative, nonzero bump phi supported
in the unit ball. Fix centers p=e_1 and r=e_2. For small
delta>0 define the real even, transverse, compactly supported
amplitude B_delta by

    sum_(s=+/-1) phi((xi-s*p)/delta) P_xi e_2
    +sum_(s=+/-1) phi((xi-s*r)/delta) P_xi e_3.

The support stays away from zero, where no choice of P_0
affects this definition. Let S be the union of the four support
balls. For sufficiently small delta, S and S+S are disjoint.
The latter lies in disjoint O(delta) neighborhoods of
0, +/-2p, +/-2r, and +/-p +/-r.

Define the continuum quadratic forcing

    F_delta(xi)=-i P_xi int (xi dot B_delta(eta))
                                     B_delta(xi-eta) d eta.

Take the cap radius 3, so all occupied and generated modes
are uncapped for small delta. Define J_delta by the continuum
version of N_R with nu=1, rho=|xi|, and the actual F_delta in
the three replacement slots. All integrals are finite:
two occupied amplitudes and one generated amplitude confine
the variables to compact sets; at least two radii are
bounded away from zero, so Lambda has a positive lower bound.

The following expansion holds as delta tends to zero:

    J_delta = 2 sum_(h0)
        ((|h0|^q-1)/(|h0|²+2))
        int_(ball near h0) |F_delta(xi)|² d xi
        + O(delta^(3d+1)).                            (5)

Here the sum is over the generated centers above. The
constant in the error may depend on d,q,phi.

Derivation of (5):
* All three original amplitudes cannot be simultaneously
  nonzero on a triad, since S and S+S are disjoint. A nonzero
  replacement has two occupied slots and one generated slot.
* If the missing slot is the advector, both tested radii are
  1+O(delta), so the cap difference is O(delta). The forcing
  is O(delta^d), other amplitudes O(1), the two free variables
  range over volume O(delta^(2d)), and Lambda is bounded below.
  These contributions are O(delta^(3d+1)).
* For the missing tested slot, pair the two orientations by
  the exact involution. Fix the generated output xi near h0.
  Replace the multiplier quotient
  (|xi|^q-|xi-eta|^q)/(|xi|²+|eta|²+|xi-eta|²)
  by (|h0|^q-1)/(|h0|²+2).
  Its uniform error is O(delta): q is a positive integer and
  the denominator stays positive. The resulting replacement
  error is O(delta^(3d+1)) by the same volume estimate.
* Now the constant weight can be pulled through the eta
  integral. The remaining pairing of the full unprojected
  convolution with F_delta is exactly ||F_delta||². This
  yields (5), including its sign, without a positivity
  assumption on individual forcing contributions.

At h0=0 the output derivative gives F_delta=O(delta^(d+1)).
At h0=+/-2p or +/-2r the same-direction advecting polarization
is orthogonal to the center output, again giving
F_delta=O(delta^(d+1)). Their total square contributions
are O(delta^(3d+2)), since each output region has volume
O(delta^d).

For each cross center h0=s*p+t*r with s,t in {+1,-1},
the leading ordered interaction with advector near s*p has
polarization e_2 and advected field near t*r has polarization
e_3. The reversed leading contribution vanishes. The output
projection leaves e_3 unchanged at h0. By rescaling the
convolution variable and uniform convergence on its compact
support,

    delta^(-d) F_delta(h0+delta y)
       -> -i t e_3 (phi*phi)(y).

The convergence is bounded and uniform for y in the fixed
radius-two ball; away from the support both sides vanish.
Hence each such square integral divided by delta^(3d)
tends to the positive number J_phi=int |phi*phi|².

Since |h0|=sqrt(2), (5) now implies

    delta^(-3d) J_delta -> 2(2^(q/2)-1) J_phi >0.

Fix once and for all a sufficiently small delta with
J_delta>0. This fixes B=B_delta and F_delta. No singular
continuum limit is subsequently used.

## 5. Periodic Riemann-sum realization

For Lattice k in Z^d and integer N tending to infinity take
the finite real transverse Fourier field with coefficients

    z_k^(N)=alpha N^(1-d) B(2*pi*k/N),

with alpha>0 fixed. For sufficiently large N its support
avoids zero. Reality follows from B being real and even.
Every such field is a smooth periodic trigonometric polynomial.

Set the cap radius R_N=3N. All the occupied and generated
modes are uncapped, since their normalized radii are below 3.
Ordinary Riemann sums, of mesh 2*pi/N, give

    ||u_N||_2²
        = alpha² N^(2-d) ((2*pi)^(-d) int |B|²+o(1)),
    ||grad u_N||_2²
        = alpha² N^(4-d) ((2*pi)^(-d) int |xi|²|B|²+o(1)),
    D_(R_N)(u_N)
        = alpha² (D_*+o(1)),
    D_*=(2*pi)^(-d) int |xi|^(q+2)|B|² >0.

The exponent in the last expression is q+4-d=0.
The first two energies tend to zero in d>=5.

For the projected forcing, uniformly on its normalized compact
support, the lattice convolution gives

    F_k(z^(N))/(alpha² N^(3-d))
         = (2*pi)^(-d) F_delta(2*pi*k/N)+o(1).

Uniformity follows by uniform continuity of the compact
convolution integrands as the output parameter ranges in a
compact set. The projection is bounded; its possible
direction discontinuity at zero is harmless because the
unprojected output contains the factor xi and vanishes
uniformly there. In the quartic summands the denominator
Lambda/N² is bounded away from zero on every nonzero
replacement, since two occupied radii are near 1.

Each quartic replacement before the outer weight scales as
alpha^4 N^(6-3d), the weight divided by Lambda contributes
N^(q-2)/nu, and the double lattice sum contributes N^(2d).
Thus the same critical exponent q+4-d=0 gives

    N_(R_N)(u_N)
       = (alpha^4/nu)(J_*+o(1)),
    J_*=(2*pi)^(-3d) J_delta >0.                       (6)

For each fixed K>=0, the all-high mask has the same limit.
The occupied slots eventually all exceed K. The only omitted
generated slots have normalized radius <=K/N, tending to zero.
Their contribution tends to zero: the normalized integrands
are uniformly bounded with compact support, and the omitted
region in the two free variables has vanishing measure.
This last assertion can be proved by counting the O_K(1)
possible generated lattice frequencies and O(N^d) possible
occupied frequencies, rather than O(N^(2d)) pairs. Therefore

    N_(R_N),K(u_N)
       = (alpha^4/nu)(J_*+o(1)).                       (7)

This argument uses lattice Riemann sums of compact continuous
functions (or bounded functions with the harmless zero set
removed), not any assertion about evolution of these fields.

## 6. Consequence for instantaneous absorption

For every fixed viscosity, fixed low cutoff K and finite
eta>=0, choose alpha so large that

    (alpha^4/nu) J_* > eta nu alpha² D_*.

Then along the constructed polynomial sequence both physical
kinetic and gradient energies tend to zero, while

    lim_(N->infty) [N_(R_N),K(u_N)-eta nu D_(R_N)(u_N)] > 0.

In particular there is NO universal instantaneous inequality
of the form

    N_R,K(u) <= eta nu D_R(u)
                  + omega(||u||_2,||grad u||_2),

with omega tending to zero at (0,0), uniform in R and valid
for all smooth real solenoidal mean-zero fields.

This is a static obstruction to the proposed normal-form
estimate. It retains the full signed three-slot replacement,
the Leray projection, and the inverse triad damping rate.
It does NOT concern the time-integrated signed memory along a
genuine nonlinear path. It does NOT disprove O2 or a
time-dependent cancellation estimate.

The normalization by the damping rate gains two powers of
frequency but raises the interaction degree from cubic to
quartic. At the critical concentration scaling those effects
balance exactly. Thus one cannot close the remaining O2
obligation simply by iterating the same instantaneous
normal-form transformation and assuming small physical energy
absorbs the resulting local quartic term.

The viable next input must genuinely use the temporal
correlations of the signed nonlinear source, or another
non-instantaneous native structural property. Keep the
existing defect-subtracted signed memory receiver and its
common-horizon quantifier. No unconditional higher-dimensional
admission, compiler execution, provider pin change or
certification follows from this note.
