# O2 — genuine short-time nonlinear bursts and the limit of cellwise absorption

Status: on-paper short-time dynamical obstruction, not a proof or
disproof of eventual O2 admission. This result uses actual smooth
periodic Navier-Stokes trajectories on their controlled local
intervals. It does not construct a global singular trajectory.
No native compiler or certification receipt is asserted.

This follows O2_QUARTIC_NORMAL_FORM_OBSTRUCTION.md and
O2_RECENT_LOCAL_QUARTIC_MEMORY.md. The new point is to propagate
the dense-packet positivity into a genuine interval of nonlinear
evolution, rather than only testing the instantaneous quartic
functional on static fields.

Fix d>=5, q=d-4>0, viscosity nu>0, fixed low band K>=1,
and a finite relative coefficient eta>=0.

## 1. Statement

There are a fixed amplitude alpha>=1, a number theta_*>0,
and smooth real mean-zero solenoidal initial data a_N on the
unit torus, indexed by sufficiently large positive integers N,
with actual smooth unforced Navier-Stokes solutions u_N on
[0,theta_*/(alpha N^2)], such that

    kappa_N=||a_N||_2^2=O(N^(2-d)),
    ||grad a_N||_2^2=O(N^(4-d)),

and, on the genuine parabolic-scale interval

    J_N=[theta_*/(2 alpha N^2),theta_*/(alpha N^2)],

for the cap R_N=3N,

    int_(J_N) highCapWork(q,R_N,K,u_N)
          - eta*nu int_(J_N) D_(R_N)(u_N)
        >= c_* N^(-2),                               (1)

with c_*>0 independent of N. The integrals in (1) are signed,
not positive parts of individual Fourier transfers. The fields
have zero kinetic energy defect throughout these smooth intervals.

In particular the quotient of the left side in (1) by kappa_N
tends to infinity. Thus no universal short-cell inequality

    int_J highCapWork <= eta*nu int_J D_R + C*||a||_2^2

with fixed C independent of R and the datum can hold for all
such short physical intervals and all smooth solutions with
small initial energy. The same conclusion holds if the additive
error is bounded by C times the kinetic energy on the interval.

This statement concerns a sequence of different initial data
and short intervals near their initial times. It does NOT
address a fixed datum at arbitrarily late times, nor the
cofinal-cap requirement on one fixed unit window.

## 2. Initial packet and positive derivative of signed work

Use the narrow annular profile from the static obstruction.
Let phi be an even nonnegative nonzero smooth bump supported
in the unit ball of R^d. Fix centers p=e_1 and r=e_2 and small
delta>0. Define the real, even, transverse Fourier amplitude

    B_delta(xi)=sum_(s=+/-1) phi((xi-s*p)/delta) P_xi e_2
             +sum_(s=+/-1) phi((xi-s*r)/delta) P_xi e_3.

Here P_xi is the real orthogonal projection onto xi^perp.
The support S is contained in the four disjoint balls, avoids
zero, and is disjoint from S+S for sufficiently small delta.
All occupied radii are 1+O(delta); generated radii lie within
O(delta) of 0, +/-2p, +/-2r, +/-p +/-r.

On the expanding torus T_N=(R/NZ)^d use the normalized
Fourier coefficients with angular frequencies xi_k=2*pi*k/N.
Let

    vhat_N(k,0)=N^(-d) B_delta(xi_k).

For the moment the viscosity mu is any number in (0,nu].
Write z for these coefficients, F for the actual projected
quadratic forcing, and

    m(k)=min(|xi_k|^q,3^q),
    W_3(v)=sum_(k,j) (m(k)-m(k-j))/2 * T(k,j;v),
    D_3(v)=sum_k m(k)|xi_k|^2|z_k|^2.

At a smooth field all these sums are absolutely convergent.
The native signed pairing and full smooth kinetic cancellation
give exactly

    W_3(v)=2 Re sum_k m(k)<F_k,z_k>
          =2 Re sum_k (m(k)-1)<F_k,z_k>.              (2)

The use of the second identity below is only for smooth
trajectories, not for rough LH paths.

At time zero, z and F have disjoint supports. In particular
W_3(v_N(0))=0 and the viscous part of the derivative of (2)
vanishes. To see the latter carefully, z' = F-mu*|xi|^2 z.
The damping part of z' remains supported on S; its contribution
to F' lies in S+S, disjoint from the support of z. Also
<F,z>=0 mode by mode. Therefore

    W_3'(0)=2 sum_k (m(k)-1)
                 (|F_k(0)|^2 + Re <F'_k(0),z_k(0)>), (3)

and the right-hand expression is independent of mu.

The occupied part of the F' term is the derivative of the
quadratic forcing with one input replaced by F; there is no
damping contribution there.

For fixed delta, lattice Riemann sums give the continuum limit
of N^d times (3). Use the convolution convention

    F_delta(xi)=-i (2*pi)^(-d) P_xi
            int (xi dot B_delta(eta)) B_delta(xi-eta) d eta.

For this fixed profile the scaled coefficients N^d F_k converge
uniformly on their normalized compact supports to F_delta(xi_k).
The output factor xi makes the possible discontinuity of the
projection at zero harmless. The same Riemann-sum argument
applies to the occupied part of N^d F'_k, which is the sum of
the two quadratic replacement convolutions with F_delta.

We check the positivity of this limit as delta tends to zero.
Uniformly on their supports, B_delta=O(1),
F_delta=O(delta^d), and the quadratic replacement convolution
with B_delta and F_delta is O(delta^(2d)). On S the factor
m-1 is O(delta), and the occupied volume is O(delta^d).
Thus the occupied term Re<F'_k,z_k> contributes
O(delta^(3d+1)) to the limit of N^d W_3'(0).

The generated centers 0,+/-2p,+/-2r give
F_delta=O(delta^(d+1)), by the output factor at zero and the
orthogonal advecting polarization at the same-direction centers.
Their total square contribution is O(delta^(3d+2)).

At each cross center h0=s*p+t*r with s,t in {+1,-1},
the leading convolution uses advector near s*p and advected
coefficient near t*r; the reversed leading term vanishes.
The projected output is along e_3. Uniformly on the fixed
radius-two ball in y,

    delta^(-d) F_delta(h0+delta*y)
       -> -i (2*pi)^(-d) t e_3 (phi*phi)(y).

The multiplier m-1 tends to 2^(q/2)-1>0 on these four regions.
Using the outer lattice density (2*pi)^(-d), we conclude that

    lim_(delta->0) delta^(-3d) lim_(N->infty) N^d W_3'(0)
       =8 (2*pi)^(-3d) (2^(q/2)-1) int |phi*phi|^2 >0. (4)

All limits here are sequential: fix sufficiently small delta
first, then take N large. Compact support and uniform
continuity justify the Riemann sums; no solution limit as
delta tends to zero is invoked.

Fix this delta and call the resulting amplitude B. There
exist c_0>0 and N_0 such that, for every N>=N_0 and all
mu in (0,nu],

    N^d W_3(v_N(0))=0,
    N^d W_3'(v_N)(0)>=2c_0.                           (5)

The notation in the second line means the time derivative of
W_3 along the solution at its initial trace.

## 3. Uniform short-time smooth solution on expanding tori

We require actual local solutions for a time independent of
N and of mu in (0,nu]. This is available by the usual
high-order energy estimate with constants independent of
the side length N>=1; the relevant details are as follows.

Use the unnormalized spatial Sobolev norm

    E_s(v)^2=N^d sum_k (1+|xi_k|^2)^s |vhat(k)|^2.

Choose an integer s>d+8. The initial E_s is bounded uniformly
in N, directly from compact support of B and the normalized
coefficient N^(-d)B(xi_k). The estimate

    N^(-d) sum_k (1+|xi_k|^2)^(-h) <= C_(d,h), h>d/2,

holds uniformly for N>=1 by comparison of lattice shells
with their volumes. Consequently, by Fourier Cauchy-Schwarz,

    sum_k (1+|xi_k|^2)^(r/2)|vhat(k)|
         <= C_(d,s,r) E_s(v),    s-r>d/2.

This gives the requisite uniform Sobolev embeddings.

For a finite Fourier Galerkin solution, use the norm formed
by the sum of unnormalized squared derivatives through
order s, uniformly equivalent to E_s^2. In every derivative
of the convection, the term v dot grad(partial^alpha v)
cancels against partial^alpha v by divergence-free
integration by parts. The remaining Leibniz terms contain
two derivatives of v, each of order at most s, with combined
order at most s+1. The factor of lower derivative order
can be estimated in L-infinity by the uniform embedding
above, since s>d+8. The other factor is paid by E_s in L2.
The Galerkin projector and the Leray projector are
orthogonal and commute with derivatives.

It follows that, with an equivalent derivative norm E,

    d/dtheta E^2 + 2mu * (nonnegative higher gradient term)
          <= C_(d,s) E^3.

The viscosity term is favorable and no inverse mu is
needed. The differential inequality gives a common
positive interval [0,Theta] and a uniform E_s bound there,
depending only on B,d,s, not on N or mu. The standard
Galerkin passage on each fixed torus (compactness in
lower Sobolev spaces, and the same differentiated
energy inequality) produces the local classical solution
with this bound. Equivalently one can use the classical
H^s local existence and continuation theorem and the
displayed a priori estimate. Smooth polynomial initial
data and the high-order estimates permit the required
classical differentiations throughout the interval.

The equation and the same uniform product estimates give

    E_(s-2)(partial_theta v_N) <= C,
    E_(s-4)(partial_theta^2 v_N) <= C

on a possibly smaller common interval, uniformly for
0<mu<=nu. Indeed v_theta = mu Delta v-P(v dot grad v);
differentiate once more, with mu bounded by nu, to obtain
the second bound. The projectors are contractions in
all these Fourier Sobolev norms.

For fixed cap 3 the signed cubic evaluation is uniformly
continuous as a trilinear functional in sufficiently high
Sobolev norms. For arbitrary three coefficient sequences
x,y,z, the absolute trilinear sum with this bounded cap
is dominated, up to 3^q and an absolute constant, by

    N^d sum_k |xi_k| |z_k| sum_j |x_j||y_(k-j)|
       <= N^d ||rho*z||_(l2) ||x||_(l1) ||y||_(l2).

The right side is bounded by the product of their
unnormalized high Sobolev norms, using the uniform
embedding just proved. This estimate also applies to
any fixed subset of triads. Differentiating W_3 twice
and inserting v_theta,v_thetatheta thus gives

    |(d/dtheta)^2 [N^d W_3(v_N(theta))]| <= C_W

uniformly on [0,Theta]. The cap dissipation obeys

    N^d D_3(v_N(theta)) <= 3^q E_s(v_N(theta))^2 <= C_D.

These bounds are uniform for every mu in (0,nu].

Choose theta_*>0 with theta_*<=Theta and C_W theta_*<=c_0
(with no extra restriction if C_W=0). By (5) and the
fundamental theorem of calculus,

    N^d W_3(v_N(theta)) >= c_0 theta,   0<=theta<=theta_*.

In particular on [theta_*/2,theta_*],

    N^d W_3(v_N(theta)) >= w_*:=c_0 theta_*/2>0,
    N^d D_3(v_N(theta)) <= C_D.                        (6)

This is persistence on an actual nonlinear solution,
not a scalar model with arbitrary time-dependent transfers.

## 4. Scale back to the original periodic problem

Choose a single alpha>=1 so large that

    alpha*w_* - eta*nu*C_D >= 2.

This choice is possible because (6) holds uniformly
for all mu in (0,nu]. For each N use the solution
with mu=nu/alpha. Define on the unit torus

    u_N(x,t)=alpha*N*v_N(N*x,alpha*N^2*t).

The rescaling preserves solenoidality, periodicity,
reality and zero mean. Direct substitution into the
equation shows that the viscosity is exactly nu.
This is a smooth unforced solution on
[0,theta_*/(alpha*N^2)] with datum a_N.

For the normalized unit-torus norms, the rescaling gives

    ||a_N||_2^2=alpha² N² sum_k |vhat_N(k,0)|²
                       =O(alpha² N^(2-d)),
    ||grad a_N||_2²=alpha² N^4 sum_k |xi_k|² |vhat_N(k,0)|²
                       =O(alpha² N^(4-d)).

The bounded critical cap R_N=3N obeys
m_(3N)(N*xi)=N^q min(|xi|^q,3^q). The derivative in T
contributes one N and the three velocities contribute
alpha³ N³. Since q+4=d, the exact scaling identities are

    W_(3N)(u_N(t))=alpha³ N^d W_3(v_N(theta)),
    D_(3N)(u_N(t))=alpha² N^d D_3(v_N(theta)),
    theta=alpha*N²*t.

By (6) and the choice of alpha, throughout J_N,

    W_(3N)(u_N)-eta*nu D_(3N)(u_N) >= 2alpha².        (7)

For the fixed K>=1, use the previous on-paper fixed-low-band
mixed-work estimate, valid uniformly in the cap at these
smooth slices:

    |mixedCapWork(q,R,K,u)| <= C_(d,q,K) ||u||_2 D_R(u).

The actual smooth energy equality gives
||u_N(t)||_2<=||a_N||_2=O(alpha N^((2-d)/2)),
and D_(3N)(u_N)<=alpha² C_D. Consequently the mixed
part is o(1) uniformly in t on J_N, with alpha,K fixed.
For all sufficiently large N its absolute value is <=alpha².
Subtract this part in (7) to obtain the actual all-high bound

    highCapWork(q,3N,K,u_N)-eta*nu D_(3N)(u_N)
          >= alpha²,   t in J_N.                     (8)

Since |J_N|=theta_*/(2alpha N²), integration gives (1)
with c_*=alpha theta_*/2. The same pointwise inequality
permits any translated/rescaled nonnegative time test
on J_N of a fixed shape and positive integral; it merely
multiplies the lower bound by a fixed positive factor.

The original kinetic energy defect is zero on this smooth
interval. Adding its exact value to the proposed short-cell
estimate does not remove this obstruction.

## 5. What this does and does not obstruct

The estimate concerns the entire signed cap transfer on a
genuine short physical interval. It includes pressure
projection, local phase evolution and all three quartic
replacement terms in its derivative. There is no assumption
of unsigned transfer or arbitrary scalar energy injection.

Its positive integrated excess is O(N^(-2)) from below,
while the physical kinetic energy is O(N^(2-d)). Therefore
the ratio grows at least as a positive constant times
N^(d-4). The short-time rescaling does not supply an
additional power of N sufficient for universal cellwise
absorption with an O(kinetic-energy) error.

This is NOT a counterexample to the prior recent-memory
identity with its late-time start S>=2. In particular,
a full logarithmically enlarged lookback interval there
can extend before the initial trace of the local solutions
constructed here. It is also not a counterexample to a
uniformly small fixed-unit-window estimate for a single
datum, or a demonstration that a global native path
has divergent critical dissipation.

A possible proof of the remaining O2 premise must control
the recurrence or cumulative signed contribution of these
short-scale events on late windows, rather than assuming
each parabolic cell has an energy-paid cancellation.
Even a perfectly regular solution can have such positive
short-time transfers at arbitrarily small ordinary energy.

The quantitative signed late-window tail condition from
O2_RECENT_LOCAL_QUARTIC_MEMORY.md remains OPEN. This note
does not replace it by an unsupported cancellation claim
or alter its common-horizon and cofinal-cap quantifiers.

No new Lean receiver, compiler execution, hashing, branch
change, provider pin adoption or evidence promotion is made.
