# O2 — capped critical energy and high-high-high reduction

Scope: native periodic mean-zero Leray–Hopf witnesses, finite d>=5, nu>0.
Status: on-paper reduction, not a proof of universal admission. The main
O2 target remains DimensionalGGHMMSM.HilbertAdmission. All existing
source and evidence classifications remain unchanged.

## 1. Bounded multiplier and exact kinetic defect

Put q=d-4, rho(k)=2*pi*|k|, and for R>=1 define, on nonzero modes,

    m_R(k) = min(rho(k)^q, R^q),
    l_R(k) = R^q - m_R(k).

Both multipliers may be assigned zero at the zero mode; every velocity
here has mean zero. M_R and L_R denote the corresponding operators.
L_R has finite Fourier support. M_R is bounded. Define

    E_R(u) = sum m_R(k)|u_hat(k)|^2,
    D_R(u) = sum m_R(k)rho(k)^2|u_hat(k)|^2.

E_R is finite at every trace. D_R is integrable on finite time slabs,
using the actual native weak gradient and Parseval. In particular no
critical Sobolev regularity is being assumed. Monotone convergence gives
D_R increasing to the squared critical H^((d-2)/2) charge.

Write B(a,b,c)=int (a.grad)b . c. When c is a smooth finite Fourier
polynomial this is defined as -int (a.grad)c . b for solenoidal a.
This extends the meaning of B to the native L² velocities with
polynomial tests. If the terms are integrable, B(a,b,c)=-B(a,c,b).

Use w(t)=(t-S)^(q+1) on [S,S+1]. Let E_0=||u||_2^2 and
D_0=||grad u||_2^2. The actual nonnegative weighted energy defect is

    A(S,u) = int w' E_0 - E_0(S+1) - 2*nu int w D_0 >= 0.

To establish this sign with no kinetic differentiability, multiply the
strong energy inequality starting at almost every r in (S,S+1) and
ending at S+1 by w'(r)>=0, then integrate in r. Tonelli and w(S)=0,
w(S+1)=1 give the displayed inequality, including the actual right
endpoint. All ordinary energy integrals are finite.

For the actual finite multiplier L_R, the modal identities yield

    E_L(S+1)+2*nu int w D_L = int w' E_L - 2 int w B(u,u,L_R u).

This identity is finite-mode absolute continuity, with an arbitrary
polynomial time weight. It is not the energy equality of the whole
weak trajectory. Since E_R=R^q E_0-E_L and D_R=R^q D_0-D_L, subtract:

    E_R(S+1)+2*nu int w D_R+R^q A
       = int w' E_R + 2 int w B(u,u,L_R u).                 (1)

The equality uses A as defined, not A=0. Thus the usual possible
kinetic energy loss is retained with a favorable sign. The identity
has no uncontrolled boundary term at time S.

The scalar time-weight estimate in O2PeriodicSignedWork gives

    w' rho^q <= nu*w*rho^(q+2) + C_(q,nu),

where C_(q,nu)=(q+1)max(1,(q+1)/nu)^q. The same estimate with
rho^q replaced by m_R and rho^(q+2) by rho^2*m_R holds: multiply the
signed coefficient w'-nu*w*rho^2 by m_R<=rho^q if nonnegative,
and use its nonpositivity otherwise. Hence, dropping the nonnegative
terminal energy in (1),

    nu V_R + R^q A <= C_(q,nu) kappa + int w W_R,            (2)

where V_R=int w D_R, W_R=2 B(u,u,L_R u), and
kappa is a common bound for ||u(t)||_2^2 on that window.

## 2. Eliminate every interaction containing a low mode

Fix K>=1. Let v=P_(rho<=K)u, h=u-v. These are physical Fourier
projections and both fields are solenoidal and mean zero. The low
field v is a finite polynomial; h is the original high-frequency
part, not a replacement weak solution.

For almost every time u is H¹. Every trilinear term with at least
one low polynomial is genuinely integrable. The finite-test work
splits exactly as

    W_R = 2 B(v,u,L_R u)
        + 2 B(h,v,L_R u)
        + 2 B(h,h,L_R v)
        + 2 B(h,h,L_R h).

Use the skew identities B(v,u,u)=0 and
B(h,v,u)+B(h,h,v)=0 (expand u=v+h, and B(h,v,v)=0).
All terms in these two cancellations are legitimate by the H¹
slice and the bounded low factor or its bounded gradient.
Substitute L_R=R^q I-M_R for the first three terms only. This yields

    W_R = Mixed_(K,R) + High_(K,R),

    Mixed_(K,R) = -2 B(v,u,M_R u)
                  -2 B(h,v,M_R u)
                  -2 B(h,h,M_R v),
    High_(K,R)  =  2 B(h,h,L_R h).

The all-high term is still paired only with a finite Fourier test.
In particular the invalid unrestricted cubic energy equality for
a rough H¹ field in high dimension has not been used.

## 3. Uniform multiplier bound for mixed terms

For nonzero input/output frequencies l,k with k=l+j, the nonsharp
spectral gap rho(l)>=1 and triangle inequality give

    rho(k) <= (1+rho(j))*rho(l),
    m_R(k) <= (1+rho(j))^q*m_R(l).

The second inequality follows by applying the first to the power q
and using R^q <= (1+rho(j))^q R^q. It holds uniformly in R>=1.
The zero output can be omitted from weighted norms; the input
fields in the following estimates have no zero mode.

Put

    L_K = sum_(0<rho(j)<=K) |v_hat(j)|.

Finite convolution and the triangle inequality in weighted l² give

    ||M_R^(1/2)((v.grad)u)||_2
       <= (1+K)^(q/2) L_K D_R^(1/2),

    ||M_R^(1/2)((h.grad)v)||_2
       <= K(1+K)^(q/2) L_K E_R^(1/2).

For the first line each fixed low advecting mode j shifts the
weighted l² sequence of the derivatives of u. For the second each
fixed low differentiated mode j shifts the weighted l² sequence
of h and costs at most rho(j). These are finite shift sums, not
an assumption of absolute summability of the full velocity.

By Cauchy–Schwarz in the physical weighted l² space, using
E_R<=D_R because all nonzero radii are at least one, the first two
mixed pairings together cost at most

    2(1+K)^(q/2+1) L_K D_R.

For the third use skew symmetry against M_R v:

    2|B(h,h,M_R v)| = 2|B(h,M_R v,h)|
       <= 2||grad M_R v||_infty ||h||_2²
       <= 2 K^(q+1) L_K D_R.

Here m_R(j)<=rho(j)^q and ||h||_2²<=E_R<=D_R.
Thus the entire mixed work satisfies

    |Mixed_(K,R)| <= 4(1+K)^(q+1)L_K D_R.

Lattice point counting and Bessel give

    L_K <= #(rho<=K)^(1/2)||u||_2
        <= 3^(d/2)(1+K)^(d/2)||u||_2.

Consequently, uniformly in the cap radius R,

    |Mixed_(K,R)| <= C_d (1+K)^(q+1+d/2)||u||_2 D_R,
    C_d = 4*3^(d/2).                                       (3)

Only polynomial low factors and bounded multipliers were used.
The bound extends to the stated H¹ slices by L²/H¹ approximation.

## 4. A growing low-mode region is unconditionally absorbable

The previously derived physical Poincare/energy estimate gives
||u(t)||_2 <= ||a||_2 / sqrt(2*nu*t), uniformly over all native paths.

Let alpha=q+1+d/2=(3d-6)/2 and choose

    K(S) = S^(1/(4*alpha)) = S^(1/(6d-12)),  S>=1.

Then for every t in [S,S+1],

    C_d (1+K(S))^alpha ||u(t)||_2
       <= C_d 2^alpha ||a||_2/(sqrt(2*nu) S^(1/4)).

For any fixed theta>0 there is one common finite S_0 after which
this coefficient is at most theta*nu, for every path and R.
Thus every mixed interaction in a growing low-frequency region
is absorbed, without a new nonlinear regularity hypothesis.

In (2) put

    H_R(S,u) = int_S^(S+1) w(t) High_(K(S),R)(u(t)) dt,
    Kappa(S) = ||a||_2²/(2*nu*S).

Then at such late windows

    (1-theta)*nu V_R
       <= C_(q,nu) Kappa(S) + H_R(S,u) - R^q A(S,u).        (4)

## 5. Residual endpoint, genuinely still open

The remaining sufficient condition, named
O2_PERIODIC_CAPPED_ALL_HIGH_DEPLETION, is:

For each admissible a choose 0<=eta<1. For each epsilon>0 and each
sufficiently large S_0 there is a common finite H such that every
native path has a window [S,S+1] inside [S_0,H], and for arbitrarily
large R,

    H_R(S,u) - R^q A(S,u) <= eta*nu*V_R(S,u) + epsilon.

Choose theta=(1-eta)/2. By (4), V_R is then uniformly bounded by
(C_(q,nu) Kappa(S)+epsilon)/((1-theta-eta)nu) along an unbounded
sequence of R. The charges are nonnegative and monotone in R, so
the bound extends to the entire critical integral. On the final
half-window w>=2^(-(q+1)), giving an average critical squared norm
at most

    2^(q+2) (C_(q,nu) Kappa(S)+epsilon)/((1-theta-eta)*nu).

Choose S_0 large and epsilon small to make this strictly less than
(nu/(2D))² by a common margin. The native supremum of essential
infima up to H then meets O2.

The new route differs from the original hard-cutoff
LateRelativeDepletion: it retains the kinetic defect and explicitly
removes mixed work. We assert sufficiency, not equivalence to the
older criterion. In particular even this all-high estimate cannot
be concluded merely from small kinetic and gradient energies,
finite-mode convergence, or trilinear antisymmetry. The earlier
static concentration obstruction does not disappear. No universal
high-dimensional eventual regularity or O2 closure is claimed.

All mathematical calculations above are on paper. Formal integration
of the native capped balance, low/high decomposition and mixed Fourier
estimates still requires Lean implementation and matching native work
checks. No local Lean, hashing, branch change, provider-pin adoption
or final certification is performed.
