# O2 — signed triad memory and the limitation of normalized coherence

Scope: native periodic mean-zero LH paths, d>=5, q=d-4, nu>0.
Status: on-paper identities, unconditional inherited-term estimate,
and a remaining signed nonlinear obligation. No universal admission
or native compiler/certification receipt is asserted.

This follows O2_COHERENT_TRIAD_DIMENSION.md. The new route retains the
actual signed transfer throughout the time evolution rather than
assuming decay of the normalized coherent interaction count.

## 1. The normalized direction has no explicit viscous damping

For a fixed mode h write

    z_h(t)=u_hat(h,t), F_h(t)=P_h convForce(u(t),h),
    c_h=nu*rho_h², z_h'=F_h-c_h z_h.

The native modal primitive agrees with the physical trace on every
finite slab. Thus z_h is absolutely continuous on compact time
intervals, and the differential equation holds almost everywhere in
their interiors. On an interval where A_h=|z_h| is nonzero, define
p_h=z_h/A_h, using the underlying real Hilbert inner product.

The norm and quotient rules give a.e.

    A_h' = Re <p_h,F_h> - c_h A_h,
    p_h' = (F_h - Re <p_h,F_h> p_h)/A_h.              (1)

The numerator is the real orthogonal projection of F_h onto the
orthogonal complement of p_h. In particular

    |p_h'| <= |F_h|/A_h.

Both conclusions are on intervals with nonzero amplitude. There
is no derivative assertion across an amplitude zero.

For a fixed nonzero triad k=j+l with min(rho_k,rho_l)>0, the
normalized signed transfer T/P from the preceding coherence note
is a real trilinear expression in the three unit directions, divided
by a fixed geometric factor. Transversality in the advecting slot
gives both derivative bounds, with coefficient at most one for
unit directions. The positive radial orientation and positive-part
map have Lipschitz constant one. A telescoping trilinear difference
and (1) therefore give, as long as all three amplitudes are nonzero,

    |gamma_+(k,j;t)-gamma_+(k,j;s)|
       <= sum_(h=k,j,l) int_s^t |F_h(r)|/A_h(r) dr.

Slots are counted with multiplicity if indices coincide. On a
compact interval contained in the nonzero set, all denominators
have positive minima by modal continuity.

This establishes the actual direction dynamics. It does NOT give
a common all-frequency phase-variation bound: ordinary energy
gives no uniform lower bound on the nonzero amplitudes.

More fundamentally, gamma_+ is unchanged by independent positive
real rescalings of the three Fourier coefficients. In particular
the pure heat map z_h -> exp(-nu rho_h² delta) z_h preserves every
normalized coherent row at every finite delta.

Take the disjoint boxes in section 6 of the preceding coherent
dimension note at arbitrarily separated scales, and choose their
nonzero amplitudes to decay faster than exp(-L_n²). This defines
a real solenoidal mean-zero analytic spatial field with Gamma_N
infinite for every fixed N. The heat map preserves these counts
while producing arbitrarily small kinetic and high-order norms.
This is a static/linear-heat obstruction, NOT an assertion that
the nonzero-transfer field follows a heat trajectory under NSE.
Thus even analytic smoothing does not imply the normalized row
hypothesis by a spatial estimate. Its necessity for regularity
was never asserted.

## 2. Exact damped signed trilinear identity

Use the real trilinear map, with k fixed,

    C_k(a,b,c)=2 Re <(-i <kappa_k,a>_C) b, c>_C.

The convention for the complex inner product is conjugate-linear
in its first argument. The real part makes C_k real trilinear
under either equivalent notation for the energy pairing.

For x=(k,j), l=k-j, the actual signed transfer is

    T_x(t)=C_k(z_j(t),z_l(t),z_k(t)).

Set Lambda_x=rho_j²+rho_l²+rho_k², and define the signed nonlinear
resupply

    Q_x(t)=C_k(F_j(t),z_l(t),z_k(t))
          +C_k(z_j(t),F_l(t),z_k(t))
          +C_k(z_j(t),z_l(t),F_k(t)).

All terms are well-defined at each physical slice. Each is
time-integrable on a compact nonnegative slab because the fixed
mode forcing is integrable and the other two modal traces are
continuous and bounded there.

The real trilinear product rule for the three absolutely continuous
modal traces yields the exact a.e. derivative

    T_x' + nu Lambda_x T_x = Q_x.                    (2)

The fixed-mode integrating factor then gives for EVERY 0<=s<=t,

    T_x(t)=exp(-nu Lambda_x(t-s))*T_x(s)
         + int_s^t exp(-nu Lambda_x(t-r)) Q_x(r) dr.  (3)

No initial critical norm and no good-time energy restart is needed.
In particular the nonlinear term is the actual signed quartic
forcing, not an arbitrary source in an unsigned comparison model.

The established antisymmetry T_(tau x)=-T_x with
tau(k,j)=(k-j,-j), and Lambda_(tau x)=Lambda_x, imply
Q_(tau x)=-Q_x almost everywhere by (2). Countability permits a
common full-measure set for all triads on each finite slab.
This fact concerns the actual projected forcing in Q.

## 3. Uniform all-cap inherited contribution

For R>=1 let m_R(k)=min(rho_k^q,R^q), and

    c_R(x)=(m_R(k)-m_R(l))/2.

Use the invariant all-high mask P_K(x) meaning that all three
radii exceed a fixed K>=1. The same estimate below works without
the mask as well. Define the inherited transfer by

    I_R,K(s,t)=sum_(x in P_K)
                   c_R(x) exp(-nu Lambda_x(t-s)) T_x(s).

For t>=s+delta with delta>0 this series converges absolutely and
is bounded uniformly over R,K. Indeed let
M_x=max(rho_k,rho_j,rho_l). Using the conservative transfer bound,
kinetic Parseval and the cap comparison gives

    |c_R T_x(s)| <= 2 M_x^(q+1) ||u(s)||_2³.

Since M_x²<=Lambda_x and rho_k²+rho_j²<=Lambda_x,

    M_x^(q+1) exp(-nu delta Lambda_x)
       <= B_(q,nu,delta) exp(-(nu delta/2)(rho_k²+rho_j²)),

where

    B_(q,nu,delta)=sup_(r>=0) r^(q+1) exp(-nu delta r²/2)
                 = ((q+1)/(e nu delta))^((q+1)/2).

The Gaussian lattice sum
G_(d,nu,delta)=sum_(k in Z^d) exp(-nu delta rho_k²/2)
is finite (a finite product of convergent one-dimensional
Gaussian series). Thus

    |I_R,K(s,t)| <= C_(d,q,nu,delta) ||u(s)||_2³,
    C_(d,q,nu,delta)=2 B_(q,nu,delta) G_(d,nu,delta)². (4)

Every subseries obeys the same absolute bound.

For S>=1 set s=S-1, delta=1, and t in [S,S+1]. The previously
established all-trace exponential kinetic depletion gives

    |I_R,K(S-1,t)|
         <= C_(d,q,nu,1) ||a||_2³ exp(-3nu(S-1)).

With w=(t-S)^(q+1), the corresponding integrated inherited
term obeys the same bound because 0<=w<=1 and the window length
is one. This tends to zero uniformly in the path family and in
ALL cap radii, even when the initial critical sum is infinite.

## 4. Genuine signed memory; preserve the order of summation

For each fixed cap and cooled observation time, define

    M_R,K(s,t)=sum_(x in P_K) c_R(x)
                     int_s^t exp(-nu Lambda_x(t-r)) Q_x(r) dr.

This is a sum of the signed TIME-INTEGRATED terms, not an
integral of an unrestricted absolute quartic series.

By (3) its individual terms are the difference of the
actual capped transfer term and the inherited term. The former
is absolutely summable by the native finite-complement identity,
and the latter by (4). Hence the displayed signed memory sum is
genuinely absolutely convergent at each cooled observation time:

    highCapWork(R,K,u(t))=I_R,K(s,t)+M_R,K(s,t).       (5)

Time measurability and integrability hold on the cooled unit
window for each fixed R. For clarity, write
ell_R(k)=R^q-m_R(k). The original cap-difference series satisfies

    sum_x |c_R T_x(t)| <= sum_(k,j) ell_R(k)|T(k,j;t)|
                       <= 2 ||a||_2³ sum_k ell_R(k) rho_k.

Here the first inequality uses the native involution, and the
second uses row Cauchy-Schwarz and actual kinetic energy.
Only finitely many k with rho_k<R contribute. This gives
a time-uniform bound at fixed R. The inherited term has the
uniform-in-R bound (4). Therefore the memory series has an
integrable absolute sum on the cooled unit window as well.

This justifies integration of the signed memory after its inner
time integration. It does NOT justify swapping the sum with the
inner quartic integral after taking absolute values of Q_x.
The latter could require an unavailable extra estimate.

## 5. Remaining defect-subtracted nonlinear condition

Let V_R be the actual weighted capped dissipation and A>=0
the original weighted kinetic defect on [S,S+1]. By (5), the
sufficient all-high condition can be reduced to the nonlinear
memory alone:

    int_S^(S+1) w(t) M_R,K(S-1,t) dt - R^q A
           <= eta nu V_R + eps,    0<=eta<1.          (6)

It must hold with the same per-datum margin and common-horizon
late-window quantifiers as CappedHighDepletion, for cofinal caps
on the selected window. The inherited term costs an additional
explicit exponentially small error independent of R. Choose the
start time late enough to make that error arbitrarily small,
then use the existing capped receiver with a split error budget.

Equation (6) is not asserted unconditionally, nor claimed strictly
weaker than critical regularity. Its advantage is that every
inherited cubic transfer has now been removed at all frequencies,
and all newly created transfer is represented by a signed,
damped, pressure-projected quartic memory. This isolates what must
be controlled on the actual nonlinear trajectory rather than
trying to bound amplitude-independent coherent counts by energy.

The next analytical question is whether signed cancellation in
the three replacement terms of Q gives a bound for (6).
Taking absolute values of each quartic term and using only the
ordinary energy bound does not yet establish it.

No change of project goal, provider pin, or evidence tier is made.
