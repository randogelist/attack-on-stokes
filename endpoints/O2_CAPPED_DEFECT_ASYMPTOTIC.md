# O2 — exact capped receiver and defect asymptotics

Status: A-tier target, open. This note gives an on-paper consequence
of the capped balance and records the new conditional Lean receiver.
No native compiler pass, axiom audit or production admission is claimed.

The receiver is Spine.Bridges.O2PeriodicCappedAdmission.
O2_PERIODIC_ADMISSION_OF_CAPPED_HIGH_DEPLETION at source commit
20d6ab9a49380eb20b0295ccfcbed6eb2a6a48db.
Its sole additional nonlinear premise is CappedHighDepletion, for a
fixed arbitrary low-frequency band K>=1. Native source dependencies
remain uncompiled. In particular the previously registered growing-band
derivation on paper is not needed for this receiver.

## 1. Normalized cap limit

Fix d>=5, q=d-4>0, viscosity nu>0, one actual mean-zero native LH
trajectory u and a fixed unit interval I=[S,S+1], S>=0.
Let w=(t-S)^(q+1) and m_R(k)=min(rho_k^q,R^q).

For fixed k, m_R(k)/R^q tends to zero as R tends to infinity,
and is bounded by one. Kinetic Parseval at every nonnegative time
and gradient Parseval at almost every time yield

    E_R(u(t))/R^q -> 0 for every t>=0,
    D_R(u(t))/R^q -> 0 for almost every t>=0.

The dominating functions are the actual kinetic energy e(t) and
the actual dissipation g(t). The former is bounded by the initial
kinetic energy, the latter integrable on I. Consequently, by dominated
convergence in time,

    E_R(u(S+1))/R^q -> 0,
    int_I w' E_R / R^q -> 0,
    V_R/R^q = int_I w D_R / R^q -> 0.

These are fixed-path, fixed-window limits. No uniformity over all
weak paths is asserted.

## 2. Defect readout from the high transfer

For fixed K, the mixed-work estimate gives

    |M_R| <= 4(1+K)^(q+1) sup_(t in I) L_K(u(t)) * V_R,

where M_R=int_I w mixedCapWork and
L_K=sum_(rho_j<=K) |u_hat(j)|. The supremum is bounded by the finite
number of low modes times ||a||_2. Thus M_R/R^q tends to zero.

The exact finite-complement identity is

    E_R(S+1)+2nu V_R+R^q A
       = int_I w' E_R+M_R+H_R,

with A=kineticDefect(q,S,u)>=0 and H_R=int_I w highCapWork.
Dividing by R^q and using the preceding limits gives

    lim_(R->infty) H_R/R^q = A.

Equivalently H_R-R^q A=o(R^q). This identifies the leading
high-frequency contribution with the kinetic defect. In particular
one must not discard the defect or treat a nonzero limiting normalized
high transfer as a proof of singularity.

## 3. The missing estimate concerns the unnormalized remainder

The preceding o(R^q) relation does NOT imply a bound of the form

    H_R-R^q A <= eta nu V_R+epsilon,  eta<1,

nor boundedness of V_R. Both the remainder and V_R may be unbounded
while being o(R^q).

A more precise diagnostic follows by using the scalar time-weight
absorption with any positive viscosity fraction delta nu instead of
nu. It gives

    int_I w' E_R <= delta nu V_R+C_(q,delta nu) int_I e.

For a fixed K, any theta>0 can be achieved uniformly in R and paths
on sufficiently late windows by the mixed-work estimate:

    |M_R| <= theta nu V_R.

The exact balance then implies on those windows

    H_R-R^q A >= E_R(S+1)+(2-delta-theta)nu V_R
                          -C_(q,delta nu) int_I e.

Here E_R(S+1)>=0. If delta+theta<1, an unbounded cofinal
critical dissipation necessarily forces a proportionally large
defect-subtracted high transfer. This is a lower bound, not an
upper bound proving admission. It diagnoses why knowing only the
leading kinetic defect cannot close O2.

## 4. Correct remaining scope

The next substantive target must control that subleading transfer
on the genuine nonlinear trajectory at moving high frequencies.
Neither finite-mode convergence, ordinary energy estimates,
kinetic defect positivity, nor the normalized cap limit alone
supplies the required rate.

The conditional receiver requires a fixed relative margin eta<1
for each datum, arbitrarily late path-dependent unit windows
within a common finite horizon, and cofinal cap radii in each
chosen window. The upper estimate must use the exact capV and
highV on the same path and window. Once it is proved, the
nonnegative spectral limit and the native supremum of essential
infima give O2.

No universal d>=5 critical admission is established here.
