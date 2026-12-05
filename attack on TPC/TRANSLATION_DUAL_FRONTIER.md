# Translation annihilator finite dual construction

This candidate refines the differential-polynomial B-Tier construction in
FINITE_DUAL_AND_COORDINATE_FRONTIER.md. It preserves the root MMSM goal.

For compact continuous f define M_w(f)=integral f(t) cos(t*w) dt.
The operator D_(h,b)f=f(t+h)+f(t-h)-2 cos(h*b) f(t) satisfies

    M_w(D_(h,b) f)=2(cos(h*w)-cos(h*b)) M_w(f).

The factor vanishes at w=b. For distinct nonnegative w,b use
h=pi/(1+w+b); both arguments are in [0,pi], and cosine is injective there.
Begin with a compact nonnegative tent times cos(t*w); the target moment
is the integral of tent times cos^2, strictly positive by continuity at 0.
Normalize the seed. Inductively eliminate the unwanted frequencies with
D_(h,b) and divide by its nonzero target eigenvalue. The finite family
remains compact continuous; no differentiation or frequency-density limit
is used. The mathematical construction is unconditional.

The finite target set is {log m:2<=m<=X, m!=n}. Normalize by
exp(-sigma_X log n) inverse. The resulting exact compact tests satisfy

    exp(-sigma_X log m) M_(log m)(f_(X,n))=delta_mn.

The literal modulus-one finite readout follows by the complex power
identity, cancellation of the continuous principal pole correction,
integration of a finite sum and von Mangoldt at 0 and 1 vanishing.

Prepared native source:
- AttackOnTPC.FiniteDual.exists_cosine_dual
- AttackOnTPC.FiniteDual.exists_logarithmic_test_family
- AttackOnTPC.LOGARITHMIC_FINITE_DUAL_INVERSION
- AttackOnTPC.AHVRPNT_GP_GGH_TPC_ONE_PROVIDER

The selected family is obtained by classical choice from a proof based
only on the logarithmic frequency set. This is not a computable numerical
test implementation or a bound on the test norms. The capstone takes
AHVRPNT_UNCONDITIONAL and exactly one additional provider:
CoordinateMarginProvider chi logarithmicDualTests. Fixed-test AHVRPNT
convergence still does not prove that provider. No new axiom or sorry is
introduced in the prepared source; all declarations await native checking.
The actual AHVRPNT historical endpoint is conditional. No TPC proof, native
work pass or final A-Tier certification is claimed.
