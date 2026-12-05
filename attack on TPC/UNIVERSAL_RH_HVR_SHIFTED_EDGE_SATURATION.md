# Universal RH / HVR shifted edge saturation

The previous HXY receiver passed on native Leaner 01 at d3f2cdff,
run 47568359072, job 145825293086. The new candidate reuses that
receiver but has no native receipt yet.

Let A be the actual normalized fixed-anchor Abel readout (for principal
modulus one), defined with limUnder along the right neighborhood of
zero. Exact reconstruction is the assertion A(n)=Lambda(n)/log(n)
for n>=2. Under this assertion the previously compiled prime gate
b(n)=max(0,2*A(n)-1), with b(0)=b(1)=0, is the prime indicator.

Let w(n)=2^(-n)b(n)b(n+2), Z=sum w(n), and p(n)=w(n)/Z.
The known pair 3,5 gives Z>0. The comparison with a geometric series
gives summability. The actual measure is the sum of p(n) Dirac masses
at t(n)=1-1/max(n,2), has total mass 1, and is supported on [0,1].
The altered unused indices 0 and 1 have zero weight.
m(k)=integral t^k dmu_2=sum p(n)t(n)^k.

If there are no twins beyond R, the moment root is <=t(R)<1
for every k>=1. Conversely for each twin n its term bounds the
root below by p(n)^(1/k)t(n), which tends to t(n). Cofinal twins
give arbitrarily large t(n) below 1. The root is at most 1, so it
converges to 1. The module prepares both directions, the actual
atomic measure/integral identity, and the receiving HXY/GP/GGH/TPC
consequences. No new axiom occurs in the mathematical core.

The universal adapter uses the existing literal abstract
UNIVERSAL_RH_PLUS predicate. It requires a principal-zeta coverage
witness, because that predicate alone does not specify which objects
are in the family. It proves the principal strip RH statement and
takes an explicit provider structure consisting of:
  1. outer cutoff limit for the actual AHVRPNT zero statistic;
  2. principal strip RH -> actual normalized Abel limit;
  3. principal strip RH -> shifted root-moment edge saturation.

The first two are classical-on-paper analytic tasks, not verified here.
The third is precisely the TPC-strength shifted arithmetic obligation.
The existing AHVRPNT hypothesis supplies the inner limit for each
fixed compact test. The formal theorem returns the actual ordered
anchor, exact readout, probability measure property, edge saturation
and the HXY/GP/GGH/TPC conclusions. It does NOT derive the third
provider from Universal RH. The isolated admitted wrapper reuses the
existing AHVRPNT axiom and admits the provider structure explicitly;
Universal RH and coverage remain explicit theorem arguments.
No independent claim of universal RH or unconditional TPC is made.

Native target +AttackOnTPC.UniversalRHShiftedEdgeAdmitted:leanArts,
worker leaner-e-01. No local execution, goal/pin change, or evidence
promotion. Existing full candidates preserved.
