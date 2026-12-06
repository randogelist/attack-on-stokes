# AHVRPNT_TPC_SIGNED_MINOR_ARC_MARGIN — conditional Lean admission

Classification: DUMMY / CONDITIONAL NATIVE WORK CHECK. This is not
an unconditional theorem and not final A-Tier certification.

The B-Tier quantitative minor-arc derivation is preserved in
GRH_AHVRPNT_QUANTITATIVE_MINOR_ARC_FRONTIER.md. Choose the permissible
exponent 1/3 - epsilon with epsilon=1/12, i.e. Q=floor(N^(1/4)).
Define the actual major arcs on [0,1] with all integer translates,
the minor complement, the reconstructed prime-only exponential sum
S_N(alpha), the signed integral contributions M_N and B_N of
|S_N(alpha)|^2 cos(4*pi*alpha), and the exact shift-two Euler product
S(2)=2 product_(p>2 prime)(1-1/(p-1)^2).

The core uses the literal previously compiled normalized Abel
readout actualReadout, not a freely chosen sequence in its selected
capstone. It intentionally does not import the as-yet unverified
WeilKernel candidate. The parameterized exact-readout invariance
theorem shows that all exact reconstructions have the same minor
integral and margin. Thus it can receive the concrete Weil readout
once that route is verified with its analytical providers.

The new single arithmetic axiom is
  AHVRPNT_TPC_SIGNED_MINOR_ARC_MARGIN :
    PrimitiveDirichletGRH -> ExactRatioReadout(actualReadout) ->
    SignedMinorArcMargin(actualReadout).
The last predicate is
  exists delta>0, forall R, exists N>=R, N>0,
    B_N/N > -S(2)+delta.
It expresses the strict limsup inequality, not a mere lower bound
with equality and not an absolute minor-arc norm estimate.

The separately visible classical package contains:
  principal ordered outer cutoff limit;
  principal strip RH -> exact normalized Abel limit;
  C_N = M_N + B_N (circle partition and Fourier coefficient);
  actual primitive Dirichlet GRH + exactness -> M_N/N -> S(2).
The last two are classical on-paper identities/estimates, not
native proofs in this package. The primitive Dirichlet coverage
adapter is explicit, in addition to the prior principal coverage.
Universal RH does not automatically cover either in its abstract
Lean representation.

Combining the major-arc limit with the minor margin gives
C_N > (delta/2)*N at cofinally many N. The finite C_N is the log
weighted twin-pair sum with n+2<=N. An empty tail above R gives a
fixed finite bound by the sum of those weights for n<R, regardless
of N. This contradicts positive linear growth. The core proves the
TPC conclusion from those explicit inputs and invokes the already
compiled HVR edge, HXY, GP and GGH theorems. No former shifted-edge
or HXY research axiom is imported. The signed bound is stronger than
TPC; the receiving implication is not an equivalence with it.

The admitted module contains two new axioms: the named arithmetic
provider and a separate package of classical analytic premises.
AXIOMATIC_TPC_OF_SIGNED_MINOR_ARC leaves the classical package as a
theorem argument. AXIOMATIC_UNIVERSAL_RH_TO_TPC_VIA_MINOR_ARCS
uses both admitted providers and the existing standing AHVRPNT
hypothesis; it still takes Universal RH and both coverage witnesses
explicitly. The ordered anchor is constructed from AHVRPNT, but no
derivation of the signed bound from AHVRPNT has been claimed.

The earlier UniversalEdgeConclusions receiver has native work-pass
evidence at 3e1c6cc807e58b5a467a568e44ee361103d9eb92, run
47570057483, job 145830646422. This new receiving module requires
its own native result. The source includes theorem dependency
readouts. Native target +AttackOnTPC.SignedMinorArcAdmitted:leanArts,
worker leaner-e-01. No local execution, workflow pin change, or
evidence promotion.
