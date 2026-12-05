# Grand RH conditional formal spine: native E06 V6 work-check

Status: successful native work-check for the exact revision below.
Not final certification, database admission, published binary, or an
unconditional proof of Grand RH. Later equivalence extensions are
not covered by this receipt.

Source repository: randogelist/attack-on-stokes
Branch: langlands-angle
Source commit: ea1f3941f90084d266080af8badc457a8136a0f0
Package: langlands-assembly
Target: +LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
Worker: leaner-e-06 (Leaner-06)
Lean: 4.33.0
Mathlib pin: db584cd6d46c92f209a44c0f1c829460d327499d
Request: grand-rh-pole-laguerre-ea1f3941-e06-20261205-v6
Scheduler commit: 194947bd7bd3ef8a2589f81391204d6a900fff9a
Run: 47536619778, attempt 1
Native job: 145725444258
Finished: 2026-12-05T15:33:03.232091+00:00
Native exit code: 0
Build completed successfully (8728 jobs).
Log: https://github.com/randogelist/test/actions/runs/47536619778/job/145725444258

The native log contains matching successful builds of
GrandRHPoleRegularization, GrandRHLaguerreEnvelope,
GrandRHNativeAnalyticClosure and the integrated audit.

All 98 expected #print axioms entries were observed.
92 declarations use only standard Lean axioms (propext,
Classical.choice, Quot.sound). Six declarations retain the same
historical project-specific dependencies as the V4 receipt:

* GrandRHAxiomTransport.GRAND_RH_FROM_REGISTERED_HVR:
  ATierableAxiomEndpoints.hvrBernsteinEndpoint.
* GrandRHAxiomTransport.GRAND_RH_COMPLETED_FROM_REGISTERED_HVR:
  ATierableAxiomEndpoints.hvrBernsteinEndpoint.
* GrandRHAxiomTransport.GRAND_RH_COMPLETED_FROM_REGISTERED_AHVRPNT:
  ATierableAxiomEndpoints.principalAHVRPNTEndpoint.
* GrandRHAxiomTransport.REGISTERED_PRINCIPAL_ANCHOR:
  ATierHXY.BanachExt, ATierHXY.HXY,
  ATierHXY.HXY_THREE_FUNCTION_SPACE_EQUIVALENCES,
  ATierHXY.HilbertRep, ATierHXY.HolExt,
  ATierableAxiomEndpoints.qqrhEndpoint.
* GrandRHPrimeTail.GRAND_RH_COMPLETED_FROM_REGISTERED_HVR_AND_PRIME_MOMENT:
  ATierableAxiomEndpoints.hvrBernsteinEndpoint.
* GrandRHTaylorObstruction.GRAND_RH_COMPLETED_FROM_REGISTERED_HVR_AND_ANALYTIC_DATA:
  ATierableAxiomEndpoints.hvrBernsteinEndpoint.

No sorryAx or declaration-uses-sorry diagnostic was observed in the
matching job. Warnings were present; successful native exit is not
an independent environment purity or final certification audit.

The new finite binomial envelope, exponential-tail receiver, genuine
pole continuation, germ invariance and both continuation-input
receivers belong to the standard-axiom-only group. They derive the
former external envelope and forward Taylor obstruction while
preserving the arithmetic statistic.

PrimeCayleyContinuationInputs retains the exact Euler/Taylor
coefficient identity, absolute prime moment, genuine continuation,
nonvanishing center and agreement data. CompletedData and
ExactCompletedCoverage remain genuine external realization inputs.
The universal weighted arithmetic bound or AAUR hypothesis remains
unproved. There is no new unconditional Grand RH inhabitant.

The next development adds GrandRHTaylorEquivalence and
GrandRHCompletedEquivalence to the audit. It additionally requires
exact disk and completed right-zero correspondence and, only for
the reverse universe-level implication, surjectivity of the
actual encoding. These are explicit hypotheses, not established
automorphic provider facts. The new equivalence is not covered by
this work-pass.
