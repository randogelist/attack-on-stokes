# Grand RH conditional formal spine: native E06 V4 work-check

Status: successful native work-check for the exact revision below.
This is not final certification, database admission, published binary,
or an unconditional proof of Grand RH. It is not a receipt for later
revisions, including the new Laguerre envelope.

Source repository: randogelist/attack-on-stokes
Branch: langlands-angle
Source commit: 923f2f86e12007b6c63f55c1cdf0c5b8db99cb56
Package: langlands-assembly
Target: +LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
Worker: leaner-e-06 (Leaner-06)
Lean: 4.33.0
Mathlib pin: db584cd6d46c92f209a44c0f1c829460d327499d
Request: grand-rh-aaur-cayley-923f2f86-e06-20261205-v4
Scheduler commit: e80e065e828e8b9f45ad15cbf6948c1958b78bad
Run: 47535061172, attempt 1
Native job: 145720580896
Finished: 2026-12-05T15:18:58.965579+00:00
Native exit code: 0
Build completed successfully (8725 jobs).
Log: https://github.com/randogelist/test/actions/runs/47535061172/job/145720580896

All 76 named #print axioms entries were observed in the native log.
70 declarations use only standard Lean axioms (propext,
Classical.choice, Quot.sound). Six declarations include the following
existing project-specific axioms, in addition to standard Lean axioms:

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
matching job. This statement concerns the audited declarations, not
every unrelated declaration in the repository. The native job emitted
warnings; successful exit is not final certification or an independent
environment purity audit.

In particular, the AAUR equivalence, actual unitary operator and
scalar resolvent, circle density, prime-tail receiving lemma, Cayley
inverse geometry, HVR raw normalization obstruction and holomorphic
Taylor zero obstruction are in the standard-axiom-only audit group.

The universal automorphic arithmetic bound, exact automorphic coverage
and the actual analytic provider data remain unproved. No historical
axiom was promoted or reclassified by this work-check.

## Next candidate

GrandRHLaguerreEnvelope prepares the unconditional scalar envelope.
GrandRHNativeAnalyticClosure combines it with the now-compiled
Taylor obstruction, eliminating explicit LaguerreTailEnvelope and
TaylorObstruction arguments from the new weighted L2 and AAUR receivers.
The new receivers still require the Euler/Taylor identity, absolute
prime moment, regularized Cayley holomorphy, nonzero center, completion
data, exact coverage and the universal arithmetic estimate.
These next declarations are not covered by the V4 pass.
