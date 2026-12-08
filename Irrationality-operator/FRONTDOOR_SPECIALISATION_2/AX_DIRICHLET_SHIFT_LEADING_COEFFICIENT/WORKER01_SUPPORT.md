# AX03 independent support from worker 01

The AX06 SA02 isolation is already being handled by worker 02. This support
batch therefore targets AX03 SUBAX04, without modifying its existing proof
candidates or public interface.

Exact donor: ax03_worker01_sub04_native : AX03_SUBAX_04.

Only SUBAX02 (cubic majorant) and SUBAX03 (actual shifted HasSum identity)
are used, with the original least-index zero-prefix premise. The proof
normalizes the series by N^(2r), subtracts its leading atom, and bounds the
remaining summands pointwise by the cubic majorant times (N/(N+1))^(2r).
It needs no proved AX03 analytic provider and introduces no new hypothesis.

Package: Irrationality-operator
Target: +FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Worker01SupportWorkCheck_uncompiled:leanArts
Worker: leaner-e-01
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
Status: source candidate until exact request-bound native result.
