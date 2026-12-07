# Direct conditional spine — source candidate

The [local Spine checks](../LeanCutout/CompilePackets/Spine/Local/README.md)
use repository-owned Lean sources for the default endpoint selection, the
periodic Stokes cutoff, and the additional registered modules. The builds are
prepared for native worker checks.

This batch implements proof bodies for the variational packet, normal equation,
scalar decay, finite-length convergence and the exact existing conditional
proposition in GGH.lean. It does not redefine the permanent root or invent an
NSE instance of the abstract Hilbert interface. All source is unelaborated.

[Lean endpoint sources and the optional build target](../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/README.md) cover the implementation bridges and public dossiers.

[Lean preparation for implementation bridges B01–B17](bridges/README.md) lists the target, imports, and acceptance check for each bridge.

The new suffixes in ENDPOINTS.json refine the frozen indexes. A suffix is not
evidence that its parent edge is complete. In particular P13/P14 dual
pseudoinverse, M02, native M03 libraries, and M05 spectral provider remain
separate. E07.06a is one-context all-datum assembly, not the all-domain native
GGH root. Global auxiliary orbit existence is still an explicit premise.

The proposed initial work-test uses Lean 4.33.0 and the exact Mathlib revision
used by the provider's recorded Test02 environment. Pinning this test
environment is not adopting a workflow-provider commit.

## Critical subspine (v0.2.0)

`M01.CriticalStokes` contains an abstract calibrated-data contract and
splitting/remainder lemmas. `M02.CriticalAdmission` contains scalar response
admission soundness lemmas. `M02.HeatBudgetAdmission` contains scalar closed
budget invariance and positive-dissipation entry lemmas. `Spine.Main` imports
all three. See `endpoints/CRITICAL_ADMISSION.txt` for native proof obligations,
SADM, continuation and coverage. None has run on Lean. The abstract input
contracts are not evidence of a physical Sobolev or modified-flow witness.

## Seven-edge conditional work-test candidate (v0.3.0)

The original 23 candidates and eight new ones form a 13-module narrow-import
spine. M03 adds the exact finite approximation loss bridge; M05 adds the
finite spectral mass floor with actual normal-mass calibration; M02 adds
Banach fixed-point recovery and recentering; M07 assembles alternative
normal-flow, strict-response and closed heat-budget routes. All native
calibrations and witness coverage remain explicit. GGH root types are
unchanged. E07.06b now derives the family-level root from per-context
calibration, uniqueness and witness coverage, not from assumed GGHAt. No compilation or certification of this amended source yet.

## Representation/retraction extension

The seven Main edges support the lifted representation, rather than a
new unconditional root assertion. R01--R03 derive abstract soundness,
quantitative approximate-reference admission, surjectivity conditional
on bounded chart approximation, and the quotient readout. R08--R13
derive abstract retraction facts and the injectivity/full-coverage
equivalences. R09 is a conjecture definition only. Native calibration,
globalization and the specified native retraction/injectivity are open.
New total: 15 modules, 44 endpoint candidates. The 31-endpoint historical
Netcup work pass is not promoted to the new revision.
