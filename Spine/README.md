# Direct conditional spine — source candidate

This batch implements proof bodies for the variational packet, normal equation,
scalar decay, finite-length convergence and the exact existing conditional
proposition in GGH.lean. It does not redefine the permanent root or invent an
NSE instance of the abstract Hilbert interface. All source is unelaborated.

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
