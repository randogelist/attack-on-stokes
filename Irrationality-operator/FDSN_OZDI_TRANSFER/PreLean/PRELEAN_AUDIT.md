# PRELEAN_AUDIT — FDSN_OZDI_TRANSFER

Status: PREPARED_UNCOMPILED.
Target: FDSN_OZDI_TRANSFER_PreLean.
Root: FDSN_OZDI_TRANSFER.PreLean.main.
Intended package: BKQRH_OZI.
Default target: unchanged.
Lean worker submission: not made.
Native execution: NOT PERFORMED.

## Source inventory

| Layer | Imported source | Reused declarations | Current evidence |
|---|---|---|---|
| Numerical receiver | CX_01_OZDI.Spine.S00_Native | Poly, evalP, Relation, gradient | Candidate source |
| Polynomial descent | CX_01_OZDI.Spine.S01_MinimalRelation | partial_coefficient_derived, strict_partial_degree_derived, polynomial_descent_of_partial_facts, constant_of_partial_coefficients, minimal_relation_of_descent | Candidate source |
| Coefficients | CX_01_OZDI.Spine.S02_DirichletGradient | coefficient, SeparationBridge, SummabilityBridge | Definitions/interfaces |
| Summability | CX_01_OZDI.Spine.S02a_Summability | summability_derived | Candidate proof |
| Separation | CX_01_OZDI.Spine.S02b_Separation | separation_derived | Candidate proof; natural-index witness |
| Functional | CX_01_OZDI.Spine.S03_LocalFunctional | PFunctional, BoundaryBounded | Definitions |
| Kernel | CX_01_OZDI.Spine.S04c_KernelAssembly | boundaryKernel_tsum_estimate_of_summable | Candidate proof |
| Boundary | CX_01_OZDI.Spine.S04d_BoundaryBridge | boundary_estimate_derived | Candidate proof |
| Receiver | CX_01_OZDI.Spine.R05_FunctionalAnnihilation | FunctionalAnnihilation, annihilation_of_ozdi | Candidate proof |

## PreLean-owned modules

- Spine/StructuralEquivalence.lean
  - minimalRelationBridge_derived
  - ozdi_iff_functionalAnnihilation
- Spine/RHInterface.lean
  - ClassicalRH
  - RHToPFA
  - ozdi_of_rh_transfer
- main.lean
  - root imports only

## Exact theorem dependencies

minimalRelationBridge_derived composes the polynomial API facts
already isolated in S01.

ozdi_iff_functionalAnnihilation uses:
- annihilation_of_ozdi for the forward direction;
- minimalRelationBridge_derived for a minimal relation and
  nonzero evaluated gradient;
- separation_derived for a nonzero natural-index coefficient;
- summability_derived and boundary_estimate_derived for
  coefficient recovery from boundedness;
- PFA itself to provide zero-boundary boundedness with C=0.

The proof is source-composed. All imported proof bodies remain
unverified at this revision.

## RH boundary

RHToPFA is an explicit provider type, not a theorem.
ozdi_of_rh_transfer is conditional on a supplied provider.
No RH-to-PFA derivation has been found or encoded. Do not mark the
conditional capstone proved.

## Package integration

The opt-in library is registered in BKQRH_OZI/lakefile.toml at
commit 320563459b6e5f50f67bb57823027ed91c003028. It uses
srcDir ../Irrationality-operator, root
FDSN_OZDI_TRANSFER.PreLean.main, and explicit module globs.
The default target BKQRH_OZI is not changed.

## Pre-admission checklist

- [ ] Verify Lake TOML parses and library glob resolves.
- [ ] Build all imported CX_01_OZDI source modules at the pinned toolchain.
- [ ] Check the composed structural equivalence.
- [ ] Audit #print axioms for the structural theorem.
- [ ] Confirm no sorryAx, admit, or unapproved axioms.
- [ ] Keep RHToPFA as an explicit unresolved provider.
- [ ] Only after native worker evidence, update status from PREPARED_UNCOMPILED.

No compilation assignment is implied by this preparation.


## Static PreLean review (2026-12-18)

Reviewed against the current source files on main:

- S00_Native.lean confirms Poly, evalP, Relation and gradient.
- S01_MinimalRelation.lean contains the polynomial descent composition used by minimalRelationBridge_derived.
- S02_DirichletGradient.lean defines the natural-index coefficient and SeparationBridge.
- S02a_Summability.lean provides summability_derived.
- S02b_Separation.lean provides separation_derived; its witness is n : ℕ, not a prime.
- S03_LocalFunctional.lean defines PFunctional and BoundaryBounded.
- S04_MomentRecovery.lean provides coefficient_zero_of_bounded.
- S04c_KernelAssembly.lean provides boundaryKernel_tsum_estimate_of_summable.
- S04d_BoundaryBridge.lean provides boundary_estimate_derived.
- R05_FunctionalAnnihilation.lean provides FunctionalAnnihilation and annihilation_of_ozdi.
- The_end_of_rh/RiemannHypothesis/Statement.lean confirms that the library's classical RH alias is exactly _root_.RiemannHypothesis; the PreLean interface imports the Mathlib statement directly to avoid importing the larger Dedekind research package.

Static dependency result:
- The StructuralEquivalence import chain is consistent with the declarations it references.
- The RH interface is intentionally a provider boundary; it does not prove RHToPFA.
- The opt-in Lake stanza has the correct package-relative source directory and root path by static path inspection. defaultTargets remains unchanged.
- The target-specific proof uses the natural-index separation theorem; no prime restriction or FDSP2 twistedRow import is required.

Limitations:
- This was source-level inspection only. No Lean parser, elaborator, Lake TOML parser, build, kernel check, or axiom audit was run.
- In particular, the assembled theorem's elaboration and exact Mathlib API compatibility remain UNKNOWN until the authorized native worker checks it.
- Do not submit a compilation assignment based solely on this static review; first resolve any diagnostics from the authorized worker, then inspect the axiom closure.

Updated status: PRELEAN_STATIC_REVIEWED_UNCOMPILED.


## Native admission harness

Added AdmissionCheck.lean and registered it in the opt-in library.
It imports the assembled root, checks all exported declarations, and
requests axiom reports for the structural theorem and conditional
interface. This is a worker-side harness only; no local Lean execution
has been performed.

Exact opt-in target:
  FDSN_OZDI_TRANSFER_PreLean

Admission check module:
  FDSN_OZDI_TRANSFER.PreLean.AdmissionCheck

Lake registration update:
  8e28c162bc54291238f16f3d898a2983aef2b53d

Before submission, the worker must use the package's pinned Lean
toolchain and existing compatible build cache. A successful build
must be followed by review of all printed axiom reports. In
particular, the structural equivalence must not depend on an
unapproved axiom, and RHToPFA must remain a provider parameter rather
than an assumed theorem hidden in the proof.


## Native worker result — request-bound FINISHED (2026-12-18)

Request: ozdi-prelean-e01-20261218-a3
Scheduler repository: randogelist/test
Scheduler commit: 28ce710bd3cab9ec7a4bae6d4068783ae7868165
Workflow run: 50206105782 (run number 1702)
Job: 154838983672
Worker: leaner-e-01 (runner name Leaner, slot 01)
Source repository: randogelist/attack-on-stokes
Source commit: 82b99157e1c716a4b22440a952f9e3853cae524c
Package: BKQRH_OZI
Target: +FDSN_OZDI_TRANSFER.PreLean.AdmissionCheck:leanArts
Toolchain: Lean 4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d

Observed terminal event:
  event=finished
  phase=build
  exit_code=0

The first cache probes returned expected exit 3 (target missing/out-of-date);
the controller then built the requested target natively. Final Lake result:
  Built FDSN_OZDI_TRANSFER.PreLean.AdmissionCheck (11s)
  Build completed successfully (8768 jobs).

AdmissionCheck declarations elaborated:
- FDSNOZDITransfer.PreLean.minimalRelationBridge_derived
- FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation
- FDSNOZDITransfer.PreLean.ClassicalRH
- FDSNOZDITransfer.PreLean.RHToPFA
- FDSNOZDITransfer.PreLean.ozdi_of_rh_transfer

Axiom reports:
- minimalRelationBridge_derived: [propext, Classical.choice, Quot.sound]
- ozdi_iff_functionalAnnihilation: [propext, Classical.choice, Quot.sound]
- ozdi_of_rh_transfer: [propext, Classical.choice, Quot.sound]

No sorryAx or additional project-specific axiom appears in these reports.
RHToPFA remains an explicit provider parameter; this build does not prove
classical RH -> PFA. The compiled conditional theorem is conditional on
that supplied provider.

Evidence classification:
- PRELEAN_NATIVE_WORK_PASS: established for the exact source commit,
  toolchain, package and target above.
- Kernel/elaboration evidence: Lean native build completed exit 0.
- Axiom audit: only standard Lean axioms listed above.
- Not final mathematical certification, not database admission, not
  published binary, and not proof of the RH-to-PFA WX.

## Conditional P-admission CX branch

A new opt-in branch registers the three unresolved prime-power admission
interfaces as explicit CX assumptions and composes them into
`P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX`. The branch uses the
existing classical RH CX and derives cofinal QQRH from the pinned RH
equivalence. Its admission audit runs `#print axioms` on the selected PFA
and OZDI capstones.

This is conditional formalization only. The three CX assumptions are not
proved, the abstract principal moment family is not yet identified with
the canonical AHVR principal moment family, and the original unconditional
RH-to-PFA implication remains open.
