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
