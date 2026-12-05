# FRONTIER_SUPER_COFINAL: input-only receiving rule

Classification: CONDITIONAL_SOURCE_CANDIDATE. No compiler pass, axiom audit,
production registration, certified binary, or unconditional Collatz proof is
asserted.

## Locked target

- Namespace and declaration: `FrontierSuper.COLLATZ_FROM_PROJECT_INPUTS`
- Module: `FrontierSuper.InputOnly`
- Native target: `+FrontierSuper.InputOnly:leanArts`
- Assigned worker: `leaner-e-02`
- Lean: 4.33.0
- Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d
- Preceding candidate: b15b5a1985f35b9c06cc6b38a8c4a6bcf0b2867d
- Observed provider revision: 286f544daf68c3dbb0aba5f3493f105d92157d78.
  Observation is not provider-pin adoption.

## Input register

AX01: `ArithmeticHilbertVectorResolvent` — upstream donor premise, not a
separate active premise of this receiving theorem. The exact donor statement
`AHVR.zeroCountingMeasure_from_primePowers` retains this premise.
The donor source also invokes
`textbookGRH_of_arithmeticHilbertVectorResolvent`.
Neither the resolvent nor either downstream conclusion is claimed proved here.

AX02: `AHVRPNT_CUTOFF projectPrimeStatistic` — direct specialized reconstruction
input, using the corrected prime-power statistic defined in InputOnly.lean.
The formal transfer from the donor's compact-support domain and its completion
normalization to this exact interface is not discharged here.

AX03: `DYADIC_GRH` — direct zero-location premise for the receiver's actual
Mathlib completed primitive dyadic Dirichlet L-functions.

AX04: `HADAMARD_FROM_DYADIC_GRH` — classical zero-to-L-value reconstruction
at sigmaStar = 4/5, with the exact cutoff kernel and normalization.

AX05: `HURWITZ_SCALAR_TRANSFER family` — uniform finite-window scalar estimate
with explicit error bound K X / 2^m; arithmetic transfer remains a premise.

AX06: `InverseBasinAmplification` — weighted inverse-basin divergence premise,
motivated by the published Krasikov–Lagarias theorem. No proof of the literature
theorem or of its weighted odd-ternary-unit transfer is imported.

AX07: `BadRenewalPrefixWitness` — persistent negative score along a renewal tail
of each exceptional positive odd input.

AX08: `GoodRenewalPrefixCutoff` — uniform finite score cutoff over all renewal
tails of a convergent positive odd input.

AX09: `FamilyComplete family` — exact primitive dyadic character-family membership.

AX10: `FRONTIER_SUPER_COFINAL (J family projectPrimeStatistic)` — frozen
independent-cutoff prime-spectral boundedness conjecture. The order of nested
liminf, inf, limsup, limsup and circle supremum is unchanged.

AX02–AX10 are theorem parameters, not global axioms. AX01 is recorded as
upstream provenance rather than an unused or fabricated Lean proposition.

## Donor source

Repository: randogelist/AHVRPNT, commit
03d04eadf1a3f54943ee2020a54492f552deaab7.

- project/src/AHVRPNT.lean (conditional reconstruction theorem)
- project/audit/Closure.lean (expanded theorem signature)
- project/src/AHVRPrimeArithmetic.lean (width, finite twisted sum and correction)
- project/src/AHVRPrimeResponse.lean (weighted integral)
- project/src/AHVRPrimeReconstruction.lean (primeStatistic)
- project/src/AHVRPrimeCount.lean (invocation of textbook GRH implication)

Only the statistic definitions are reproduced, specialized to the receiver's
PrimitiveDyadic type. No donor proofs, dependency trees, or donor binaries
are imported. Existing receiving modules and their definitions are unchanged.

## Evidence boundary

The ordinary positive-integer Collatz conclusion follows only under all
active inputs. Native work-check success, if observed, would not establish
these premises or final certification. Source publication does not indicate
a successful compilation. Do not run Lean, Lake or kernel checks outside the
assigned native E worker. No hosted compilation, no remote artifacts or cache
uploads, and no explicit hash computations are authorized.
