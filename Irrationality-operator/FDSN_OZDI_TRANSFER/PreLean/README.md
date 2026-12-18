# FDSN_OZDI_TRANSFER — PreLean package

Status: PRELEAN_STATIC_REVIEWED_UNCOMPILED; NOT COMPILED.
Branch: main.
Target package: BKQRH_OZI, opt-in library.
Module root: FDSN_OZDI_TRANSFER.PreLean.main.
Default target unchanged.

## Contents

- main.lean — opt-in PreLean root.
- Spine/StructuralEquivalence.lean — composes existing OZDI source
  lemmas into OZDI ↔ FunctionalAnnihilation.
- Spine/RHInterface.lean — defines the literal classical RH input
  and the explicit missing RHToPFA provider interface.

## Proof architecture

The structural equivalence uses:
1. S01 polynomial descent;
2. S02b natural-index coefficient separation;
3. S02a coefficient summability;
4. S04c/S04d scaled boundary recovery;
5. R05 FunctionalAnnihilation and OZDI -> PFA.

The coefficient witness is a natural index, not necessarily a prime.
This is sufficient because the P-functional has a pole at every
positive integer square. The package does not force the FDSP2
twistedRow theorem to match the OZDI q-family.

The RH interface is intentionally open:

  RHToPFA := ClassicalRH -> FunctionalAnnihilation.

The theorem ozdi_of_rh_transfer consumes an explicit proof of that
provider. It does not derive the provider from RH.

## Dependencies

The source is intended to compile inside the existing BKQRH_OZI
Lake package, which already declares the CX_01_OZDI library and
pins Mathlib. The FDSN_OZDI_TRANSFER_PreLean library is registered
as opt-in and does not change defaultTargets.

No dependency on the separate FDSN_ARITHMETICS Lake package or
The_end_of_rh Lake package is added. FDSN_ARITHMETICS remains the
parent arithmetic context; the current OZDI natural-index separation
is imported from CX_01_OZDI. Classical RH is referred to directly
through Mathlib's RiemannHypothesis.

## Evidence

No Lean execution was performed. Imported S01/S02a/S02b/S04c/S04d/R05
files are candidate source and must be checked at the pinned native
toolchain. The structural theorem is a prelean composition, not a
kernel-verified theorem. The RH-to-PFA result remains open.

## Conditional P-admission arithmetic closure

The remaining arithmetic remainders are now registered explicitly in
`Framework/CXArithmeticRemainders.lean` as CX-PFA-01 through CX-PFA-03.
`Framework/ConditionalArithmeticClosure.lean` composes them with the
existing classical-RH CX, derives cofinal QQRH from the pinned RH equivalence,
and routes P-functional annihilation through the existing OZDI receiver.

The named capstone is
`P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX`.
The native audit root is
`Framework/ConditionalAdmissionCheck.lean`, registered in the opt-in
`FDSN_OZDI_TRANSFER_PreLean` library of BKQRH_OZI.

This target checks a conditional theorem with explicit assumptions. It
does not establish the truth of those assumptions or close the unconditional
RH-to-PFA theorem. The abstract `PrincipalMomentFamily` parameter must
still be instantiated with the intended canonical principal moment family
before interpreting the capstone as a concrete AHVRPNT application.


## Reduced two-CX P-admission branch

The current conditional closure fixes the canonical von-Mangoldt moment
family. It retains only two new CX assumptions:
- relation-sensitive RH/cofinal-QQRH moment annihilation;
- FDSN/OZDI prime-row linear independence.

Moment-to-prime coefficient recovery is now derived from the existing
L-series uniqueness theorem and the canonical finite-moment reconstruction.
Finite prime coefficient separation is derived from the existing
FDSN `exists_prime_nonzero_gradient_row` theorem. Neither is separately
postulated.

The canonical von-Mangoldt moment family is not yet identified with the
external AHVRPNT principal spectral reconstruction. This distinction is
preserved in the conditional admission specification.


## PreLean admission correction — minimal-relation receiver

The prime-power receiver now proves OZDI by contradiction using
`minimalRelationBridge_derived`. It does not claim that every polynomial
relation has nonzero gradient. This is essential because powers of a
relation are again relations and have zero evaluated gradient.

The selected conditional capstone uses exactly two new CX assumptions:
canonical moment annihilation and OZDI prime-row linear independence.
Moment-to-prime coefficient recovery is derived from L-series uniqueness.
The prime-row theorem is applied only to the nonzero minimal relation.
