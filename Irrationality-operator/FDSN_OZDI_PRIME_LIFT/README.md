# FDSN_OZDI_PRIME_LIFT

An opt-in arithmetic bridge from FDSN prime-coordinate derivations
to the OZDI P-functional coefficient.

## Main identity

For the finite evaluated-gradient arithmetic function G_P and
the FDSN derivation D_p,

  D_p(G_P)(1)=b_P(p-1).

Thus a nonzero prime-coordinate gradient evaluation is exactly a
nonzero coefficient at the corresponding P-functional square pole.

## Source

- PrimeLift.lean — arithmetic rows, conditional FDSN criterion
  application, finite gradient package, prime-witness transport.
- main.lean — public root.
- FDSN_OZDI_PRIME_LIFT_B-TIER.txt — full on-paper derivation,
  indexed source map, dependencies, and remaining WX.

## Status

PRELEAN source assembled; NOT COMPILED.

The row-independence provider is explicit in the Lean source.
Its unconditional least-k/largest-m asymptotic proof is the one
remaining B-Tier WX. The algebraic transport is prepared but
requires native compilation and axiom inspection.

The library is opt-in in BKQRH_OZI/lakefile.toml. The default
target is unchanged. No RH premise is used.


## PreLean assembly

The package now includes:
- AdmissionCheck.lean for declaration and axiom checks;
- PRELEAN_AUDIT.md for source/dependency review and the native admission target;
- an explicit BigOperators scope in PrimeLift.lean.

Lake registers AdmissionCheck in the opt-in FDSN_OZDI_PRIME_LIFT
library. The native target is:

  +FDSN_OZDI_PRIME_LIFT.AdmissionCheck:leanArts

Intended worker: leaner-e-01.
Status: PRELEAN_STATIC_REVIEWED_UNCOMPILED. No compilation request
has yet been submitted for this package revision.


## Equivalence architecture

The package intentionally does not claim that FDSN prime-row
independence is equivalent to numerical OZDI.

It formalizes:

  PrimeRowsIndependent
    ↔ PrimeWitnessComplete
    ↔ PrimeWitnessProperty

and separately reuses:

  OZDI ↔ FunctionalAnnihilation.

The bridge is:

  PrimeRowsIndependent -> gradientDetection,

with exact coefficient transport D_p(G_P)(1)=b_P(p-1).

Gradient detection alone is not equivalent to P-functional
annihilation: a nonzero coefficient is compatible with a numerical
relation unless the relation also forces the functional to vanish.
This distinction prevents a false biconditional.


## Conditional equivalence with the numerical endpoint

The relation-sensitive FDSN receiver is defined by the condition
that every numerical polynomial relation P annihilates all prime
derivation evaluations D_p(G_P)(1).

Under PrimeRowsIndependent, the new Equivalence.lean proves:

  FDSNRelationAnnihilation
    ↔ FunctionalAnnihilation
    ↔ OZDI.

This is the desired conditional equivalence. The FDSN proposition
is the OZDI-specific relation receiver, not generic
FDSN_ARITHMETICS. The condition PrimeRowsIndependent is the exact
finite prime-row completeness property. Its asymptotic proof is
still WX and the new equivalence source is not yet compiled.
