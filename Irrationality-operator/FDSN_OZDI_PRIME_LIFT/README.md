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
