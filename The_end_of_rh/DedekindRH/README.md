# All-field and represented Dedekind RH

Logical parent: [General Hecke GRH](../GeneralHeckeGRH/). All RH-family source folders are siblings at the package root.

## Local declarations and proof ribs

- [Axioms.lean](Axioms.lean)
- [FromGrandAndHecke.lean](FromGrandAndHecke.lean)
- [LiteralCoverage.lean](LiteralCoverage.lean)
- [Statement.lean](Statement.lean)

## Opt-in axioms

- `RHAX02_HECKE_DEDEKIND_COVER`: Hecke covers the literal Dedekind zeros.
- `RHAX03_DEDEKIND_CONTINUATION`: Genuine continuation existence over all number fields.

Only the isolated axiomatic target imports these new axioms.
## Logical downward branches

- [Galois Dedekind RH](../GaloisDedekindRH/)
- [Finite-order Hecke GRH](../FiniteHeckeGRH/)

[RH-only capstone](../TheEndOfRH/RHOnly.lean) · [Family tree](../RH_FAMILY_TREE.md) · [Axiom register](../RH_AXIOMS.md)

Coverage and arithmetic realization remain explicit. Native evidence stays
bound to its original revision; see [historical record](../CYCLE_03.md).
