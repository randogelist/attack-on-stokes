# Finite-image Artin RH

Logical parent: [Finite-order Hecke GRH](../FiniteHeckeGRH/). All RH-family source folders are siblings at the package root.

## Local declarations and proof ribs

- [Axioms.lean](Axioms.lean)
- [FromFiniteHecke.lean](FromFiniteHecke.lean)
- [NativeMeromorphicDescent.lean](NativeMeromorphicDescent.lean)
- [Statement.lean](Statement.lean)

## Opt-in axioms

- `RHAX05_BRAUER_ORDERS`: Signed local-order realization of Brauer induction.

Only the isolated axiomatic target imports these new axioms.

[RH-only capstone](../TheEndOfRH/RHOnly.lean) · [Family tree](../RH_FAMILY_TREE.md) · [Axiom register](../RH_AXIOMS.md)

Coverage and arithmetic realization remain explicit. Native evidence stays
bound to its original revision; see [historical record](../CYCLE_03.md).
