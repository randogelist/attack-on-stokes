# Dirichlet GRH

Logical parent: [Abelian Dedekind RH](../AbelianDedekindRH/). All RH-family source folders are siblings at the package root.

## Local declarations and proof ribs

- [Axioms.lean](Axioms.lean)
- [FromAbelianDedekind.lean](FromAbelianDedekind.lean)
- [FromUniversal.lean](FromUniversal.lean)
- [Statement.lean](Statement.lean)

## Opt-in axioms

- `RHAX06_CYCLOTOMIC_FACTORIZATION`: Literal cyclotomic Dedekind factorization.

Only the isolated axiomatic target imports these new axioms.
## Logical downward branches

- [Classical RH](../RiemannHypothesis/)
- [Character-specific RH](../CharacterRH/)

[RH-only capstone](../TheEndOfRH/RHOnly.lean) · [Family tree](../RH_FAMILY_TREE.md) · [Axiom register](../RH_AXIOMS.md)

Coverage and arithmetic realization remain explicit. Native evidence stays
bound to its original revision; see [historical record](../CYCLE_03.md).

## B-Tier prime tests

[Exact-conductor averages](../../DAI/Dirichlet_Conductor_Averages.md) give a separate test for each primitive conductor. [Compact tests](../../DAI/AHVRPNT_Compact_Tests.md) measure displacement for one character at a time. [Conductor returns](../../DAI/Conductor_Returns.md) gives unconditional recurrence examples at 3, 4, 5 and 8. Recurrence alone does not establish Dirichlet GRH.
