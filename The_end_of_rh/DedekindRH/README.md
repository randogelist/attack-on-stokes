# All-field and represented Dedekind RH

Logical parent: [General Hecke GRH](../GeneralHeckeGRH/). All RH-family source folders are siblings at the package root.

## Local declarations and proof ribs

- [FromGrandAndHecke.lean](FromGrandAndHecke.lean)
- [LiteralCoverage.lean](LiteralCoverage.lean)
- [Statement.lean](Statement.lean)

## Historical coverage axioms

- `RHAX02_HECKE_DEDEKIND_COVER`: Hecke covers the literal Dedekind zeros.
- `RHAX03_DEDEKIND_CONTINUATION`: Genuine continuation existence over all number fields.

The old [axiom module](../Attachments/LegacyUniversalAxioms/DedekindRH/Axioms.lean) is legacy-only. RHAX02 is bypassed; RHAX03 is derived as RE_DEDEKIND_CONTINUATIONS from the admitted Dedekind root.
## Logical downward branches

- [Galois Dedekind RH](../GaloisDedekindRH/)
- [Finite-order Hecke GRH](../FiniteHeckeGRH/)

[RH-only capstone](../TheEndOfRH/RHOnly.lean) · [Family tree](../RH_FAMILY_TREE.md) · [Axiom register](../RH_AXIOMS.md)

Coverage and arithmetic realization remain explicit. Native evidence stays
bound to its original revision; see [historical record](../CYCLE_03.md).

## Research axiom (opt-in)

- [ResearchAxiom.lean](ResearchAxiom.lean): `RE_DEDEKIND_RH`, admitted literal all-field Dedekind RH.
- [DownwardsFromRoot.lean](DownwardsFromRoot.lean): parameterized lower chain.
- [ResearchDownwards.lean](ResearchDownwards.lean): selected lower capstone.

[Exact research register](../RH_RESEARCH_AXIOMS.md). The original lower target has a matching [native work pass](../DEDEKIND_RESEARCH_NATIVE_WORK_PASS.md). New contraction sources remain uncompiled.

## Contracted literal branch

[ResearchLiteral.lean](ResearchLiteral.lean) derives all literal number-field and Dirichlet descendants using the Dedekind research axiom and RHAX06 only, without selecting represented families.

## B-Tier field tests

[Integer moments](../../DAI/Dedekind_Integer_Moments.md) recover zero multiplicities and joint splitting distributions from prime-ideal powers. [Gaussian prime runs](../../DAI/Gaussian_Prime_Runs.md) recover the supremal zero displacement from degree-one primes for each fixed field, including nonnormal fields. Both papers give criteria and leave the general line law open.
