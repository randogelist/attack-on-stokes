# RH-only downstream conditional formal closure

Target: `TheEndOfRH.RHAxioms.RH_DOWNWARDS_CHAIN_OF_AXIOMS`.
Opt-in root: [RHFamilyTreeAxiomatic.lean](RHFamilyTreeAxiomatic.lean).
Capstone: [RHOnlyAxiomatic.lean](TheEndOfRH/RHOnlyAxiomatic.lean).
Source baseline: 17a416525355475e0084bfba55304c6123127b6e. 
Compiled source: d18363bb0ed1db4c636470e0aac3782fc15563fd.
Source state: CONDITIONAL_NATIVE_WORK_PASS — [exact evidence](RH_AXIOMATIC_NATIVE_WORK_PASS.md).

```lean
theorem RH_DOWNWARDS_CHAIN_OF_AXIOMS
    (h : UNIVERSAL_RH selectedUniversal) :
    RHOnlyResults selectedUniversal selectedFamilies
```

Universal RH is an explicit hypothesis, not a global axiom. The represented
family is selected before the root premise, and the Dedekind carrier is fixed
to genuine analytic continuations. The fixed Universal family includes the
literal Dirichlet and Dedekind sectors and the represented families.
No transport of a prior Master or Universal RH proof to this family is asserted.

## Seven declarations in the original Universal-root theory

| Axiom | Owner | Content |
|---|---|---|
| `RHAX00_FAMILY_DATA` | [UniversalRH.AxiomaticContext](UniversalRH/AxiomaticContext.lean) | One fixed represented family-data context. |
| `RHAX01_GRAND_HECKE_COVER` | [GeneralHeckeGRH.Axioms](Attachments/LegacyUniversalAxioms/GeneralHeckeGRH/Axioms.lean) | Grand covers the selected unitary Hecke family. |
| `RHAX02_HECKE_DEDEKIND_COVER` | [DedekindRH.Axioms](Attachments/LegacyUniversalAxioms/DedekindRH/Axioms.lean) | Hecke covers the literal Dedekind zeros. |
| `RHAX03_DEDEKIND_CONTINUATION` | [DedekindRH.Axioms](Attachments/LegacyUniversalAxioms/DedekindRH/Axioms.lean) | Genuine continuation existence over all number fields. |
| `RHAX04_CLASS_FIELD_PRODUCT` | [FiniteHeckeGRH.Axioms](FiniteHeckeGRH/Axioms.lean) | Class-field product realization of finite-order Hecke factors. |
| `RHAX05_BRAUER_ORDERS` | [ArtinRH.Axioms](ArtinRH/Axioms.lean) | Signed local-order realization of Brauer induction. |
| `RHAX06_CYCLOTOMIC_FACTORIZATION` | [DirichletGRH.Axioms](DirichletGRH/Axioms.lean) | Literal cyclotomic Dedekind factorization. |

RHAX00 is a data declaration; RHAX01–06 are six unproved provider axioms.
These are real Lean axioms, not already verified arithmetic providers.
No RH conclusion, direct RH-to-RH implication, Master, converse direction
or certificate endpoint is admitted. The axioms refer only to the selected
families, not arbitrary families which might fail the coverage conditions.
The consistency and full literal realization of these selected data have not
been independently verified.

## Constructed interfaces

The Grand embedding and motivic zero cover follow from the tagged family.
The literal Dedekind zero readout is constructed; its continuation existence
is RHAX03. selectedCoverage is assembled from these constructions and the
six provider axioms. The original RH_DOWNWARDS_CHAIN derives the downstream
endpoints, including the abelian-to-Dirichlet and finite-Hecke-to-Artin
branches. No new descendant conjecture is used as a proof shortcut.

The default [RHFamilyTree](RHFamilyTree.lean) retains its explicit provider
arguments and does not import the new axiom modules. Only the opt-in target
`+RHFamilyTreeAxiomatic:leanArts` imports the seven declarations.
All old theorem statements and proof bodies remain unchanged. Historical
native work passes are source-bound. The opt-in target has a matching exit-zero
native result. A separate transitive axiom audit and all remaining realization
and certification requirements remain outstanding.


## Separate research root

The new [Dedekind research axiom](RH_RESEARCH_AXIOMS.md) is not imported
by the original Universal-root capstone. The seven RHAX declarations and
its historical work pass are unchanged.

## Active research contraction

RHAX01–03 have been retired from the active research roots and relocated to the legacy source library, preserving their original import names and declarations. The current [contracted axiom inventory](RH_AXIOM_CONTRACTION.md) distinguishes the five-input full lower branch and the two-input literal subbranch. The original Universal-root capstone remains available independently.
