# RH-family tree — physical source hierarchy

The directories now follow the downward implications themselves. Every node has its own `Statement.lean` and available incoming proof modules. The represented and literal Dedekind endpoints share the Dedekind folder. Artin and character-specific RH remain subordinate leaves, rather than being discarded.

```text
UniversalRH/
├── GrandRH/
│   └── GeneralHeckeGRH/
│       └── DedekindRH/
│           ├── GaloisDedekindRH/
│           │   └── AbelianDedekindRH/
│           │       └── DirichletGRH/
│           │           ├── RiemannHypothesis/
│           │           └── CharacterRH/
│           └── FiniteHeckeGRH/
│               └── ArtinRH/
└── MotivicRH/
```

- [Universal RH](UniversalRH/)
- [Grand RH](UniversalRH/GrandRH/)
- [General Hecke GRH](UniversalRH/GrandRH/GeneralHeckeGRH/)
- [Dedekind RH — all number fields (with represented-family endpoint)](UniversalRH/GrandRH/GeneralHeckeGRH/DedekindRH/)
- [Galois Dedekind RH](UniversalRH/GrandRH/GeneralHeckeGRH/DedekindRH/GaloisDedekindRH/)
- [Abelian Dedekind RH](UniversalRH/GrandRH/GeneralHeckeGRH/DedekindRH/GaloisDedekindRH/AbelianDedekindRH/)
- [Dirichlet GRH](UniversalRH/GrandRH/GeneralHeckeGRH/DedekindRH/GaloisDedekindRH/AbelianDedekindRH/DirichletGRH/)
- [Classical RH](UniversalRH/GrandRH/GeneralHeckeGRH/DedekindRH/GaloisDedekindRH/AbelianDedekindRH/DirichletGRH/RiemannHypothesis/)
- [Character-specific RH](UniversalRH/GrandRH/GeneralHeckeGRH/DedekindRH/GaloisDedekindRH/AbelianDedekindRH/DirichletGRH/CharacterRH/)
- [Finite-order Hecke GRH](UniversalRH/GrandRH/GeneralHeckeGRH/DedekindRH/FiniteHeckeGRH/)
- [Finite-image Artin RH](UniversalRH/GrandRH/GeneralHeckeGRH/DedekindRH/FiniteHeckeGRH/ArtinRH/)
- [Represented motivic RH](UniversalRH/MotivicRH/)

## Focused theorem

[RHFamilyTree.lean](RHFamilyTree.lean) imports [RHOnly.lean](TheEndOfRH/RHOnly.lean), which contains the existing `RH_DOWNWARDS_CHAIN` theorem. Its `ExactFamilyCoverage` input includes all-field continuation, zero coverage, class-field product, Brauer order and cyclotomic factorization data. All arrows are downward under those inputs. The represented Dedekind-to-Hecke branch does not assert an extra implication from the Galois or abelian descendants. Motivic RH is a direct covered specialization, not a consequence of general Hecke GRH.

[Attachments](Attachments/) contain the Master and certificate material. They are outside the RH-only public entry. The existing module names and named targets are preserved through explicit Lake `srcDir` and module globs, not duplicate Lean definitions. `RHFamilyTree` is the new default library target; `TheEndOfRH` and its older targets remain available explicitly.

No theorem statements or proof bodies were changed. No claim that all represented families have been realized. This layout is source-only and needs a new native compilation check. [Layout map](RH_FAMILY_LAYOUT.json) records the source owners.
