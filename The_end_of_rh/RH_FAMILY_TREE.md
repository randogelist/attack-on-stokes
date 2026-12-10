# RH-family tree — flat physical layout

Every RH family owns exactly one direct child folder of The_end_of_rh.
There is no physical nesting of RH-family folders. The following tree
is the **logical implication graph**, not the filesystem layout.

```text
Universal RH
├── Grand RH
│   └── General Hecke GRH
│       └── Dedekind RH
│           ├── Galois Dedekind RH
│           │   └── Abelian Dedekind RH
│           │       └── Dirichlet GRH
│           │           ├── Classical RH
│           │           └── Character-specific RH
│           └── Finite-order Hecke GRH
│               └── Finite-image Artin RH
└── Represented motivic RH
```

- [Universal RH](UniversalRH/)
- [Grand RH](GrandRH/)
- [General Hecke GRH](GeneralHeckeGRH/)
- [All-field and represented Dedekind RH](DedekindRH/)
- [Galois Dedekind RH](GaloisDedekindRH/)
- [Abelian Dedekind RH](AbelianDedekindRH/)
- [Dirichlet GRH](DirichletGRH/)
- [Classical RH](RiemannHypothesis/)
- [Character-specific RH](CharacterRH/)
- [Finite-order Hecke GRH](FiniteHeckeGRH/)
- [Finite-image Artin RH](ArtinRH/)
- [Represented motivic RH](MotivicRH/)

The original focused capstone is [RHOnly.lean](TheEndOfRH/RHOnly.lean).
The new isolated conditional axiomatic capstone is
[RHOnlyAxiomatic.lean](TheEndOfRH/RHOnlyAxiomatic.lean); its exact admissions
are indexed in [RH_AXIOMS.md](RH_AXIOMS.md).

The logical arrows use the stated family coverage, genuine continuation,
class-field product, Brauer order and cyclotomic factorization inputs.
Represented Grand/Hecke/Artin/motivic families are not automatically literal
complete families. The motivic branch is a direct covered specialization.

[Attachments/](Attachments/) contains non-RH material.
Internal compatibility imports in TheEndOfRH/Endpoints are retained, not
duplicate source owners. All previous Lean sources and module names are
preserved. The flat layout and axiomatic target passed native compilation at
d18363bb0ed1db4c636470e0aac3782fc15563fd. See [exact native work evidence](RH_AXIOMATIC_NATIVE_WORK_PASS.md).


## Optional Dedekind research root

[RE_DEDEKIND_RH](DedekindRH/ResearchAxiom.lean) is admitted with no hypotheses
in the opt-in theory. Only the Dedekind and lower descendants are derived
from this root. See [RH_RESEARCH_AXIOMS.md](RH_RESEARCH_AXIOMS.md). The
upper branches and earlier conditional work pass are unchanged.

## Active contracted receiver

The full-tree research receiver uses direct selected-Universal coverage for the upper represented families and the admitted Dedekind root for the lower branch. No upward RH implication is introduced. See [the contraction register](RH_AXIOM_CONTRACTION.md). The flat layout is unchanged.
