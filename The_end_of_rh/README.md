# The_end_of_rh — RH-family tree

Branch: main. RH-only downward chain is the primary entry.
Source-only reorganization; existing historical native work passes remain
bound to their original source revisions. No provider-pin or project-goal
change.

## Physical RH-family hierarchy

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

[Browse the complete RH-family tree](RH_FAMILY_TREE.md). Each node owns its
`Statement.lean` and incoming proofs. Master, AHVRPNT, categorical proofs
and historical certificate attachments are kept separately in
[Attachments/](Attachments/).

## Main theorem

[RHFamilyTree.lean](RHFamilyTree.lean) is the default entry and imports
[TheEndOfRH/RHOnly.lean](TheEndOfRH/RHOnly.lean).

```lean
theorem RH_DOWNWARDS_CHAIN (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (C : ExactFamilyCoverage U F)
    (hu : UNIVERSAL_RH U) : RHOnlyResults U F
```

The theorem uses only the Universal RH hypothesis and exact non-RH coverage
and realization inputs. All original Master and certificate capstones remain
in `TheEndOfRH/` for explicit use; see [Attachments](Attachments/README.md).
The prior `TheEndOfRH.lean` entry remains unchanged for compatibility.

## Index and evidence

- [RH_ONLY_CHAIN.md](RH_ONLY_CHAIN.md) — exact focused statement and scope.
- [ENDPOINT_INDEX.txt](ENDPOINT_INDEX.txt) — current source owners.
- [RH_FAMILY_LAYOUT.json](RH_FAMILY_LAYOUT.json) — physical paths and preserved import names.
- [B-Tier.txt](B-Tier.txt) — historical analytical derivation.
- [REORGANIZATION.json](REORGANIZATION.json) — prior flat-layout relocation, historical only.
- [CYCLE_01.md](CYCLE_01.md), [CYCLE_02.md](CYCLE_02.md), [CYCLE_03.md](CYCLE_03.md) — exact historical work and evidence.

## Logical boundary and outstanding work

The abstract Universal and Grand families use the original project types.
General Hecke, finite-order Hecke, Artin and motivic declarations are
represented-family endpoints, NOT claims of a constructed complete literal
automorphic or motivic family. Their actual full coverage, analytic
normalization, and Artin signed-order realization remain explicit work.
No arbitrary zero set is identified with all genuine L-functions.

Dedekind all-field/Galois/abelian endpoints quantify over literal number
fields in Type, with actual Mathlib ideal-counting zeta agreement and
nonvacuous analytic continuation. Coverage provides existence and a
zero-preserving readout for every continuation. Native identification of
all number fields and the classical boundary zero-free theorem are
additional work for a formulation beyond the open-strip statement.
Dirichlet GRH is the existing literal primitive open-strip proposition.
Classical RH is exactly Mathlib's RiemannHypothesis, with the standard
left-half-plane exclusion proof adapted from the retained historical source.

The provider packet has no RH-level inhabitant. It requires the downward
zero covers and literal class-field, Brauer signed-order and cyclotomic
factorization data. Those classical theorems justify the B-Tier paper
argument but have not been formalized in full here. Coverage of the same
fixed U cannot be obtained by silently extending U after assuming Master.
Artin conclusion excludes off-line signed orders, not poles on the line.

Categorical endpoint is the bijective underlying real-locus inclusion,
not a new formal CategoryTheory adjunction. Historical AHVR,
RH_HILBERT_LIMIT and number-field AHVRPNT are separately recorded WA
certificate attachments, not additional asserted RH-family propositions.
Their exact receiving interfaces must be recovered before adding them to
the aggregate.

## Native configuration

Package: The_end_of_rh. Lean 4.33.0 and all dependency pins are unchanged.
The new default target is `RHFamilyTree`. The named focused module
`+TheEndOfRH.RHOnly:leanArts` and all prior explicit module targets remain
configured with the same import names. Physical nested ownership uses
explicit Lake source directories and exact module globs. No local or remote
compile, kernel audit, CI submission or evidence promotion was performed
as part of this source-only layout change.
