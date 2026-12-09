# The_end_of_rh — downward Master-to-RH assembly

Branch: main. B-Tier source organization. The historical six native work passes
are recorded in [CYCLE_03.md](CYCLE_03.md), bound to their original source
commits. This reorganized revision has not been compiled. No provider-pin
or project-goal change.

## RH-family folders

Each endpoint has its own **top-level** folder containing its actual
`Statement.lean` and its available incoming implication proofs.
The former `TheEndOfRH/Endpoints/` paths and grouped implication modules
are compatibility imports only, not duplicate definitions.

- [AHVRPNT/](AHVRPNT/) — Literal sharp prime-power reconstruction certificate and Master projections.
- [AbelianDedekindRH/](AbelianDedekindRH/) — Dedekind RH restricted to finite abelian extensions of Q.
- [ArtinRH/](ArtinRH/) — Finite-image Artin signed-order endpoint and native meromorphic descent.
- [CategoricalEndpoint/](CategoricalEndpoint/) — Real-locus counit endpoint, spectral morphisms and universal property.
- [CharacterRH/](CharacterRH/) — Character-specific critical-line proposition and restriction from Dirichlet GRH.
- [DedekindRH/](DedekindRH/) — Represented and literal all-number-field Dedekind RH, analytic continuation and coverage.
- [DirichletGRH/](DirichletGRH/) — Literal primitive Dirichlet GRH; direct Universal and abelian Dedekind routes.
- [FiniteHeckeGRH/](FiniteHeckeGRH/) — Finite-order Hecke GRH and literal/represented Dedekind factorization routes.
- [GaloisDedekindRH/](GaloisDedekindRH/) — Dedekind RH restricted to finite Galois number fields.
- [GeneralHeckeGRH/](GeneralHeckeGRH/) — General represented unitary Hecke GRH and descent from Grand RH.
- [GrandRH/](GrandRH/) — Grand automorphic-family RH and downward specialization from Universal RH.
- [Master/](Master/) — Exact existing Master-conjecture entry points (semantic and V40).
- [MotivicRH/](MotivicRH/) — Represented normalized motivic RH; exact coverage remains a separate requirement.
- [RiemannHypothesis/](RiemannHypothesis/) — Literal Mathlib RiemannHypothesis and the conductor-one specialization.
- [UniversalRH/](UniversalRH/) — Universal RH, Master-to-Universal proofs, tagged family and spectral transport.

## RH-only focus

[RH_ONLY_CHAIN.md](RH_ONLY_CHAIN.md) and [RHOnly.lean](TheEndOfRH/RHOnly.lean)
are the dedicated RH-family descent, starting from Universal RH. Master,
AHVRPNT and categorical certificates are separate from this target. The
new focused module is prepared source, not yet native verified.

## Main theorem assembly

The public entry is [TheEndOfRH.lean](TheEndOfRH.lean). The shared Lean
assembly stays in `TheEndOfRH/`; providers and core family geometry
are separate from the endpoint owners.

| Entry | Source |
|---|---|
| Original V40 downward chain | [Main.lean](TheEndOfRH/Main.lean) |
| Semantic downward chain | [CoreMain.lean](TheEndOfRH/CoreMain.lean) |
| Reduced V40 chain | [MainReduced.lean](TheEndOfRH/MainReduced.lean) |
| Canonical tagged-family V40 chain | [MainCanonical.lean](TheEndOfRH/MainCanonical.lean) |
| Canonical semantic chain | [CoreMainCanonical.lean](TheEndOfRH/CoreMainCanonical.lean) |

`THE_END_OF_RH_DOWNWARDS_CHAIN` and the other capstones retain their existing
statements and proof bodies. All mathematical arrows run downward.
The canonical tagged family is fixed **before** the Master hypothesis.

## Index and evidence

- [B-Tier.txt](B-Tier.txt) — original indexed analytical derivation.
- [ENDPOINT_INDEX.txt](ENDPOINT_INDEX.txt) — current source owners.
- [REORGANIZATION.json](REORGANIZATION.json) — exact old-to-new path mapping.
- [CYCLE_01.md](CYCLE_01.md), [CYCLE_02.md](CYCLE_02.md), [CYCLE_03.md](CYCLE_03.md) — historical source and request-bound evidence.
- [Certificates/](Certificates/) — unresolved AHVR, number-field AHVRPNT and RH_HILBERT_LIMIT attachments.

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

Package: The_end_of_rh. Lean 4.33.0 and all existing dependency pins retained.
The new Lake library `TheEndOfRHEndpointSources` owns the explicit top-level
module globs; the existing `TheEndOfRH` library, public target and default
target remain. Old named module targets use compatibility imports.
Example new isolated target: `+DirichletGRH.FromUniversal:leanArts`.
The Lake configuration and revised import graph need a new native work check;
no build, kernel audit, CI submission or evidence promotion was performed
as part of the reorganization.
