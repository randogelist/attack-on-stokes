# Irrationality-operator

This Lake package contains several independent mathematical workstreams. The
canonical repository-wide project goal remains recorded in
[../PROJECT_GOAL.txt](../PROJECT_GOAL.txt); this directory index does not
change it.

## Active selected workstream: CLASSICAL_SCHANUEL

The Schanuel research subprogram targets only the universal classical
conjecture for arbitrary finite Q-linearly independent complex tuples.

- [SCHANUEL/README.md](SCHANUEL/README.md) — canonical statement and scope.
- [SCHANUEL/Statement.lean](SCHANUEL/Statement.lean) — Lean proposition interface.
- [SCHANUEL/Spine/PROOF_SPINE.md](SCHANUEL/Spine/PROOF_SPINE.md) — universal proof spine.
- [SCHANUEL/Bridges/SCH-B0_FINITE_SELECTION.md](SCHANUEL/Bridges/SCH-B0_FINITE_SELECTION.md) — finite-generation bridge (BX on paper).
- [SCHANUEL/Registry/ENDPOINT_REGISTER.md](SCHANUEL/Registry/ENDPOINT_REGISTER.md) — endpoint status.
- [SCHANUEL/Registry/SOURCE_MAP.md](SCHANUEL/Registry/SOURCE_MAP.md) — source dependencies.
- [SCHANUEL/Registry/SCHANUEL_B-TIER.txt](SCHANUEL/Registry/SCHANUEL_B-TIER.txt) — active B-Tier state.

The only active universal WX is SCH-01. FDSP₂ and partial-Schanuel
constructions remain supporting programs; none is silently treated as a
universal arbitrary-tuple adapter.

## Schanuel supporting programs

These directories remain at package root because their Lean module names,
imports and Lake globs are already wired to these paths. Their documentation
must state their restricted scope.

| Directory | Role |
|---|---|
| [FDSP2_HYPERTRANSCENDENCE](FDSP2_HYPERTRANSCENDENCE/) | Structured functional independence parent |
| [FDSP2_ANALYTIC_FOUNDATION](FDSP2_ANALYTIC_FOUNDATION/) | Shared analytic specialization support |
| [FDSP2_CLASSICAL_SCHANUEL_MATCH](FDSP2_CLASSICAL_SCHANUEL_MATCH/) | Restricted classical lower bound on FDSP₂ branch tuples |
| [PARTIAL_SCHANUEL](PARTIAL_SCHANUEL/) | Conditional Ax/excess-one route |
| [PARTIAL_PARTIAL_SCHANUEL](PARTIAL_PARTIAL_SCHANUEL/) | Pairwise/paired restricted route |

## Other mathematical workstreams

| Directory | Role |
|---|---|
| [FRONTDOOR_SPECIALISATION_1](FRONTDOOR_SPECIALISATION_1/) | First Frontdoor specialization program |
| [FRONTDOOR_SPECIALISATION_2](FRONTDOOR_SPECIALISATION_2/) | Second Frontdoor specialization and theorem packages |
| [Frontdoor](Frontdoor/) and [Frontdoor.lean](Frontdoor.lean) | Shared Frontdoor construction |
| [Intermediate](Intermediate/) | Intermediate arithmetic identities, bridges and witness assemblies |
| [CX_OZD_OZDI](CX_OZD_OZDI/) | Conjectural odd-zeta / differential-independence work |
| [DYADIC_GAUSS_POSITIVE_MOMENT_THEOREM](DYADIC_GAUSS_POSITIVE_MOMENT_THEOREM/) | Positive-moment bridge program |
| [UNIVERSAL_PRIME_MONSTER_THEOREM](UNIVERSAL_PRIME_MONSTER_THEOREM/) | Separate conditional theorem package |
| [NativeImports](NativeImports/) | Stable links to native project endpoints |
| [Local](Local/) | Local supporting material |

## Package configuration

- Toolchain: `leanprover/lean4:v4.33.0`.
- Lake configuration: [lakefile.toml](lakefile.toml).
- Default target remains `FamilyCertificate`.
- All other libraries are opt-in unless explicitly changed in the Lake file.

Do not move Lean source directories casually: directory names determine Lean
module names and are referenced by imports, Lake globs, and native work
records. Reorganize documentation independently unless a full module-path
migration is explicitly prepared and checked.

## Historical overview

The previous mixed overview, including the arithmetic witness and AHVR
research notes, is preserved in [Research/LEGACY_OVERVIEW.md](Research/LEGACY_OVERVIEW.md).
It is a reference document, not the canonical Schanuel specification.
