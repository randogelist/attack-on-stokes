# Reduced repository input

## Project-wide endpoint navigation

Use the canonical authority layer before traversing specialized endpoint
families:

```text
endpoints/README.md
endpoints/PROJECT_WIDE_ENDPOINT_INDEX.json
endpoints/PROJECT_WIDE_ROOT_ENDPOINTS.json
endpoints/PROJECT_WIDE_ENDPOINT_INDEX.schema.json
```

The human index records precedence, package ownership and evidence boundaries.
The authority index maps every current package family to its canonical status,
register and source surfaces. The principal-root inventory gives at least one
explicit top-level endpoint for every authority family while leaving detailed
leaf declarations in package-local manifests. The JSON schema fixes the static
shape of both machine indexes.

For a repository-local static consistency check, use:

```text
python3 -I -B endpoints/validate_project_wide_endpoint_index.py
```

The validator reads repository files only. It checks paths, family/root IDs,
status vocabulary, root coverage, dependency references and cycles, and the
single frozen project-goal root. It does not run Lean, Lake, a kernel audit,
hashing, Git, network access, worker operations, compilation, certification,
or publication.

Package-local current source and live manifests remain authoritative for their
own declarations. The project-wide indexes route discovery and detect registry
drift; they do not replace the leaf registers.

## Routine reparse

The main B-Tier anchors are `MMSM` and `QUANTUM_EXCLUSION`. Read:

```text
README.md
PROJECT_GOAL.txt
endpoints/README.md
endpoints/PROJECT_WIDE_ENDPOINT_INDEX.json
endpoints/PROJECT_WIDE_ROOT_ENDPOINTS.json
B-Tier-Lean-Tree-Mirror/README.md
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean
endpoints/MMSM_ENDPOINTS.json
PriorityBase/MMSMPhysical/MMSMPhysical/LocalNative/Deterministic/PW/main.lean
PriorityBase/MMSMPhysical/MMSMPhysical/WholeThree/Spine/Law.lean
endpoints/QUANTUM_EXCLUSION.json
docs/QUANTUM_EXCLUSION.md
```

The aggregate imports the current split source modules. Follow those imports
for source work. The [MMSM register](MMSM_ENDPOINTS.md) records the
conditional all-dimensional theorem, its native evidence and the open
fixed-law zero-defect estimate. Use `PW.equivalence` for the universal
statement and `WholeThree.coupledLaws` for a concrete law family.

The frozen goal remains `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`; GGH supplies its
underlying representation spine.

## Conditional input

```text
AGENTS.md                            repository-changing agent work
CI_WORKFLOW.md                       compilation, worker state, or evidence
ci/workflow.json                     same execution/evidence scope
lean-toolchain                       same execution/evidence scope
B-Tier-Lean-Tree-Mirror/lean-toolchain
B-Tier-Lean-Tree-Mirror/lakefile.toml
B-Tier-Lean-Tree-Mirror/lake-manifest.json
endpoints/native-imports/README.md   native-import changes
```

## Supporting records

```text
Spine/GGH.lean
endpoints/GGH_ENDPOINT.txt
endpoints/MAIN_FRONTIER.json
endpoints/STRONG_MEASUREMAN_THEOREMS.json
endpoints/native-imports/
```

These support the GGH, geometric, forced, historical, and nativization programs.
Former E0–E6 paths and one-file descriptions are historical; current modules
and endpoint declarations are the source of truth for the active package.

No provider pin, worker assignment, work-pass status, or certification state
is changed by updating this navigation record.
