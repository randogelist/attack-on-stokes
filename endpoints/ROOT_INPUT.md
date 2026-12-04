# Reduced repository input

## Routine reparse

The smallest complete B-Tier MMSM input is:

```text
README.md
PROJECT_GOAL.txt
B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean
endpoints/MMSM_ENDPOINTS.json
ci/workflow.json
lean-toolchain
```

`README.md` is navigation rather than theorem evidence. `PROJECT_GOAL.txt`
keeps the macro GGH goal and names MMSM as the active B-Tier scope. The one-file
mirror contains the logical assembly; the endpoint register identifies the
native obligations; the workflow and toolchain files govern any separately
authorized work check.

## Conditional input

```text
AGENTS.md       only for repository-changing agent work
CI_WORKFLOW.md  only for compilation, worker state, or evidence handling
```

## Supporting, not routine

```text
Spine/GGH.lean
endpoints/GGH_ENDPOINT.txt
endpoints/MAIN_FRONTIER.json
endpoints/native-imports/
```

These files support the broader GGH, geometric, forced, or nativization
programs. They are not prerequisites for reading the consolidated MMSM chain.

## Root reduction

The former root copies were worked through as follows:

- `GGH.lean` moved byte-for-byte to `Spine/GGH.lean`.
- `GGH_ENDPOINT.txt` moved byte-for-byte to `endpoints/GGH_ENDPOINT.txt`.
- `MATHLIB_IMPORTS.md` was a generated snapshot containing deleted E0-E6 and
  former B-Tier paths. Its exact snapshot is archived under
  `endpoints/native-imports/archive/` and is not a current meter.
- `AGENTS.md`, `CI_WORKFLOW.md`, and `PROJECT_GOAL.txt` were reduced while their
  pre-reduction blobs remain recoverable from the marked archive records and
  Git history.

No theorem, provider pin, work-pass status, or certification state changed.
