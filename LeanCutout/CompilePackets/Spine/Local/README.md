# Local Spine checks

This package builds the ten default targets from the existing Spine selection.
It uses the original project sources for all 81 roots and the repository's
shared Lean foundation for their Mathlib and upstream library imports.

`+SpineLocalImportsCheck:leanArts` builds the complete default check set in
one worker request. The original targets, including `SpineMain` and
`PeriodicStokesCutoff`, are also available individually. The Lake manifest
declares no external packages.

[LOCAL_IMPORT_CLOSURE.json](LOCAL_IMPORT_CLOSURE.json) records the source
inventory, pinned revisions, and five ProofWidgets inputs. The inventory is
prepared source evidence pending a native build. Additional Spine targets
beyond the default selection remain in the parent package.
