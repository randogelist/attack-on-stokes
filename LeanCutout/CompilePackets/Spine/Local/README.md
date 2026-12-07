# Local Spine checks

This package builds the ten default targets from the existing Spine selection.
It uses the original project sources for all 81 roots and the repository's
shared Lean foundation for their Mathlib and upstream library imports.

`+SpineLocalImportsCheck:leanArts` builds the complete default check set in
one worker request. The original targets, including `SpineMain` and
`PeriodicStokesCutoff`, are also available individually. The Lake manifest
declares no external packages.

[LOCAL_IMPORT_CLOSURE.json](LOCAL_IMPORT_CLOSURE.json) records the default
source inventory, pinned revisions, and five ProofWidgets inputs.

`+SpineExtendedImportsCheck:leanArts` covers all 652 roots registered by the
parent Spine selection. [EXTENDED_IMPORT_CLOSURE.json](EXTENDED_IMPORT_CLOSURE.json)
records that larger closure. Both checks use the same local foundation.

The six files under `NativeImports` retain the source bodies from the pinned
Methboke material and narrow their import headers. The original snapshots stay
available in their original paths.

Both inventories describe prepared sources pending native builds.
