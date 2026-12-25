# Erdős 687 — translated-grid DFT orthogonality precompile

The exact FrontierWitness donor files are:
- `FRONTIER_WITNESS/Spine/Grid.lean`
- `FRONTIER_WITNESS/Spine/DFT.lean`

The package now registers `FRONTIER_WITNESS` as a Lake library and has
an explicit `FRONTIER_WITNESS.lean` root importing
`FRONTIER_WITNESS.Spine.DFT`. The correct target is
`+FRONTIER_WITNESS:leanArts`.

The previous cache-wrapper root was not a registered source library;
the prior worker request was cancelled during runner shutdown before
compiler execution. It provides no compiler evidence.

Toolchain: Lean 4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.

The source provides translated-grid DFT orthogonality
`FrontierWitness.gram_grid`. It does not prove D99's cyclic-prefix
Parseval receiver or D100's prime-remainder estimate.

A fresh immutable request is required for the corrected Lake library target.
No local Lean/Lake/kernel execution was performed.
