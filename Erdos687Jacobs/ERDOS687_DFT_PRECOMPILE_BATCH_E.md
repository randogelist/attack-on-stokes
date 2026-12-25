# Erdős 687 — translated-grid DFT orthogonality precompile

Date: 2026-12-25
Branch: main
Mode: precompile only
Target: D95/D100 Fourier discrepancy infrastructure
Worker: leaner-e-01
Toolchain: Lean 4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d

## Donor source

Existing project-native module:
`FRONTIER_WITNESS/FRONTIER_WITNESS/Spine/DFT.lean`

Exact dependency:
`FRONTIER_WITNESS/FRONTIER_WITNESS/Spine/Grid.lean`

Declarations include:
- `FrontierWitness.fourier`: normalized finite sampling matrix.
- `FrontierWitness.grid`: translated uniform mesh.
- `FrontierWitness.gram_grid`: exact identity Gram matrix for the translated DFT grid.

The DFT source imports Grid and Mathlib modules only. The isolated copy
preserves the original namespaces, declarations and proof bodies.

## Relevance and limitation

This gives a native finite Fourier orthogonality operator that can support
the algebraic DFT layer needed around D99's cyclic prefix discrepancy.
It does not itself prove the cyclic-prefix Parseval identity, nor does it
give the uniform CRT-frequency or prime-remainder estimate in D100.
No transfer to the arbitrary residue-product sets is asserted.

## Isolated harness

Path: `Erdos687Jacobs/precompile-dft/`
- `FRONTIER_WITNESS/Spine/Grid.lean`: exact 17-line donor.
- `FRONTIER_WITNESS/Spine/DFT.lean`: exact 108-line donor.
- `Erdos687DFTCache.lean`: explicit Lake root.
- Lean 4.33.0, exact Mathlib revision above.

## Immutable request

- Request ID: `erdos687-dft-orthogonality-precompile-e01-20261225-01`
- Source commit: `2243e5a8e0ab14160b2e38580889257c78d52751`
- Package: `Erdos687Jacobs/precompile-dft`
- Target: `+Erdos687DFTCache:leanArts`
- Worker: `leaner-e-01`
- Test publication: `af43acecc3e2a488d0e7fb5fff295764425ba1bc`

The request is publication-acknowledged. No QUEUED/RUNNING/FINISHED
observation, compiler success, or .olean cache receipt is claimed.
No polling performed.

## Lean source delta

- Grid donor: +17 lines.
- DFT donor: +108 lines.
- Explicit root: +3 lines.
- Total isolated-harness delta: **+128 Lean lines**.
- Main Erdős proof spine: +0 lines.

Signal: `!` — precompile-only request submitted.
No `!!`: no serious D95/D100 proof attempt is observed RUNNING.
