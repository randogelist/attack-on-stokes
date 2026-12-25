# Erdős 687 — CI root-module correction

Date: 2026-12-25
Branch: main
Target: D12 / D95-D100 operator precompile
Worker: leaner-e-01

## Failure diagnosis

The first FrontierPrime Batch C worker request reached the assigned native
worker, passed source staging, and failed during the cache probe with:

`error: unknown module Erdos687FrontierSieveCache`

The Lake library target was named `Erdos687FrontierSieveCache`, but no
Lean source module with that exact root name existed. The TOML `roots`
entry did not make the requested library root discoverable to the
controller's `lake build --no-build` cache probe. This was a harness/Lake
root configuration defect, not a scheduler or native-worker outage.

The same defect pattern was present in the earlier isolated SieveCRT
harness: its library name was `Erdos687SquareSieveCache` without a matching
root module. The earlier Batch A requests remain immutable and their
results must not be reinterpreted as valid precompile receipts.

## Correction

Both harnesses now contain an explicit root Lean module whose filename
matches the Lake library name.

### Batch A — SieveCRT

- Added `Erdos687SquareSieveCache.lean`, importing
  `AttackOnCollatz.SieveCRT`.
- Vendored the exact six-module source closure under
  `AttackOnCollatz/`: Definitions, Inputs, FiniteReindex,
  FiniteSquareSieve, SieveEnergy, SieveCRT.
- Removed the unsupported/non-operative custom root selection and made
  the package library use its default source root.
- Kept Lean 4.33.0 and exact Mathlib revision
  db584cd6d46c92f209a44c0f1c829460d327499d.

### Batch C — FrontierPrime generic sieve

- Added `Erdos687FrontierSieveCache.lean`, containing the exact source
  of `FRONTIER_PRIME/FRONTIER_PRIME/Spine/Sieve.lean`.
- Kept all declarations in namespace `FrontierPrime`.
- Removed the unsupported/non-operative custom root selection and made
  the package library use its default source root.
- Kept Lean 4.33.0 and exact Mathlib revision
  db584cd6d46c92f209a44c0f1c829460d327499d.

## Fresh immutable submissions

Batch A:
- Request: `erdos687-sievecrt-rootfix-e01-20261225-03`
- Source commit: `edfade253a4f9dd9c7493ad59280013c62abf90b`
- Package: `Erdos687Jacobs/precompile-square-sieve`
- Target: `+Erdos687SquareSieveCache:leanArts`
- Test publication: `02419d3395996769b82b978f29684774bc961d46`
- Request readback SHA: `f9b3d553fd72c37ad988acbf655a271a9eeaa9c6`

Batch C:
- Request: `erdos687-frontier-sieve-rootfix-e01-20261225-02`
- Source commit: `c1b4f006b27343855b41719edc254c9ad1ceeb18`
- Package: `Erdos687Jacobs/precompile-frontier-sieve`
- Target: `+Erdos687FrontierSieveCache:leanArts`
- Test publication: `97face713fcc7e62cd18ee4efb297755ebd0e586`
- Request readback SHA: `961bd861d8c826094ac840e274a1ead0a5dbba99`

Both requests are SUBMITTED by publication acknowledgement and exact
readback. No QUEUED/RUNNING/FINISHED observation is claimed. No compiler
success or cache artifact is claimed. No polling performed.

## Lean line delta

- Batch A exact copied donor closure: 1,092 lines.
- Batch A explicit root module: 3 lines.
- Batch C exact copied donor module/root: 151 lines.
- Total new Lean source in cache harnesses: **+1,246 lines**.
- Main Erdős theorem spine and proof source: **+0 lines**.
- These are copied native operator sources, not newly proved theorems.

## Signal

`!` — corrected precompile-only requests submitted.
`!!` — not emitted; no serious D12/D95/D100 mathematical proof attempt
is observed RUNNING.

The D95/D100 aggregate resonant-frequency/error estimate remains the
single active mathematical WX.
