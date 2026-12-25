# Erdős 687 — D111 finite Fourier operator precompile

Date: 2026-12-25
Branch: main
Mode: precompile only
Target: D95/D100 finite cross-prime moment algebra
Worker: leaner-e-01
Toolchain: Lean 4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d

## Donor source

Exact existing project source:
`Erdos687Jacobs/Erdos687Jacobs/Spine/D111Attempt.lean`

The isolated copy changes only its import from the Erdős-local
`D90Attempt` module to `Mathlib`. The D111 declarations and proof bodies
are otherwise copied verbatim. This removes unrelated D90 conditional
input from the precompile dependency graph.

The source contains 176 lines, zero `sorry`, zero `admit`.

Declarations include:
- `d111LocalFourierSum`
- `d111SignedImage`
- `d111_count_extensions`
- `d111_signed_product_expand`
- `d111_mem_signed_assignments_iff`
- `d111_local_square_eq_signed_product`
- `d111_sum_over_extensions`
- `d111_exchange_filtered_sums`
- `d111_cross_prime_moment_expand`

This is the exact finite assignment/image expansion for the cross-prime
second moment. It does not prove the uniform resonant-frequency estimate
needed by D100.

## Isolated harness

Path: `Erdos687Jacobs/precompile-d111/`
- `D111Operator.lean`: 176-line copied operator source.
- `Erdos687D111Cache.lean`: explicit Lake root.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: exact
  Lean 4.33.0 / Mathlib pin.

## Immutable request

- Request ID: `erdos687-d111-fourier-precompile-e01-20261225-01`
- Source commit: `8f247a962edfb72c744e0db3e5265acf7ffe10e7`
- Package: `Erdos687Jacobs/precompile-d111`
- Target: `+Erdos687D111Cache:leanArts`
- Worker: `leaner-e-01`
- Test publication: `3fe2a7479a18c44a9eaff49e569a509f8b6b0e07`

The request is publication-acknowledged. No QUEUED/RUNNING/FINISHED
observation, compiler success, or .olean cache receipt is claimed.
No polling performed.

## Delta and signal

Lean source added to the isolated harness:
- D111 operator copy: +176 lines.
- Explicit root: +3 lines.
- Total: **+179 Lean lines**.
- Main Erdős theorem spine: +0 lines.

Signal: `!` — precompile-only request submitted.
No `!!`: no serious D95/D100 proof attempt is observed RUNNING.
