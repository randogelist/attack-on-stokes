# Erdős 687 — FrontierPrime finite Selberg operator precompile

Date: 2026-12-25
Branch: main
Mode: precompile only
Target: D95/D100 error-budget algebra
Worker: leaner-e-01
Toolchain: Lean 4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d

## Donor

Source module:
`FRONTIER_PRIME/FRONTIER_PRIME/Spine/Sieve.lean`

The module imports only Mathlib and defines the project-native finite Selberg layer:
- `FrontierPrime.sieveWeight_sq`
- `FrontierPrime.sieve_hits_le`
- `FrontierPrime.sieve_square_sum`
- `FrontierPrime.abs_sieveForm_le_sieveError`
- `FrontierPrime.sieveError_le_of_majorants`
- `FrontierPrime.selberg_upper_bound`
- `FrontierPrime.SieveCertificate.card_le`

## Intended attachment

D95/D100 need an exact pair-moment expansion, a main quadratic form, and an explicit signed error budget. This module supplies that algebraic architecture. It does not supply the Erdős survivor-conditioned pair-moment estimate or the uniform prime-remainder estimate. Those remain explicit hypotheses until proved.

## Isolated harness

Path: `Erdos687Jacobs/precompile-frontier-sieve/`

- Lake root: `FRONTIER_PRIME.Spine.Sieve`
- Source directory: `../../FRONTIER_PRIME`
- Exact upstream Mathlib revision matches Erdos687Jacobs.
- No parent FRONTIER_PRIME Lake graph or unrelated path dependencies are imported.
- No Erdos687Jacobs package import or theorem source is modified.

## Immutable request

- Request ID: `erdos687-frontier-sieve-precompile-e01-20261225-01`
- Source commit: `2c60101b15f4e3f38283e0c12d643cd38b206863`
- Package: `Erdos687Jacobs/precompile-frontier-sieve`
- Target: `+Erdos687FrontierSieveCache:leanArts`
- Worker: `leaner-e-01`
- Scheduler publication commit: `5cff835026953490ca7cf80cbb7ab80268b2eb28`
- Exact request readback: `c6db8dd1f9dcaec4a5ed660253b78bb2b30bc124`

State: SUBMITTED by publication acknowledgement and exact request readback only. No QUEUED/RUNNING/FINISHED observation is claimed. No compiler result or .olean cache receipt exists. No polling performed.

## Signal and source delta

- `!`: precompile-only request submitted.
- `!!`: not emitted; no serious D12/D95/D100 proof attempt is observed RUNNING.
- Lean source delta: +0 lines.
- Lake/config/documentation delta only.
