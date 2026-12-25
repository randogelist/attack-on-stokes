# MO-428490 — Native donor precompile

Date: 2026-12-25
Classification: PRECOMPILE_ONLY
Target theorem submission: NOT INCLUDED
Proof candidates: NOT INCLUDED
Lean toolchain: leanprover/lean4:v4.33.0

## Exact source binding

Repository: randogelist/attack-on-stokes
Branch: main
Source commit: 77f584b93369fa606eb83c2adc2fb6d337da718d
Package directory: Irrationality-operator
Lake target: +NativeImports.MO428490:leanArts
Assigned worker: leaner-e-04

The package's NativeMathlib433 dependency is the exact path dependency
../LeanCutout/NativeMathlib/Mathlib433 recorded in the source commit's
lake-manifest.json. The package uses Lean 4.33.0.

## Precompile module

Source:
  NativeImports/MO428490.lean

This module contains imports and #check commands only. It imports no
MO-428490 candidate proof files and introduces no theorem declarations.
Building this named module is intended to elaborate the import closure and
retain compatible compiled imports on the native E cache.

## Native operators attached

### Chebyshev polynomial trace
- Polynomial.Chebyshev.C_add_two
- Polynomial.Chebyshev.S_add_two
- Polynomial.Chebyshev.S_eq
- Polynomial.Chebyshev.C_eq_S_sub_X_mul_S
- Polynomial.Chebyshev.C_mul_C
- Polynomial.Chebyshev.C_mul

### Lucas–Lehmer / Lucas primality
- LucasLehmer.lucas_lehmer_sufficiency
- LucasLehmer.lucas_lehmer_necessity
- LucasLehmer.order_ω
- LucasLehmer.order_ineq
- lucas_primality
- reverse_lucas_primality
- lucas_primality_iff

### Finite-field Frobenius / order
- FiniteField.frobeniusAlgHom
- FiniteField.coe_frobeniusAlgHom
- FiniteField.frobeniusAlgEquivOfAlgebraic
- FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic
- orderOf_dvd_iff_pow_eq_one

### Quadratic character / extension degree
- legendreSym.eq_one_iff
- legendreSym.eq_neg_one_iff
- legendreSym.eq_zero_iff
- IntermediateField.adjoin.finrank
- IntermediateField.finrank_adjoin_simple_eq_one_iff
- minpoly.degree_dvd

## Evidence requirements

A successful native work pass must bind the exact source commit, package,
target and worker, and report exit code 0. It is a donor precompile only:
- it does not compile or verify the MO-428490 candidate proof files;
- it does not establish any E endpoint or discharge a WX;
- it is not final certification, database admission or publication;
- it does not alter the active theorem target or the four-WX count.

The CI workflow explicitly retains native compiled files on E. Do not
upload GitHub workflow artifacts or remote caches. Do not poll CI. If no
request-bound terminal observation is available, the worker result remains
UNKNOWN.

## Current status

Prepared and registered in the opt-in NativeImports library.
Native worker request: SUBMITTED; see Scheduler binding below.
Native worker queue/run state: UNKNOWN (no polling performed).
Native build result: UNKNOWN.
Cache receipt: UNKNOWN.


## Scheduler binding

Request ID:
  mo428490-native-precompile-e04-20261225-01
Scheduler repository:
  randogelist/test
Scheduler branch:
  main
Request file:
  requests/mo428490-native-precompile-e04-20261225-01.json
Publication acknowledgement commit:
  e862b16f383754cb9a7305f0a9cfda00cbd652d4

State:
  SUBMITTED (immutable request publication acknowledged)
  QUEUED: UNKNOWN
  RUNNING: UNKNOWN
  FINISHED: UNKNOWN
  native exit code: UNKNOWN
  cache receipt: UNKNOWN

No CI/GitHub polling or status read was performed. The request is
donor-only and targets no MO-428490 proof candidate.
