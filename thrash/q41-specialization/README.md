# Q41 specialization — inactive archive

This folder quarantines the Q41-specific Lean sources that were removed from the active `attack-on-primes` package.

## Status

- These files are retained as source history only.
- They are not registered by any active `lakefile.toml`.
- They are not current theoretical endpoints, native-work targets, certification claims, database admissions, or published binaries.
- Imports are preserved exactly as they appeared in their source modules; the archive is not intended to compile in place.
- The C/GMP/GWNUM programs, shell launchers, checkpoints, preflight package, and backend experiments were deliberately discarded and are not archived here.

## Preserved theory-oriented Lean

- `Q41Certificate.lean` — symbolic fixed-candidate certificate receiver formerly on `main`.
- `Q41ResidueIdentity.lean` — symbolic modular-square trace and residue receiver formerly on `main`.
- `Q41Final.lean` — branch-only fixed-candidate primality receivers; consumes the displayed `RECORD_SEED_IS_PRIME` input.
- `Q41SmallFactor.lean` — branch-only proper-factor and modular-factor compositeness receivers.

## Preserved worker-oriented Lean

- `Q41ResidueBenchmark.lean` — read-only one-square timing target.
- `Q41ResidueRun.lean` — assigned-worker numerical checkpoint runner.
- `Q41ResidueStatus.lean` — read-only assigned-worker state inspection.

## Provenance

- `Q41Certificate.lean`: former `main` blob `d6db18ef94beb25b04e07eefc8f5344a7a484ceb`.
- `Q41ResidueIdentity.lean`: former `main` blob `478adcb192360cec5506f871dc1dd90fb20f9376`.
- `Q41Final.lean`: `q41-worker1-direct-20261207` blob `bb856a3048201927e7ef0d8a3dc12a2b956b85b2`.
- `Q41SmallFactor.lean`: `q41-worker1-direct-20261207` blob `07bfcc5bb9c04ab76ee6e9dad985b12c812f4c9d`.
- `Q41ResidueBenchmark.lean`: `q41-worker01` blob `e3703ce916d1634fb89b35d3cc40530cf9c66936`.
- `Q41ResidueRun.lean`: `q41-worker01` blob `b40a3782b00d1b589be7cb42ce34ba880ac3cd29`.
- `Q41ResidueStatus.lean`: `q41-worker01` blob `b5d84ad02861e37018db38bbd55dcd00151d2a41`.

Restoration requires an explicit decision, a fresh active module path, a fresh Lake registration, and new exact-revision evidence.
