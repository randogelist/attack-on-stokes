# R07 GL₂ scaled failure count

This source overlay is prepared for randogelist/attack-on-stokes at 42c00759e3bc7b8eb78e8eee2837e6d58c2e415c.
It adds five modules to The_end_of_rh and uses its existing Lean 4.33.0 dependencies.
The build target is `+TheEndOfRH.GL2ScaledFailures.main:leanArts`.
The original conjecture and all existing declarations remain unchanged.

## Statement

For each number field and each native CuspEigen vector, form the existing
GoodGrid.failures for the good Hecke contrast. The proposed declaration
`R07GL2.Scaled.ScaledFailures` asks whether the lower limit of the failure
count divided by (3/2)^n is zero. It takes the lower limit in the extended
nonnegative reals to represent divergent ratios correctly.

## Proof obligations

- `GL2_SCALED_FAILURES_OF_WX03` derives the scaled statement directly from
  cofinally many passing grids.
- `GL2_WX03_IFF_SCALED_FAILURES` uses the project's RieszIdentity for each
  native vector. This is an explicit analytic assumption. No count
  dichotomy is assumed. The proof factors a positive zero out of the
  reflected main term and bounds its continuous quotient on [0,1/4].
  A left interval of width proportional to (3/4)^n then supplies at least
  a positive multiple of (3/2)^n failed grid points. The left interval
  also handles a root at 1/4. Without such a root, the polynomial bound
  at the origin and the uniform approximation give eventual passage.
- `GL2_SCALED_FAILURES_OF_CX_LIT_SYM` imports the previous conditional
  theorem with LocalLaws, comparison data and CX_LIT_SYM unchanged.

## Evidence

PreLean candidate. Static source checks cover the seven direct imports,
delimiter balance and the absence of placeholders in the five new modules.
The candidate itself has no native work receipt. It supplies neither an
unconditional proof of R07 nor a construction of RieszIdentity.
