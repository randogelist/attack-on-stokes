# attack-on-hardy-littlewood

B-Tier/A-Tierable attack on the Hardy–Littlewood asymptotic for affine prime-pair families.

## Primary target

For each fixed integer `k >= 1`, define

```text
C_k(X) = sum_{n <= X} Lambda(n) Lambda(2*k*n + 1).
```

The target asymptotic is

```text
C_k(X) = S_k * X + o(X),
```

where `S_k` is the Hardy–Littlewood singular series for the pair of affine forms
`n` and `2*k*n + 1`.

## Lean package

```text
package: attack-on-hardy-littlewood
default target: AttackOnHardyLittlewood
entry point: AttackOnHardyLittlewood.lean
```

Public endpoints:

```text
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_AFFINE
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_TWO_FAMILY
```

The first endpoint composes the local-factor, Mellin, Tauberian, and
prime-power-removal providers with the distinguished affine tensor `H^2`
input. The second applies the first endpoint to two progression families and
then invokes the registered density-ratio closure.

## AHVR entry

The main proposed bridge is an affine graph-compressed tensor extension of AHVR. The decisive analytic obligation is a local `H^2` boundary estimate at `Re(s) = 1` for the centered affine correlation transform after subtraction of its singular-series pole.

## Status

Soft A-Tier Lean source is prepared on `main`. The unresolved mathematical
provider remains the implication from established AHVR structure to the affine
tensor `H^2` estimate. The current endpoint does not claim that provider.

No native Lean work pass, final certification, database admission, or published
binary evidence is claimed until an exact request is submitted to an explicitly
assigned WSL-Leaner worker and its request-bound diagnostics finish successfully.
