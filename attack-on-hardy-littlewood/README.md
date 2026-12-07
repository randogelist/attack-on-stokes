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

## AHVR entry

The main proposed bridge is an affine graph-compressed tensor extension of AHVR. The decisive analytic obligation is a local `H^2` boundary estimate at `Re(s) = 1` for the centered affine correlation transform after subtraction of its singular-series pole.

## Status

Project scaffold only. The reduction is prepared at B-Tier; the affine tensor `H^2` bridge remains open. No Lean compilation, native work pass, final certification, database admission, or published binary evidence is claimed.
