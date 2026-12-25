# Erdős 687 — isolated CRT interval row operators

Exact source extraction from `AttackOnCollatz.SieveCRT`:
- `intervalResidue`
- `intervalResidue_card_bounds`
- `intervalResidue_error_le_one`

The interval base `starts X = Icc 1 X` is copied into this standalone
module. The source no longer imports the unrelated SieveEnergy /
FiniteSquareSieve dependency closure that failed against the upstream
Mathlib foundation.

Toolchain: Lean 4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.
Library/target: `CRTRow` / `+CRTRow:leanArts`.

This is a finite ambient-interval CRT row-count operator. It does not
estimate a row conditioned on the highly structured small-prime survivor
set, so it does not close D12.

No local Lean/Lake/kernel execution. Native compilation is required.
