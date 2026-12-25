# Erdős 687 — D111 finite Fourier operator precompile

The exact 176-line D111 operator source is `D111Operator.lean`.
It imports Mathlib directly; no D90 dependency is present.

The Lake harness registers `D111Operator` as its own Lean library.
The correct target is `+D111Operator:leanArts`. The previous
`Erdos687D111Cache` wrapper imported an unregistered module and failed
with `unknown module prefix D111Operator`; that target is withdrawn.

Toolchain: Lean 4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.

The declarations include the exact finite assignment/image expansion
`d111_cross_prime_moment_expand`. This is algebraic infrastructure only;
it does not prove D100's uniform resonant-frequency estimate.

A fresh immutable request is required for the corrected Lake library target.
No local Lean/Lake/kernel execution was performed.
