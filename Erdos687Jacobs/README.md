# Erdős 687 — Jacobsthal primorial transfer

Target: `ERDOS687_JACOBSTHAL_PRIMORIAL_TRANSFER`

Construction: ROOT, conditional (soft A-Tier).

## Exact conclusion

Under the explicit input `Spine.JacobsthalQuadratic`, there is a constant
`C > 0` such that for every natural `x >= 2` and every assignment
`a : ℕ → ℕ` of one forbidden residue at each prime at most `x`, there
are `m` and `i < m` with

```lean
(m : ℝ) ≤ C * (Nat.primeCounting x : ℝ)^2
∀ p ∈ Nat.primesLE x, i % p ≠ a p % p
```

This is the finite prime-covering transfer. Translating between residues on
`[0,m)` and `[1,m]` is a shift of the residue assignment.

## Explicit CX input

`Spine.JacobsthalQuadratic` is deliberately a theorem parameter, not an
axiom or an imported theorem. Its exact source candidate is:

- Repository: `openai/math`
- Commit: `25d68c071b4859f800ddbe07a3d51f37830104d2`
- Module: `OAI.NumberTheory.Jacobsthal.Conclusions.QuadraticBound`
- Declaration: `OAI.Erdos970.Erdos970Final.erdos_970_quadratic`
- External toolchain: Lean 4.34.1

The current attack-on-stokes package foundation is Lean 4.33.0. To avoid
mixing compiled imports across toolchains, this target keeps the external
result explicit as CX and uses the existing 4.33.0 Mathlib foundation.
An exact compatible import/attachment is a separate follow-up.

## Proof spine

1. `Spine.CRT.crtShift`: CRT chooses one shift simultaneously for every
   prime residue.
2. `Spine.Transfer.IsJacobsthalBound`: exact external theorem interface.
3. `Spine.Transfer.quadraticCoveringTransfer`: apply the Jacobsthal bound
   to the primorial; its prime-factor count is exactly `π(x)`.
4. The resulting coprime translate cannot lie in any selected forbidden
   residue class.

The standard Chebyshev estimate `π(x) = O(x/log x)` then yields the
quadratic covering consequence `Y(x) = O(x²/log² x)`.

## Native work request

- Source commit: `b2c92a32030c4acb5b05e9041edac5c2f88f12d7`
- Package: `Erdos687Jacobs`
- Target: `+Erdos687Jacobs:leanArts`
- Worker: `leaner-e-01`
- Request: `requests/erdos687-jacobsthal-transfer-e01-20261225-01.json`
- Submission acknowledgement: `b98c0fb2182c8deea4d4c00f96becc769449fafb`
- State: `SUBMITTED`; no queue/run/finish observation has been read.

No Lean/Lake/kernel execution was performed by the assistant. No native
compiler result is claimed. The conditional theorem must finish on the
assigned native E worker before receiving a conditional-formal-closure
signal. The stronger near-linear endpoint `Y(x) << x^(1+o(1))` is not
claimed.
