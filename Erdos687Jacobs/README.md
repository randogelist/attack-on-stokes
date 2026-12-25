# Erdős 687 — conditional survivor spine

Primary target: `ERDOS687_D12_CONDITIONAL_CLOSURE`

Construction: ROOT with explicit CX input; source prepared, native compilation UNKNOWN.

The earlier `ERDOS687_JACOBSTHAL_PRIMORIAL_TRANSFER` remains a separate, weaker conditional endpoint.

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


## D12 conditional Maier–Pomerance closure

The current primary spine is recorded in
[ERDOS687_ACTIVE_SPINE.md](ERDOS687_ACTIVE_SPINE.md).

The Lean module
[ConditionalClosure.lean](Erdos687Jacobs/Spine/ConditionalClosure.lean)
defines the explicit input structure `Spine.D12Input`. It contains:
- a uniform finite survivor certificate for every prime cutoff and every
  arbitrary forbidden-residue assignment;
- a growth majorant of order
  `x * log(x)^2 * log(log x)^C` for one fixed nonnegative C.

From this input, the source proves:
1. no interval of length at least the survivor bound is covered;
2. the exact supremum function `Problem687.Y` is bounded by that majorant;
3. the selected LeftToSolve parent endpoint `ERDOS687_R1_H1`;
4. the all-epsilon Maier–Pomerance target via the existing verified
   parent-to-target reduction.

Package-root theorem:
`Erdos687Jacobs.ERDOS687_D12_CONDITIONAL_CLOSURE`.

The exact D16 recurrence is source-formalized in
[OccupancyRecurrence.lean](Erdos687Jacobs/Spine/OccupancyRecurrence.lean),
with `occupancyRun_eq` and `occupancyRun_nonneg_of_budget`.

Evidence: source prepared and published; no native compilation result is
claimed. The D12 structure is an explicit CX parameter, not an axiom.
The wrapper does not prove the local occupancy estimate or its weighted
error budget. Those remain the unresolved mathematical input.
