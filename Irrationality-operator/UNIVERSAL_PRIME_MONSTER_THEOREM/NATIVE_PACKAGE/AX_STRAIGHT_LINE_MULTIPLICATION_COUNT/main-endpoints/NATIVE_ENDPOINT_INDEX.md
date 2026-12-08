# AX06 — shared-register native endpoint preparation

Status: PREPARED_UNCOMPILED (new standalone wrappers).
Existing evidence is the complete Monster root native pass at
[2a216a7d3421774919e03413363a73861efc2610](https://github.com/randogelist/attack-on-stokes/commit/2a216a7d3421774919e03413363a73861efc2610).
The old transfer was in that import closure. That evidence does not
verify any newly added declaration or this new source revision.

## Public endpoint

```lean
theorem ax06_native (q : ℕ) [Fact q.Prime] : StraightLineBound q
```

StraightLineBound quantifies over each well-typed shared-register program
P and assumes that its output image has at least two elements. It gives

    q - 1 ≤ (imageCard q P.output - 1) * 2 ^ P.mulCount.

No unresolved mathematical hypothesis in the new candidate signature.
There is no dependence on AX05, AX07 or the final Monster root.

## Supplier and corollary register

- supplication_01/DegreeSupply_uncompiled.lean: generic register and
  output degree suppliers, calling CORE.StraightLine.Program's existing
  polynomial_degree_le and output_degree_le proofs.
- supplication_02/NativeTransfer_uncompiled.lean: native endpoint uses
  the existing conditional transfer and reassembles AX04 using the
  previous AX01 power-sum and AX03 fibre-indicator providers, with AX02.
  This small adapter is local to AX06 pending a dedicated AX04 native
  facade. No other node files are edited.
- ax06_register_bound_native: same bound for any retained register with
  nonconstant evaluation image, against the entire program's multiplication count.
- ax06_binary_bound_native: q - 1 ≤ 2 ^ P.mulCount for exactly two outputs.

The conditional Endpoint.lean, SUB_PACKAGE_MAIN.lean, historical evidence,
shared model, theorem root and global index are preserved. No general
cryptographic hardness, arbitrary algorithm bound, or exact gate-count
optimality is asserted.

## Isolated work check

Package: Irrationality-operator
Target: +UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_STRAIGHT_LINE_MULTIPLICATION_COUNT.AX06WorkCheck_uncompiled:leanArts

Existing NATIVE_PACKAGE.+ library glob covers the new module. The check
imports only the new native AX06 facade and its upstream dependencies.
It requests exact declaration and transitive axiom readouts and tests
each new computational-bound interface. Compiler slot assignment for
this independent target has not been established. No request has been
submitted and no certification, admission or binary publication is
claimed.
