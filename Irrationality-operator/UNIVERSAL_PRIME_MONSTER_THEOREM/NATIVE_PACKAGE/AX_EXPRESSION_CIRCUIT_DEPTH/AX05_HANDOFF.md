# AX05 — standalone native endpoint preparation

Scope: multiplication-depth transfer only. Existing conditional and
unconditional root source, shared CORE, other AX nodes, central organisation
and evidence records are not modified by this batch.

Inspected base: 5a320f09ca6f034acf47448b8badd1309f4c74ab
Recorded passing original root revision: 2a216a7d3421774919e03413363a73861efc2610
Recorded request: universal-prime-monster-native-2a216a7d-e01-r2
Historical evidence applies to that exact revision. It is not a new AX05 pass.

## Export and local subspine
- Existing: UniversalPrimeMonsterTheorem.UNIVERSAL_PRIME_EXPRESSION_DEPTH
  with PolynomialBound q as explicit input; unchanged.
- Prepared: UniversalPrimeMonsterTheorem.ax05_native and
  UNIVERSAL_PRIME_EXPRESSION_DEPTH_native
  (q : ℕ) [Fact q.Prime] : ExpressionBound q.
- Generic degree supplier remains in shared CORE.
- NativeTransfer consumes the canonical ax04_native from the concurrent
  AX04 native facade, then reuses the established AX05 transfer.
- NATIVE_SUB_PACKAGE_MAIN.lean is opt-in. The old conditional
  SUB_PACKAGE_MAIN import closure remains unchanged by this batch.
- AX05 imports neither AX06 nor AX07 packages.

## Native work-check candidate
Module: UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_EXPRESSION_CIRCUIT_DEPTH.NativeWorkCheck
Target: +UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_EXPRESSION_CIRCUIT_DEPTH.NativeWorkCheck:leanArts
Package: Irrationality-operator
Three examples exercise the exact native endpoint, its concrete inequality,
and binary compression. The target requests declaration and axiom readouts.
Logical assignment: AX05
Physical compiler assignment: leaner-e-05, explicitly authorized by operator.
Classification at source publication: PREPARED_UNCOMPILED
The work-check request and matching native result are recorded separately.
No local Lean/Lake/kernel execution, no polling, no evidence promotion or
final certification. Provider revision 286f544daf68c3dbb0aba5f3493f105d92157d78 retained.
