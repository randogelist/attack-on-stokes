# AX04 native supplier handoff

Classification: SOURCE_INTERFACE_READY; standalone native verification pending.
Inspected main revision: 77d7f1fe9a573f9261739c6bdc5ddd66b33c8fff.
Historical parent native pass: 2a216a7d3421774919e03413363a73861efc2610
(whole Monster root only, not the new independent AX04 declaration).

## Canonical downstream interface

```lean
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.NATIVE_SUB_PACKAGE_MAIN

-- Inside namespace UniversalPrimeMonsterTheorem:
-- ax04_native (q : ℕ) [Fact q.Prime] : PolynomialBound q
-- AX04_UNIVERSAL_COMPRESSION_BOUND q F hF :
--   q - 1 ≤ (imageCard q F - 1) * F.natDegree
```

The existing native proof is composed from ax01_native,
polynomial_eval_sum_zero_of_natDegree_lt, fibreIndicatorWitness_native_candidate,
and UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION. No dependency on AX05, AX06, AX07,
Target_Theorem or MonsterPackage. The original conditional facade is retained.

## Interface audit at the inspected revision

- AX01: canonical ax01_native already consumed.
- AX02: conditional cancellation proof consumed with theorem-backed AX01 supply.
- AX03: existing theorem-backed fibreIndicatorWitness_native_candidate consumed.
  Separate native AX02/AX03 facades were not present at this revision.
- AX05: NativeTransfer.lean imports the AX04 native facade and consumes ax04_native.
- AX06: NativeTransfer_uncompiled.lean retains its private ax06_polynomial_supply
  adapter. Its owner can replace that adapter body by ax04_native q, add the
  canonical AX04 native facade import, and remove obsolete direct supplier imports
  if no other declarations require them. Keep all existing AX06 declarations,
  dependent program-size binders, and register/output theorem statements unchanged.
- AX07: main-endpoints/NativeEndpoint.lean imports the AX04 native facade and
  calls ax07_of_polynomial_bound q (ax04_native q).

No other AX worker files are changed by this handoff. Later upstream facade
changes require another exact source check; this record is not compiler evidence.

## Standalone acceptance target

Package: Irrationality-operator
Target: +UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.AX04NativeWorkCheck:leanArts

Three theorem applications and three exact axiom readouts are present.
The binary specialization is tested, not a new research premise.
Physical compiler authorization for this target is outstanding. No submission,
polling, local Lean/Lake/kernel audit, evidence promotion or final certification.
