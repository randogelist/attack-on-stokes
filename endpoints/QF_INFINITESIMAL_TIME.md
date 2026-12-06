# QF infinitesimal-time bridge network

**Branch:** `main`  
**Package:** `B-Tier-Lean-Tree-Mirror`  
**Namespace:** `BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime`

## Core theorem

For an explicit `QFTimeProvider E`, define

```text
HasInfinitesimalQFTime P x :=
  forall epsilon > 0, P.certifiedFrom x epsilon

IsStrongForPositiveTime P x :=
  forall t > 0, P.strongAt x t
```

The provider exposes only the two analytical interfaces needed by the proof:
certificate soundness after its onset and certificate completeness from every
positive strong-evolution onset. The domain-free theorem is

```text
hasInfinitesimalQFTime_iff_isStrongForPositiveTime
```

and gives the exact set equality

```text
infinitesimalQFSet P = positiveTimeStrongSet P.
```

This is an ordinary zero-time germ. No nonstandard infinitesimal number is
introduced.

## Registered spatial endpoints

The same theorem is exposed in the existing MMSM registry as

```text
QF_INFINITESIMAL_TIME_T3
QF_INFINITESIMAL_TIME_R3
QF_INFINITESIMAL_TIME_TORUS_ANY_DIMENSION
QF_INFINITESIMAL_TIME_WHOLE_SPACE_ANY_DIMENSION
QF_INFINITESIMAL_TIME_ALL_DIMENSIONS_BOTH_DOMAINS
```

The `T^3` and `R^3` modules are staged before the all-dimensional endpoint.
The whole-space and dimensional analytical providers remain separate inputs;
no domain-transfer theorem is silently used.

## Interconnections

`QFActionBridge` identifies the existing finite-horizon action domain with the
preimage of the QF zero germ. From it the package derives:

1. the action domain is the positive-time strong preimage;
2. the bad set is its complement;
3. the exceptional measure is the fixed law restricted to that complement;
4. zero defect is equivalent to full mass of either the infinitesimal-QF or
   positive-time-strong preimage;
5. sound complete finite certificates identify their domain with the same set;
6. prefix mass exhaustion is equivalent to full mass of that set;
7. vanishing finite-observation bounds force full mass of that set;
8. one-cell MMSM is equivalent to full mass of that set plus the null selected
   representation gap;
9. the same equivalence assembles over every finite `d >= 2`, both registered
   domains, and every positive viscosity.

Named capstones include

```text
QUANTUM_EXCLUSION_AT_INFINITESIMAL_TIME
frontier_iff_positiveTimeStrong_full_mass_and_null_gap
frontier_iff_infinitesimalQF_full_mass_and_null_gap
BTierLeanTreeMirror.MMSM.MMSM_iff_positiveTimeStrong_full_mass_and_null_gap
BTierLeanTreeMirror.MMSM.MMSM_iff_infinitesimalQF_full_mass_and_null_gap
```

## Open analytical obligations

The bridge network does not construct:

- the native NSE `QFTimeProvider`;
- the exact finite-horizon action criterion represented by `QFActionBridge`;
- the prescribed fixed Gaussian laws;
- the zero-defect, certificate-exhaustion, or observation-vanishing estimate;
- the selected global GGH witness family or its null representation gap.

Those obligations remain explicit theorem binders. A successful native module
build is a scoped work pass only; final certification, database admission, and
binary publication are separate evidence stages.
