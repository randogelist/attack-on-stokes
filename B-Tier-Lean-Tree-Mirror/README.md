# MMSM and QUANTUM_EXCLUSION

Package version `0.5.0`. Both main anchors are imported by:

```lean
import BTierLeanTreeMirror
```

**MMSM is conditionally closed under `CX_quantum_exclusion`** in
[the native application](../endpoints/MMSM_ENDPOINTS.md). Its work pass
covers the imported modules at the recorded revision. The standalone
aggregate has a separate build scope.

## Module map

| Module | Responsibility |
|---|---|
| `MMSM.Common` | Selected trace image, native exact-readout soundness, coverage and frontier. |
| `MMSM.FiniteTrace` | Finite-budget exhaustion and horizon trace sets, backed by the native predicate proof. |
| `MMSM.Window` | Finite native witness sections and compatible global realization. |
| `MMSM.Action` | Existing fixed-law cutoff route. |
| `MMSM.Frontier` | Assembly over all dimensions, domains and positive viscosities. |
| `QUANTUM_EXCLUSION.Core` | Finite-action domain and its exceptional event. |
| `QUANTUM_EXCLUSION.Measure` | Actual restricted exceptional measure, defect, and zero-defect equivalences. |
| `QUANTUM_EXCLUSION.Certificates` | Sound complete catalogue interface, prefixes, and ordered mass exhaustion. |
| `QUANTUM_EXCLUSION.MMSMBridge` | Physical exclusion plus the null selected-representation gap. |
| `QUANTUM_EXCLUSION.Observation` | Finite-observation probability majorants and the all-cell MMSM receiver. |

All module names above have prefix `BTierLeanTreeMirror.`. The two aggregate
modules are `BTierLeanTreeMirror` and
`BTierLeanTreeMirror.QUANTUM_EXCLUSION`.

The `+BTierLeanTreeMirror.MMSM.FiniteTraceCheck:leanArts` worker target checks
the public set interface using the finite-trace module alone. That module uses
Mathlib's set notation and the native proof in `Nativizer05.IndexedSetCore`.

## Local Lean imports

This package resolves its Mathlib and upstream library modules from the shared
`LeanCutout/NativeMathlib/MMSMFoundation` source tree. Its Lake manifest has no
external packages. [LOCAL_IMPORT_CLOSURE.json](LOCAL_IMPORT_CLOSURE.json) records
the pinned sources and widget files read during compilation.

The `+BTierLeanTreeMirror.LocalImportsCheck:leanArts` worker target imports the
public aggregate, the individually addressable modules outside that aggregate,
and the GGH root from `Spine/GGH.lean`. The separate `+GGH:leanArts` target builds
that exact root with the same local foundation.
It compares the direct imports recorded in the loaded `.olean` files with the
source inventory and checks that every resolved `.olean` is in the package
build directory or the pinned Lean installation.

## Main source endpoints

```lean
BTierLeanTreeMirror.QUANTUM_EXCLUSION.QUANTUM_EXCLUSION
BTierLeanTreeMirror.QUANTUM_EXCLUSION.CertificateFamily.defect_eq_one_sub_prefix_mass
BTierLeanTreeMirror.QUANTUM_EXCLUSION.CertificateFamily.zeroDefect_iff_prefix_full
BTierLeanTreeMirror.QUANTUM_EXCLUSION.zeroDefect_of_observations
BTierLeanTreeMirror.MMSM.MMSM_of_observation_bounds
BTierLeanTreeMirror.MMSM.MMSM_of_quantum_exclusion
BTierLeanTreeMirror.MMSM.MMSM_iff_quantum_exclusion_and_null_gap
BTierLeanTreeMirror.MMSM.MMSM_of_routes
```

For an action profile `A : Nat → D → ℝ≥0∞`, the regularity domain consists of
data whose action is finite at every indexed horizon. Index `n` means the
physical horizon `n + 1`. Its complement is measured by `μ.restrict`, under
the original fixed probability law. Finite action on every horizon is not a
uniform bound over all horizons.

A sound complete certificate family with measurable regions and decreasing
horizon events gives the exact mass formula

```text
μ(regularityDomain A) = inf_n sup_N μ(prefix n N).
```

The new MMSM bridge consumes physical zero defect and the separate null gap
between ordinary regularity and selected global GGH admission. Neither
nullity is manufactured by the structural equivalence.

## Contracts and remaining work

- [QUANTUM_EXCLUSION register](../endpoints/QUANTUM_EXCLUSION.md)
- [MMSM register](../endpoints/MMSM_ENDPOINTS.md)
- [Mathematical specification and analytical obligations](../docs/QUANTUM_EXCLUSION.md)
- [Finite-observation majorant and open Gaussian providers](../docs/QUANTUM_EXCLUSION_OBSERVATION.md)

[`PW.analysis`](../PriorityBase/MMSMPhysical/MMSMPhysical/LocalNative/Deterministic/PW/main.lean) supplies native PDE identification, GGH soundness
and exact equality of the trace and regularity sets. The native application
constructs the Gaussian laws. Zero defect for those laws remains open.
The certificate route is optional for this implication.

The default target remains `BTierLeanTreeMirror` with Lean 4.33.0.
Native checks require an assigned E worker. Final certification and
admission remain separate.

## Bounded Turing complexity (pointwise lateral receiver)

[BOUNDED_TURING_COMPLEXITY](../docs/BOUNDED_TURING_COMPLEXITY.md) and its
[endpoint register](../endpoints/BOUNDED_TURING_COMPLEXITY.json) specify an
all-dimensional finite-horizon reduction to low/0'-computable names, with
spatial localization on R^d. The imported generic module
`BTierLeanTreeMirror.QUANTUM_EXCLUSION.BoundedTuringComplexity` receives the
explicit reach, low-basis, native QE-PDE and FRONTKNOB certificate hypotheses.
This uncompiled receiver does not establish native providers, pointwise
regularity, totality, or the fixed-law MMSM closure.
