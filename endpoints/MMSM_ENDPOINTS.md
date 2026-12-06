# MMSM endpoint register

**Main package anchors:** `MMSM` and `QUANTUM_EXCLUSION`.

**Branch:** `main`  
**Tier:** B-Tier  
**Status:** open  
**Live source:** [`B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`](../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean)

This is the canonical endpoint register for the Strong Measureman goal

\[
\forall d\ge 2,\quad \Omega\in\{\mathbb T^d,\mathbb R^d\},\quad
\forall \nu>0:\qquad
A_\infty\subseteq\operatorname{Reg}_\infty,\qquad
\mu_{d,\Omega}(A_\infty)=1.
\]

One probability law is fixed for each dimension and domain before viscosity,
horizon, or certificate budget varies. The generic Lean spine accepts that law
as an input; construction of the prescribed centered full-support Gaussian on
each native data space is still a provider obligation.

## Live endpoint spine

| ID | Boundary | Live declarations | Current obligation |
|---|---|---|---|
| `MMSM-C` | Common cell | `Model`, `Model.admitted`, `FrontierAt`, `full_of_null_gap` | Instantiate the native data space, selected global witnesses, exact trace, regular set, and fixed law. |
| `MMSM-N` | Native soundness | `NativeSpine`, `NativeSpine.soundness` | Realize M4 → M3 → M1/M2 so every selected trace is ordinarily regular. |
| `MMSM-W` | Finite-window coverage | `Windows`, `finiteTraces_exhaust`, `window_mass`, `coverage_of_sections`, `coverage_of_realization` | Prove measurable section exhaustion, full mass on every horizon, and a null or exact global realization gap. |
| `MMSM-A` | Fixed-law action coverage | `coverage_of_cutoffs` | Prove null physical failure and a null regular-to-selected trace gap under the same fixed law. |
| `MMSM-QE` | Physical exclusion bridge | `MMSM_of_quantum_exclusion`, `MMSM_iff_quantum_exclusion_and_null_gap` | Prove physical zero defect and the separate null selected gap after exact action-domain identification. |
| `MMSM-F` | All-dimensional frontier | `MMSM`, `MMSM_of_routes` | Supply `MMSM-C`, `MMSM-N`, measurability, and one coverage provider for every `(d, Ω, ν)`. |
| `MMSM-X` | Exceptional-set consequence | `frontier_null_exceptions`, `MMSM_with_exceptions` | Conditional consequence after `MMSM-F`; it does not prove existence or emptiness of exceptional data. |

The capstone is:

```lean
BTierLeanTreeMirror.MMSM.MMSM_of_routes
```

## QUANTUM_EXCLUSION route

[QUANTUM_EXCLUSION](QUANTUM_EXCLUSION.md) is the main physical regularity
interface. Its source defines the all-finite-horizon action domain, the
restricted exceptional measure, and the zero-defect equivalence. With a sound
complete certificate family, it also records the exact ordered mass
exhaustion. The native action criterion and full-mass estimate remain open.

The new bridge preserves the selected-representation obligation:

```text
sound measurable MMSM frontier
  ↔ physical zero defect AND null regular-to-selected gap.
```

The all-cell law remains indexed only by dimension and domain. The full
mathematical scope and paper-level Gaussian route are in
[the specification](../docs/QUANTUM_EXCLUSION.md).

## Retired endpoint aliases

The former seven-stage endpoint hierarchy is no longer live:

| Retired ID | Canonical replacement |
|---|---|
| `E0` | `MMSM-C` |
| `E1`, `E2`, `E3` | `MMSM-W` |
| `E4` | `MMSM-A` |
| `E5` | `MMSM-F` |
| `E6` | `MMSM-X` |

Former paper nodes `00–17` are absorbed by these boundaries. Nodes `18–20`
remain lateral transfer, universal-admission, and obstruction questions.

## Specializations

### T3

`T3_STRONG_MEASUREMAN` is `MMSM-F` at `d = 3` and the torus. It remains
open. Historical source checks established several model-specific components,
but they do not compile or certify the consolidated source. The load-bearing
open input is a full-mass provider under the prescribed fixed law, historically
recorded as `SM-T08` feeding `SM-T09`.

### R3

`R3_STRONG_MEASUREMAN` is `MMSM-F` at `d = 3` and whole space. It remains
open. Its fixed law and measurability, native soundness, and a full-mass
coverage provider must still be supplied.

Cross-domain `SM-IFF` is lateral: it may transfer a proved specialization but
is not required when each cell is discharged directly.

## Evidence boundary

The current split-module source is **prepared and uncompiled**. Historical Lean
checks remain evidence only for their exact historical declarations and source
commits. They are not promoted to a work pass for this consolidated tree.
No final certification, database admission, or published binary is claimed.

