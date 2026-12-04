# Strong Measureman specialization register

The canonical all-dimensional endpoint register is
[`MMSM_ENDPOINTS.md`](MMSM_ENDPOINTS.md). The live Lean source is
[`B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`](../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean).

## Current endpoint boundaries

| ID | Live boundary | Status |
|---|---|---|
| `MMSM-C` | model, admitted image, frontier, null-gap transfer | prepared; uncompiled |
| `MMSM-N` | native M4 → M3 → M1/M2 soundness | provider open |
| `MMSM-W` | finite-window full-mass provider | provider open |
| `MMSM-A` | fixed-law action full-mass provider | provider open |
| `MMSM-F` | all-dimensional `MMSM_of_routes` | open goal |
| `MMSM-X` | two null exceptional sets after Frontier | conditional consequence |

## T3 specialization

`T3_STRONG_MEASUREMAN` (`SM-T09`) is `MMSM-F` at `d = 3` and the torus.
It remains open.

The principal action-route input is still the fixed-law coverage estimate
historically labelled `SM-T08`. In the canonical spine its required output is:

```lean
CoverageRoute μ M
```

that is, `μ M.admitted = 1`. A finite-window provider may establish the same
output instead. See [`T3_STRONG_MEASUREMAN_PLAN.md`](T3_STRONG_MEASUREMAN_PLAN.md).

## R3 specialization

`R3_STRONG_MEASUREMAN` (`SM-R09`) is `MMSM-F` at `d = 3` and whole
space. It remains open. The current inputs are:

- the prescribed fixed law and measurability;
- a native exact-readout `NativeSpine`;
- one full-mass `CoverageRoute`.

## Retired and normalized identifiers

| Historical ID | Current disposition |
|---|---|
| `SM01` | The physical and representation defects are normalized at the action provider and exposed after Frontier by `frontier_null_exceptions`. |
| `SM03` | Window restriction/global realization is consumed by `coverage_of_sections` or `coverage_of_realization`. |
| `SM04` | Null exceptional sets are `MMSM-X`; additional meagreness or nowhere-dense claims are separate. |
| `SM-T01`–`SM-T07` | Historical torus-provider evidence. Reconnect their exact current declarations before using them in the one-file spine. |
| `SM-T08` | Open fixed-law action provider. |
| `SM-T09` | Open T3 specialization. |
| `SM-T10` | Historical finite-section evidence; the current generic finite-section source is prepared and uncompiled. |
| `SM-IFF` | Lateral cross-domain transfer, not a prerequisite of direct all-cell assembly. |

## Historical evidence

A periodic bundle covering historical `SM-T01` and `SM-T03`–`SM-T07` was
reported checked at source commit
`6f0c6446ded9a8ba72bb9e4fa484101e640c6452` with Lean 4.33.0.
The old register also recorded historical checks for `SM03` and `SM-T10`.

That evidence remains attached only to those exact historical declarations.
The former `B-Tier-Major-Major` paths are deleted and are not current source
locations. The consolidated one-file spine has no matching work pass yet.

No theorem status is promoted by this register.
