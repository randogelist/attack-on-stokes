# Attack on Stokes

## Reduced project input

Routine reparsing now uses this small set:

1. [`PROJECT_GOAL.txt`](PROJECT_GOAL.txt)
2. [`B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`](B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean)
3. [`endpoints/MMSM_ENDPOINTS.json`](endpoints/MMSM_ENDPOINTS.json)
4. [`ci/workflow.json`](ci/workflow.json)
5. [`lean-toolchain`](lean-toolchain)

Read [`AGENTS.md`](AGENTS.md) when modifying repository source and
[`CI_WORKFLOW.md`](CI_WORKFLOW.md) only when native execution or evidence is in
scope.

## MMSM · canonical B-Tier spine

For every finite `d >= 2`, both `T^d` and `R^d`, and every `nu > 0`, choose one
fixed Gaussian law per dimension and domain and prove

```text
A_infinity subset Reg_infinity
mu(A_infinity) = 1
```

The live logical assembly is:

```text
selected global model
  -> M4 -> M3 -> M1/M2 -> exact-readout soundness
  -> finite-window provider OR fixed-law action provider
  -> full selected mass
  -> all dimensions, both domains, all positive viscosities
```

The canonical source is
[`B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`](B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean).
Every cell still needs native analytic providers; this organization does not
claim proof or certification.

## Supporting GGH material

The abstract Candidate One interface now lives at [`Spine/GGH.lean`](Spine/GGH.lean),
and its frozen endpoint statement at
[`endpoints/GGH_ENDPOINT.txt`](endpoints/GGH_ENDPOINT.txt). They support the
macro GGH representation goal without enlarging the routine MMSM input set.

## Registers

[MMSM endpoints](endpoints/MMSM_ENDPOINTS.md) ·
[3D specialization](endpoints/STRONG_MEASUREMAN_THEOREMS.md) ·
[broader frontier](endpoints/MAIN_FRONTIER.json) ·
[reduced input map](endpoints/ROOT_INPUT.md)

No assistant-local Lean, Lake, kernel audit, or hashing is authorized. Native
work requires an explicitly assigned E: worker, and a work pass remains
separate from final certification and publication.
