# B-Tier-Lean-Tree-Mirror

One Lean source file carries the MMSM B-Tier spine:

```text
selected global model
  → M4 → M3 → M1/M2 → exact-readout soundness
  → window provider OR fixed-law action provider
  → full selected mass
  → MMSM for all d ≥ 2, both domains, and all ν > 0
```

```lean
import BTierLeanTreeMirror
```

Capstone:

```lean
BTierLeanTreeMirror.MMSM.MMSM_of_routes
```

Canonical endpoint register:

- [`endpoints/MMSM_ENDPOINTS.md`](../endpoints/MMSM_ENDPOINTS.md)
- [`endpoints/MMSM_ENDPOINTS.json`](../endpoints/MMSM_ENDPOINTS.json)

Each quantified cell supplies a `NativeSpine`, a measurable admitted trace
image, and a `CoverageRoute`. The window and action constructions are normalized
to the same proposition: the selected admitted image has mass one under the
fixed law.

Former E0–E6 endpoints and `SM-*` identifiers are compatibility or
specialization labels. Their current dispositions are recorded in the
canonical endpoint register; deleted source paths are not live endpoints.

This remains a conditional B-Tier assembly. Native PDE and fixed-law
probability providers are not discharged or certified here.
