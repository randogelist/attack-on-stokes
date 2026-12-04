# B-Tier-Lean-Tree-Mirror

One source file carries the MMSM B-Tier spine:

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

Each quantified cell supplies a `NativeSpine`, measurable admitted trace image,
and a `CoverageRoute`. The window and action constructions are normalized to the
same proposition: the selected admitted image has mass one under the fixed law.

This remains a conditional B-Tier assembly. Native PDE and fixed-law probability
providers are not discharged or certified here.