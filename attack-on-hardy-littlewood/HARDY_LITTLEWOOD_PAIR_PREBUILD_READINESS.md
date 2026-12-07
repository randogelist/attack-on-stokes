# Hardy–Littlewood AX/WX prebuild readiness

Branch: `main`  
Target tier: B-Tier/A-Tierable conditional closure  
Package: `attack-on-hardy-littlewood`  
Assigned worker: `leaner-e-02`

## Naming boundary

```text
AX_RH                 accepted A-Tier axiom
AX_AHVRPNT            accepted A-Tier axiom
WX_PAIR_LOGDERIV_GRAM unresolved work axiom
WX_TWO_POINT_INPUT    unresolved work axiom
```

The five Gram components are separately named `WX_*`. A work check cannot
promote them to `AX_*`.

## Current readiness

The AX/WX naming refactor is prepared for a fresh native work check. The earlier
pre-convention source passed on Leaner-02, but that receipt remains bound to its
historical source commit and does not verify the renamed declarations.

## Import graph

```text
Core -> Endpoint
PairCore -> PairEndpoint -> PairFrontier -> PairPrebuild -> Audit -> PairWorkCheck
AffinePair -> StrengthenedSpine -> StrengthenedEndpoint -> StrengthenedPrebuild
```

`AttackOnHardyLittlewood.lean` imports both tracks and their work checks.

## Conditional dependency boundary

```text
AX_RH
+ WX_PAIR_LOGDERIV_GRAM
+ PairBridgeSpine
-> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN
```

and

```text
AX_AHVRPNT
+ WX_TWO_POINT_INPUT
-> WX_PAIR_LOGDERIV_GRAM
-> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN.
```

Canonical frontdoors:

```text
AX_RH_WX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
AX_AHVRPNT_WX_TWO_POINT_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
AX_AHVRPNT_WX_COMPONENTS_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
```

## Static source conditions

- No assistant-local Lean, Lake, or kernel command was run.
- Lean is pinned to `4.33.0`.
- The package has no external Lake dependency.
- The synthetic `True` models are isolated in prebuild modules.
- Historical native receipts are not rewritten.
- The root MMSM/QUANTUM_EXCLUSION goal is unchanged.

## Fresh submission bindings

Pair target:

```text
repository: randogelist/attack-on-stokes
commit: <exact refactor commit>
package: attack-on-hardy-littlewood
target: +AttackOnHardyLittlewood.PairWorkCheck:leanArts
worker: leaner-e-02
```

Complete folder target:

```text
repository: randogelist/attack-on-stokes
commit: <exact refactor commit>
package: attack-on-hardy-littlewood
target: +AttackOnHardyLittlewood:leanArts
worker: leaner-e-02
```

## Interpretation

An exit-zero result would establish only a scoped native work pass for the
AX/WX-named proposition-level assembly. It would not prove `AX_RH`, discharge
any `WX_*` input, prove Hardy–Littlewood, constitute final certification,
perform database admission, or publish a verified binary.
