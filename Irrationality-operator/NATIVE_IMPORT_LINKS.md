# Native import links

The package now uses **Lean-level import facades** as the portable equivalent
of symbolic links.

Real filesystem symlinks are deliberately avoided: Git/Windows checkout
behavior can vary, and linking a theorem-bearing `.lean` file under another
module path can re-elaborate declarations rather than alias them. A thin Lean
module instead imports the original checked module and exposes stable theorem
names.

## FRONTDOOR

The narrow import is:

```lean
import NativeImports.Frontdoor
```

The package umbrella is:

```lean
import NativeImports
```

Stable endpoints:

```lean
NumberTheory.NativeImports.FRONTDOOR
NumberTheory.NativeImports.FRONTDOOR_CRITICAL_MEASURE
```

Stable object aliases:

```lean
NumberTheory.NativeImports.FrontdoorStatement
NumberTheory.NativeImports.FrontdoorFamily
NumberTheory.NativeImports.FrontdoorBinaryFamily
NumberTheory.NativeImports.FrontdoorFullFamily
NumberTheory.NativeImports.FrontdoorAnchor
```

The facade delegates to `NumberTheory.Frontdoor.frontdoor_native` and
`NumberTheory.Frontdoor.native_hausdorffMeasure_critical`. It adds no
mathematical premise and does not copy either proof.

## Extension rule

Future project endpoints should receive one facade module
`NativeImports/<Endpoint>.lean`, then be added to `NativeImports.lean`. This
keeps downstream imports stable even when an endpoint's internal edge/bridge
layout changes.
