# Native import links

**Status: the FRONTDOOR import facade and its alias work check passed on the assigned native E worker.**

Compiled source: `9a66f9383cb12db92f6c075d1616b0a45ef00941`.

- [Facade build](https://github.com/randogelist/test/actions/runs/47703448041/job/146252544319): `+NativeImports.Frontdoor:leanArts`, exit 0.
- [Alias and axiom work check](https://github.com/randogelist/test/actions/runs/47703649152/job/146253168953): `+NativeImports.WorkCheck:leanArts`, exit 0.

Both stable theorem aliases have exactly the transitive axiom profile
`[propext, Classical.choice, Quot.sound]`. This is native work-check evidence,
not provider final certification or database admission.

The package uses **Lean-level import facades** as the portable equivalent of
symbolic links.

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

## Repository-source build

The [local FRONTDOOR package](Local/README.md) uses the same theorem and
facade sources with the shared repository foundation and a Lake manifest
without external dependencies. Its source inventory is prepared for the
assigned native E worker check.

## Extension rule

Future project endpoints should receive one facade module
`NativeImports/<Endpoint>.lean`, then be added to `NativeImports.lean`. This
keeps downstream imports stable even when an endpoint's internal edge/bridge
layout changes.

Exact request, worker, source, and axiom evidence is recorded in
[`NATIVE_IMPORT_LINKS.json`](NATIVE_IMPORT_LINKS.json).
