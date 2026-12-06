# Strict A-Tier native-import links for zeta three

Status: **NATIVE WORK PASS for the complete parameterized package interface**.

The source separates theorem construction from closed soft-A selection.
`Zeta3Native.ATier` imports only the parameterized native raw and sharp proof
routes. It declares no project axiom. Its exact provider alternatives are:

```lean
Zeta3Native.ATier.RawProvider
Zeta3Native.ATier.SharpProvider
```

and its strict package root is:

```lean
Zeta3Native.ATier.ZETA3_IRRATIONAL
    (provider : Zeta3Native.ATier.Provider) :
    Irrational Zeta3Native.zetaThree
```

`OddZetaConditional.NativeImports.Zeta3` is the stable Lean-level symbolic-link
module. It exposes `NumberTheory.NativeImports.ZETA3_INTERFACE`,
`ZETA3_SPEC`, `ZETA3_EVIDENCE`, the `ZETA3` theorem, direct raw and sharp
links, and the two actual Riemann-zeta formulations. Consumers no longer depend
on the internal Beukers/AHVR file layout.

## Exact native result

The complete assigned-worker audit passed at source
`90630248a6cdb1f3a0b066f4e0b3e65bf7472684`.

| Binding | Value |
|---|---|
| Request | `zeta3-atier-native-imports-20261206-e08-r1` |
| Test commit | `f4b781bc3ea9f28812b11eb42d3a8236ac356b71` |
| Worker | `leaner-e-08` / `Leaner-08` |
| Package | `attack-on-zeta` |
| Target | `+OddZetaConditional.Zeta3Native.ATierWorkCheck:leanArts` |
| Run | `47709604601` |
| Job | `146272021977` |
| Result | `FINISHED`, build exit `0` |
| Build | 8,773 jobs |

Every one of the eleven internal and stable exported roots printed exactly:

```text
[propext, Classical.choice, Quot.sound]
```

The full transitive kernel type/value dependency closure completed for every
root. In particular, neither `Zeta3Native.SoftA.AHVRPNT`, the standing sharp
AHVRPNT axiom, another project axiom, nor `sorryAx` occurred.

The terminal markers were:

```text
ZETA3_A_TIER_PROVIDER_INTERFACE_CHECK_COMPLETE
ZETA3_A_TIER_NATIVE_IMPORT_LINK_CHECK_COMPLETE
ZETA3_A_TIER_PACKAGE_CHECK_COMPLETE
```

The exact result binding and observed roots are retained in
[`evidence/zeta3-atier-native-imports-20261206-e08-r1.json`](evidence/zeta3-atier-native-imports-20261206-e08-r1.json).

## Evidence boundary

This establishes fullness of the **parameterized native-import package** at the
native work-pass level: either exact theorem-backed provider can be linked into
the checked irrationality endpoint through the stable import surface.

It does not turn an unproved provider proposition into an unconditional theorem.
A no-argument theorem `Irrational zetaThree` still requires a proved inhabitant
of one exact provider interface. Routing either existing standing axiom through
an alias remains soft A-Tier. Final certification, database admission, and a
published compiled binary are also separate evidence stages.
