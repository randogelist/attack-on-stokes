# Strict A-Tier native-import links for zeta three

Status: **PREPARED; exact assigned-worker result required**.

The new source separates theorem construction from closed soft-A selection.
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

The A-Tier target is:

```text
+OddZetaConditional.Zeta3Native.ATierWorkCheck:leanArts
```

Assigned worker: `leaner-e-08`.

The work check requires every bridge and alias root to have exactly the standard
Lean axiom allowance (`propext`, `Classical.choice`, `Quot.sound`) and traverses
the full kernel dependency closure. Any project axiom, including either current
soft-A selector, fails the target.

This promotes the **parameterized package interface** to strict A-Tier. It does
not turn an unproved provider proposition into an unconditional theorem. A
closed unconditional zeta-three root still requires a theorem-backed provider
of one exact interface; routing the existing standing axiom through an alias
would remain soft A-Tier.
