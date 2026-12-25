# mo-152672 — declaration-first Lean package

- Target: `OMA.S_mo_152672.main`
- Declaration module: `Mo152672.Main`
- Toolchain: Lean 4.33.0
- Foundation: pinned local `NativeMathlib433`
- Native target: `+Mo152672.Main:leanArts`

The first work check compiles the exact target proposition as
`mainStatement : Prop`. It intentionally does not claim a proof of the
proposition and contains no `sorry`, `sorryAx`, or added axiom.

After the declaration-only work check, proof modules are added under
`Mo152672/Spine` and the final theorem `main` is assembled against the
unchanged proposition.
