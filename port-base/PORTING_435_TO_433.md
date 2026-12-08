# Lean 4.35.0-rc3 → 4.33.0 backport assessment

Source snapshot: CoolRmal/odd-zeta-irrationality@4a9a71ccbd1d7ef229bf149e56f3f8d6c53416eb
Frozen inspected project source: acd83a28781a645754ddaa546b54556f7037d934

## Exact environment comparison

| Layer | Upstream | Target |
| --- | --- | --- |
| Lean | 4.35.0-rc3, 470d5ce1400764999581fd26d5d72b00d990b0f4 | 4.33.0, d8b18978322de05a8f3dba51ef03cf5461676c17 |
| Mathlib | 3cb72cfd416d1b5ec4b930d67648ef036a5df24f | db584cd6d46c92f209a44c0f1c829460d327499d, NativeMathlib433 |
| Lake manifest | 1.3.0 | 1.2.0 |

The two Mathlib revisions' lean-toolchain files were read and match these versions.
The actual repository copy of Mathlib/Analysis/Complex/Circle.lean matches the target revision's returned blob identity. No digest calculation was performed.

### Reviewed reverse-renames

- `ite_eq_left` → `if_pos` — native-work-pass evidence in this port. Exact Lean source file: `src/Init/Core.lean`.
- `ite_eq_right` → `if_neg` — native-work-pass evidence in this port. Exact Lean source file: `src/Init/Core.lean`.
- `dite_eq_left` → `dif_pos` — source-matched declarations, not native-tested in this port. Exact Lean source file: `src/Init/Core.lean`.
- `dite_eq_right` → `dif_neg` — source-matched declarations, not native-tested in this port. Exact Lean source file: `src/Init/Core.lean`.
- `Nat.div_eq_ite` → `Nat.div_eq` — source-matched declarations, not native-tested in this port. Exact Lean source file: `src/Init/Data/Nat/Div/Basic.lean`.
- `Nat.mod_eq_ite` → `Nat.mod_eq` — source-matched declarations, not native-tested in this port. Exact Lean source file: `src/Init/Data/Nat/Div/Basic.lean`.
- `Bool.eq_false_of_ne_true` → `eq_false_of_ne_true` — source-matched declarations, not native-tested in this port. Exact Lean source file: `src/Init/Prelude.lean`.
- `Bool.eq_true_of_ne_false` → `eq_true_of_ne_false` — source-matched declarations, not native-tested in this port. Exact Lean source file: `src/Init/Prelude.lean`.

Sources: [Lean 4.34 release notes](https://lean-lang.org/doc/reference/latest/releases/v4.34.0/), [conditional naming change #14501](https://github.com/leanprover/lean4/pull/14501), [old Lean source](https://github.com/leanprover/lean4/tree/d8b18978322de05a8f3dba51ef03cf5461676c17/src/Init), [new Lean source](https://github.com/leanprover/lean4/tree/470d5ce1400764999581fd26d5d72b00d990b0f4/src/Init).

Do not replace ite_true or ite_false with if_true/if_false globally. The names already existed at the older revision; their implicit Decidable parameter changed. Likewise dite_true/dite_false. Qualified Bool aliases and Nat recursion equations are opt-in source-reviewed rules, not native-confirmed port passes. A matching unqualified name is not necessarily the intended global declaration.

### Verified structural repair: Circle norm

The target Mathlib `Circle.norm_coe` is not a simp lemma. Upstream marks it simp and adds `Circle.nnnorm_coe` and `Circle.enorm_coe`. This is a library/attribute change, not a pure theorem rename.

- [Target Circle source](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Complex/Circle.lean)
- [Upstream Circle source](https://github.com/leanprover-community/mathlib4/blob/3cb72cfd416d1b5ec4b930d67648ef036a5df24f/Mathlib/Analysis/Complex/Circle.lean)
- [Native-passing Fourier proof](https://github.com/randogelist/test/actions/runs/48014665458/job/147300775249)

The porter recognizes only the exact old or first-failed proof body of OddZeta.PNT.Fourier.nnnorm_eq_of_mem_circle, at its original relative path, and replaces it with the native-passing explicit coercion proof.

### Review-only compatibility classes

- Decidable representation changes: old class inductive versus newer Bool-backed representation. Do not copy dependent recursors or reduce cases by assumed definitional equality.
- Tactic/elaborator changes: new automation, changed rwa behavior, instance inference/transparency differences. Use exact compiler diagnostics; no automatic option changes.
- Mathlib changed imports, declaration headers, simp attributes, coercion instances and argument order. The comparison mode identifies lexical candidates, not theorem equivalence.
- Numerical certificates: preserve decide +kernel; no substitution with native_decide, new axioms, sorry, admits, trustCompiler, or proof-goal changes.
- Lake/comparator: source code can be backported, but a 4.35 compiled artifact cannot be reused under 4.33. Keep the existing pinned NativeMathlib433 package and cache. No automatic manifest migration. The newer release's independent checker tooling and kernel soundness fixes are separate certification considerations; an older toolchain work pass is not equivalent to upstream comparator acceptance.

See [Lean 4.35 release notes](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/) for the release-family changes; not every final-release feature is asserted present in the exact rc3 snapshot. The exact source files above were inspected for the reviewed rules.

## Porter interface

`tools/lean-backporter.mjs` uses Node.js 18+ standard libraries only. Node availability on the operator host is not assumed or installed. The core is a conservative lexical scanner, not a complete Lean parser or elaborator. It never runs Lean, Lake, Git, a compiler, a kernel audit, network requests or scheduler polling.

Recommended dry-run from the repository root (existing checkout):

```powershell
node .\port-base\tools\lean-backporter.mjs scan .\port-base --out .\port-base-port-plan.json
```

Other commands:

- `self-test`: pure source-transform tests.
- `rules`: print exact catalog and classification.
- `scan ROOT [--source-reviewed] [--out NEW_PLAN.json]`: native-confirmed rename rules by default, opt-in source-matched ones; exact lexical token and proof-list guards. Output plan stores original and replacement text. Source is never modified.
- `stage ROOT PLAN.json NEW_DIRECTORY`: re-read and compare full original text, reproduce each approved edit, then write only changed candidate files to a previously absent directory and verify readback. Does not overwrite the project, create commits, or start a build.
- `compare OLD_SOURCE_ROOT NEW_SOURCE_ROOT [--out NEW_REPORT.json]`: inspect operator-supplied source trees (e.g. old/new Lean src or old/new Mathlib). Lists modules, import differences, first-line declaration drift and reverse deprecation candidates. Candidate discovery is review-only; a name collision is flagged. It cannot infer full namespace resolution, type equivalence, or verify checkout identity, and doesn't acquire library sources.
- `diagnose SAVED_LOG EXACT_BINDING.json [--out NEW_REPORT.json]`: parse an already-supplied native diagnostic log. Binding keys (strings): request_id, source_repo, source_commit, package_dir, target, slot, github_run_id, github_run_attempt. A matching unique terminal receipt is required. No polling, no execution, no automatic fixes from unmatched logs.

The scanner masks comments (including nested block comments), normal/raw strings and quoted identifiers, restricts ordinary auto edits to recognized rewrite-list heads in theorem/lemma/example tactic proofs, and suppresses edits in files with detected metaprogramming syntax or ambiguous name binding. This is intentionally conservative and may skip legitimate uses. Manual inspection and exact native work checks remain necessary. No proof-evidence promotion is implied by a generated plan.

## Static test evidence

- 13 pure scanner/diagnostic tests passed in the preparation runtime.
- Historical source regression checks:
  - OddZeta/PNT/Fourier.lean: 1 edits, 0 review hits, exact current-source reproduction = true; current proposed edits = 0.
  - OddZeta/Arith/Bricks.lean: 4 edits, 0 review hits, exact current-source reproduction = true; current proposed edits = 0.
  - OddZeta/Arith/DeltaAux.lean: 2 edits, 0 review hits, exact current-source reproduction = true; current proposed edits = 0.
  - OddZeta/Arith/Delta.lean: 10 edits, 0 review hits, exact current-source reproduction = true; current proposed edits = 0.
- No Lean, Lake, external kernel or operator-host CLI execution performed. CLI filesystem integration is prepared and statically reviewed, not independently exercised on the operator host.

Publication uses the existing project source and private scheduler contract. The porter does not modify the project goal, provider pin, workers, caches, upstream source files, or native evidence.
