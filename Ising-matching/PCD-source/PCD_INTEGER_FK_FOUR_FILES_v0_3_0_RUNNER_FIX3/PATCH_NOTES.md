# FIX3: PCTheo proof compatibility repair

## Reported native Lean 4.33.0 build

- PCInf: PASS (reported by the user).
- PCTheo: unknown identifier `abs_add` in `converges_unique`.
- PCTheo: unsolved evaluation of polynomial powers in `weightPoly_eval`.
- PCTheo: two deprecated uses of `Polynomial.eval₂_finset_sum`.

## Changes

1. `converges_unique`: unpack `abs_lt` into two-sided inequalities and use
   `linarith` to contradict a strict inequality of a number with itself.
   There is no replacement triangle-inequality name to resolve.
2. `weightPoly_eval`: unfold only the two weight definitions, explicitly
   rewrite evaluation of products, constants, powers, subtraction, one and X,
   then simplify the coefficient ring homomorphism using `map_pow` and
   `map_natCast`. This avoids the default simplifier moving a coefficient
   power into the polynomial ring before evaluation has been expanded.
3. Replace both deprecated finite-sum aliases with
   `Polynomial.eval₂_finsetSum`.

The version-pinned Mathlib v4.33.0 source was consulted:
https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.33.0/Mathlib/Algebra/Polynomial/Eval/Defs.lean
It declares `eval₂_pow` without a `[simp]` attribute and declares
`eval₂_finsetSum` as the current finite-sum theorem name.

## Scope

Exactly one of the 17 Lean files changes: `PCD/PCTheo.lean`.
All definitions, theorem statements, numerical formulas, tables and explicit
FK hypotheses are unchanged. `PCInf.lean`, all Q3 support files, `PCNumerics.lean`,
`PCIdentification.lean` and `Main.lean` are byte-identical to FIX2.

The current package's diagonal remains `radius n = resolution n = n+2`.
This compatibility patch does not change or reinterpret that schedule.

The native checker logic is unchanged. It uses the existing Lean 4.33.0 and
Mathlib cache, exits on a failed compiler invocation, and does not invoke
Lake, Python, PowerShell, WSL, or dependency downloads.

## Validation

Validation here is STATIC ONLY: exact diff, local imports, declaration headers,
Lean file hashes, no new proof escapes, CRLF batch files, and ZIP integrity.
There is no Lean executable or Mathlib binary cache in this authoring container.
Lean compilation and Windows runner execution were NOT performed here.
The user's PCInf PASS is a report for FIX2, not a complete FIX3 build result.

The theorem `pc_inf_eq_pc_theo` remains conditional on `FiniteFKFacts` and
`FKSharpnessFacts`. No inhabitant of these structures has been added.
