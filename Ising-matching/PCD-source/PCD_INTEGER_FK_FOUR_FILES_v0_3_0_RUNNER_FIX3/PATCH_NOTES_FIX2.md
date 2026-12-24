# FIX2: Std.Symm / Std.Irrefl constructor repair

## Reported failure

The FIX1 build stopped at `COMPILE_PCInf=START`. Both failures were
`Tactic introN failed: There are no additional binders or let bindings ...`.
The displayed targets were `Std.Symm ...` and `Std.Irrefl ...`.

## Change

Open the single-field structure using `constructor`, then introduce the
arguments of its field. The previous proof bodies are retained verbatim.

```diff
--- FIX1/PCD/PCInf.lean
+++ FIX2/PCD/PCInf.lean
@@ -53,12 +53,14 @@
     ((IsBoundary x ∧ IsBoundary y) ∨
       ∃ e ∈ A, e.val = (x, y) ∨ e.val = (y, x))
   symm := by
+    constructor
     intro x y h
     refine ⟨Ne.symm h.1, ?_⟩
     rcases h.2 with h | ⟨e, he, hxy⟩
     · exact Or.inl ⟨h.2, h.1⟩
     · exact Or.inr ⟨e, he, hxy.symm⟩
   loopless := by
+    constructor
     intro x h
     exact h.1 rfl
 
```

The target structures are documented in the official Lean/Mathlib API:
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Basic.html#SimpleGraph
- https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#Std.Symm
- https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#Std.Irrefl

## Scope

- 17 Lean files retained; exactly one file changes, by two added lines.
- Four-module organization is unchanged.
- The original 12 Q3 supporting Lean files are byte-identical to FIX1.
- No mathematical definitions or theorem types are changed.
- Explicit finite-FK and sharpness hypotheses are neither added nor removed.
- Native Lean 4.33.0, existing Mathlib cache, and fail-fast checking are retained.
- No runtime downloads, Lake, Python, PowerShell, or WSL are invoked.

## Validation

Source diff, local import targets, file hashes and ZIP integrity were checked.
Lean compilation and Windows execution were NOT performed in this environment.
This is a source repair for the reported error, not a claim of a complete build
pass or an unconditional physical critical-threshold theorem.
