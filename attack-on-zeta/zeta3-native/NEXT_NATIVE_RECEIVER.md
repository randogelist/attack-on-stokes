# Next native receiver: project integer-form soundness

**Branch:** main  
**Date:** 6 December 2026  
**Status:** implemented and native-work verified at source 8323dcc38c842d13876be6f601099d4c5e0164d6  
**Batch:** a separate replacement after the current ExplicitEnvelope repair

This is the retained implementation plan. The concrete receiver adapter and
package wiring have matching native work passes; see [PROJECT_RECEIVER.md](PROJECT_RECEIVER.md).
The plan itself is not compiler evidence, and no new result is inferred here.

## 1. Complete proof boundary to replace

Replace the local rational-denominator/discreteness proof inside
`Zeta3Native.irrational_of_positive_small_integer_forms` with the project's
existing proved endpoint:

```lean
IrrationalityOperator.Intermediate.E01_integer_form_soundness
    (x : ℝ) (h : SmallIntegerForms x) : Irrational x
```

Its exact receiving interface is:

```lean
def SmallIntegerForms (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ p q : ℤ,
      0 < (q : ℝ) * x - (p : ℝ) ∧
      (q : ℝ) * x - (p : ℝ) < ε
```

The resulting selected spine is:

1. The selected AHVR arithmetic input supplies finite-denominator control.
2. The source-proved Beukers endpoints and geometric contraction produce
   arbitrarily small positive integer linear forms.
3. A literal coefficient adapter supplies the project's `SmallIntegerForms`.
4. `E01_integer_form_soundness` supplies irrationality.

This replaces a complete receiving theorem with a project endpoint. The four
Beukers obligations and the arithmetic provider remain explicit in the spine.

## 2. Exact source and dependency boundary

Historical source commit:
`6c7874a63b82270440443526f668a5d8ae8522a7` in `randogelist/attack-on-stokes`.

- [Intermediate/Edge01.lean](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/Irrationality-operator/Intermediate/Edge01.lean)
  contains the full `E01_integer_form_soundness` proof.
- [Intermediate/Core.lean](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/Irrationality-operator/Intermediate/Core.lean)
  contains `SmallIntegerForms` and shared interfaces. It imports no edge theorem.
- [Package configuration](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/Irrationality-operator/lakefile.toml)
  declares package `IrrationalityOperator` and library `Intermediate`.
- [Toolchain](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/Irrationality-operator/lean-toolchain)
  pins `leanprover/lean4:v4.33.0`.

The inspected current `Core.lean` and `Edge01.lean` texts match these historical
files. Both contain source bodies without project axioms or proof placeholders.
That static observation is separate from checking their future combined import
environment on the assigned worker.

The selected import is `Intermediate.Edge01`. Its sole project import is
`Intermediate.Core`; its remaining imports are Mathlib and Lean foundations.

## 3. Sibling-package wiring

In the next source batch, add this local requirement to
`attack-on-zeta/lakefile.toml`:

```toml
[[require]]
name = "IrrationalityOperator"
path = "../Irrationality-operator"
```

Then import the existing endpoint in
`attack-on-zeta/OddZetaConditional/Zeta3Native/IntegerForms.lean`:

```lean
import Intermediate.Edge01
```

Keep `Mathlib.Analysis.SpecificLimits.Basic`, which the existing geometric
specialization uses. The dependency path assumes the normal full repository
checkout with the two packages as siblings. A standalone package deployment
must preserve that sibling layout or use a separately prepared dependency
bundle before submission.

Use the real sibling source module so the zeta receiver depends on the existing
project theorem. Record the immutable source commit of the next candidate and
check that the imported interface still matches the source above. Any required
manifest refresh belongs to the assigned native-worker workflow; preserve the
other locked dependencies and cache locations.

## 4. Signature-preserving proof adapter

Retain the complete existing declaration statement. Replace only its proof
body with the following prepared adapter:

```lean
theorem irrational_of_positive_small_integer_forms
    (x : ℝ) (L : ℕ → ℝ)
    (hpositive : ∀ n : ℕ, 0 < L n)
    (hinteger : ∀ n : ℕ, ∃ A B : ℤ,
      L n = (A : ℝ) * x + (B : ℝ))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, L n < ε) :
    Irrational x := by
  apply IrrationalityOperator.Intermediate.E01_integer_form_soundness x
  intro ε hε
  obtain ⟨n, hn⟩ := hsmall ε hε
  obtain ⟨A, B, hAB⟩ := hinteger n
  refine ⟨-B, A, ?_⟩
  simpa only [Int.cast_neg, sub_neg_eq_add, ← hAB] using
    And.intro (hpositive n) hn
```

The bridge sets `p = -B` and `q = A`, so `q * x - p = L n` exactly. The input
requires no denominator divisibility condition, coefficient sign restriction,
or coefficient growth bound. The existing positivity and epsilon-smallness
proofs supply both inequalities.

This adapter has been inspected statically. Its elaboration is an obligation
of the next worker check. Preserve all callers, including the eventual and
cofinal geometric receivers and the three SoftA actual-zeta endpoints.

## 5. Toolchain and persistent cache

Both packages specify Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. Keep those pins fixed. The difference
in the displayed Mathlib Git URL suffix between the packages does not authorize
a dependency revision change; verify that the resolved graph contains the
intended single Mathlib revision.

Use the assigned `leaner-e-08` worker in the persistent native Debian WSL2
`Leaner` environment under `E:\WSL`. Reuse its compatible compiled imports.
Compile any missing project modules there, retain the resulting binaries and
cache on E:, and preserve existing services and caches. This plan specifies no
assistant-local Lean, Lake, kernel inspection, or hashing step.

## 6. Native work-check gates for the next batch

Use the current repository workflow and an immutable request bound to the next
source commit, package `attack-on-zeta`, target
`OddZetaConditional.Zeta3Native.NativeWorkCheck`, and worker `leaner-e-08`.
That target already imports `SoftAWorkCheck`, so one combined receiving-target
check exercises both the native receiver and the selected SoftA boundary.

Before submission, prepare these focused gate additions in `NativeWorkCheck`:

- Check that `IrrationalityOperator.Intermediate.E01_integer_form_soundness`
  and the unchanged local receiver statement elaborate in the selected
  environment.
- Include E01 and
  `Zeta3Native.irrational_of_positive_small_integer_forms` in the existing
  standard-axiom audit. Their permitted axioms remain a subset of
  `propext`, `Classical.choice`, and `Quot.sound`.
- Keep the existing cofinal-denominator and raw-AHVR receiver examples and
  axiom checks. Preserve the environment exclusions for legacy arithmetic,
  prime-counting declarations, Chebyshev, and unattached donor endpoints.
- Keep the existing `SoftAWorkCheck` requirement: the source endpoints and
  explicit implication have only standard axioms; each closed actual-zeta
  endpoint uses exactly the selected `Zeta3Native.SoftA.AHVRPNT` project axiom
  in addition to standard axioms. `sorryAx` or another project axiom must fail.

Record the request identifier, immutable source/worker/target binding, and the
worker's final exit status and diagnostics. Read the exact request result
through the authorized workflow; do not poll GitHub or CI state. An accepted
submission or queue acknowledgement establishes neither execution nor pass.
Missing or mismatched completion evidence leaves the result unknown.

The acceptance condition is a matching worker-recorded exit zero with the
receiver and SoftA checks completed. That is a native work pass; final
certification and database admission remain separate workflow stages.

## 7. Next changeset checklist

The next implementation batch consists of the sibling dependency wiring, the
`IntegerForms.lean` adapter, the focused `NativeWorkCheck` additions, and the
corresponding source/provenance record. Keep the current ExplicitEnvelope
repair in its own publication and work-check batch. This document itself
adds no proof or verification evidence.
