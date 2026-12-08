# Tactic umbrella contraction candidate

The Windows source-only run at e412c6d251633853ac174d0298fa29f322cd3af6 reported 3709 modules and 15 assets.
Deleting the RiemannZeta project import alone would remove 550 modules, and
deleting the Mathlib.Tactic project import at all four callers would remove
489. These are graph-only counterfactuals, not safe theorem replacements.

This candidate changes only the import header of four copied modules:

- CanonicalNormalization: Lean.Elab.Tactic.NormCast, Lean.Elab.Tactic.Omega, Mathlib.Tactic.Ext, Mathlib.Tactic.Ring
- PolynomialLattice: Lean.Elab.Tactic.NormCast, Mathlib.Tactic.ByContra, Mathlib.Data.Int.Cast.Field, Mathlib.Algebra.BigOperators.Ring.Finset
- QuadraticDecay: Lean.Elab.Tactic.NormCast, Mathlib.Tactic.Linarith, Mathlib.Tactic.Ring
- SquareBudget: Lean.Elab.Tactic.NormCast, Mathlib.Tactic.Linarith, Mathlib.Tactic.NormNum, Mathlib.Tactic.Positivity

The original theorem sources are untouched. The candidate is staged only
through the existing reviewed replacement recipe
native-kernel/zeta7-replacements-tactic-narrow_uncompiled.json. The four
baseline source files were byte-matched using existing Git blob references
and the exact replacement was round-trip checked in preparation.

The narrow import choices were based on the visible tactics and relevant
arithmetic interfaces. They are conservative candidates: implicit typeclass,
simp, notation, and lemma availability may require further narrow imports.
No Lean execution is authorized by this source update. The selected worker
must later check the full SelfContainedZeta7 target, not merely one caller.

The corresponding graph delta is native-kernel/zeta7-tactic-delta_uncompiled.json.
A hypothetical delta can be evaluated against the already harvested graph
without fetching or compiling. Only a source-matching complete native build
can establish the candidate's actual elaboration; no evidence or RE input
is promoted by an import contraction.
