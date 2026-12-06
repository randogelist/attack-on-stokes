# Retained Beukers proof source

Upstream repository: https://github.com/ahhwuhu/zeta_3_irrational

Exact source revision: `e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1`.

Original authors: Junqi Liu and Jujian Zhang.

License: Apache License 2.0; the original license text is included as `LICENSE`.
Original attribution comments are retained. The source files in this directory
are modified ports, isolated in namespace `Zeta3Beukers` for the native package.

Foundation: Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.

## Changes from the preserved source

- Imports point to the new module locations and to the corresponding pinned
  Mathlib modules. Tactic imports are explicit.
- Derivative and differentiability calls use the current function-form APIs.
  Infinite-sum and finite-interval identities use their pinned namespaces.
  Measurable-coordinate witnesses and pointwise integral congruences follow
  the current interfaces. The affine integral substitution is written directly.
  Signed multiplication comparisons retain their explicit positivity proofs.
  These compatibility edits preserve the retained theorem statements.
- `Basic.lean` retains the source through `JJ_upper`. The subsequent
  prime-counting/PNT and irrationality tail is omitted and supplied by the
  already checked native AHVR/LCM/integer-form spine.
- `Denominator.lean` retains the finite interface from `d.lean`, using the
  existing natural-number GCD instances. Its square and cube identities follow
  from a short general finite LCM-power proof. Prime-factor-product and
  prime-counting growth arguments outside this interface are omitted.
- No source endpoint is replaced by an axiom or placeholder proof.

The source port is prepared for the assigned native worker. Its compilation
and transitive axiom check are recorded separately from the historical
upstream proof and from the previously passed conditional native assembly.
