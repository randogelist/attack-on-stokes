# SO3TransferOMA

This isolated package checks the single-file SO(3) adapter against the
[Left to Solve statement by @theopavlove](https://github.com/lefttosolve2/open-math-agents/blob/d2f40f0bc00311fbf7395cc4a6c4a5c8c6558c29/statements/wpc-langlands-functoriality.lean).
The statement is copied unchanged to the module path used by the upstream
checker. Its license and notice are included in OMAStatements.

The target `+SO3TransferOMA.main:leanArts` imports the exact r1 adapter
in `SO3TransferOMA/Adapter.lean`. It checks the result against the type of
the official declaration and prints axiom dependencies for the nonempty
witness, the expanded refutation and `OMA.disproof`. The upstream statement
itself contains a placeholder. Inspect the printed dependencies of the proofs
for any use of `sorryAx` or unexpected axioms.

The [catalogue](https://github.com/lefttosolve2/open-math-agents/blob/d2f40f0bc00311fbf7395cc4a6c4a5c8c6558c29/data/catalog.json)
points to [formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
That upstream snapshot uses Lean and Mathlib 4.33.1. This compatibility
check uses Lean 4.33.0 and Mathlib db584cd6d46c92f209a44c0f1c829460d327499d,
matching the pinned dependency graph in the sibling SO3Transfer package.
The official statement and the adapter are unchanged. Results apply only
to the toolchain and source revision actually checked.

This is a native compilation check of the formal catalogue predicate.
It does not run the site's complete submission checker, certify a proof,
or identify the abstract system with all automorphic representations.
