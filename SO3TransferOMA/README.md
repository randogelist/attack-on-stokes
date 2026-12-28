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
Lean is pinned to 4.33.1. Its dependency graph is reproduced in the lock,
including Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The sibling SO3Transfer project retains its separate Lean 4.33.0 pin.

This is a native compilation check of the formal catalogue predicate.
It does not run the site's complete submission checker, certify a proof,
or identify the abstract system with all automorphic representations.
