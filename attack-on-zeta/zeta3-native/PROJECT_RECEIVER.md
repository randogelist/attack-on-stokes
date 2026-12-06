# Project integer-form receiver for the native zeta-three proof

Branch: `main`. Target: soft A-Tier.
Current status: **native work PASS at source 8323dcc38c842d13876be6f601099d4c5e0164d6**.
Prepared from source `a04b6f559381c01a39841190a220f21ed0e850f5`.
Assigned worker: `leaner-e-08`.

## Replaced proof boundary

The existing project theorem
`IrrationalityOperator.Intermediate.E01_integer_form_soundness`
now supplies the final implication from arbitrarily small positive integer
linear forms to irrationality. Its source is imported directly from the sibling
`Irrationality-operator` package through `Intermediate.Edge01`.

The local theorem `Zeta3Native.irrational_of_positive_small_integer_forms`
keeps its complete public statement. Its proof now supplies the exact
coefficients `p = -B`, `q = A` to the project interface. Consequently
`q*x-p = A*x+B = L n`, and the existing positivity and smallness assumptions
supply the two required inequalities. The local rational-denominator argument
has been replaced by this coefficient adapter.

The generic eventual geometric receiver and all Beukers, finite-arithmetic,
AHVR, and actual-zeta theorem statements are unchanged. No new project axiom
is introduced. The three closed soft-A endpoints still select the same
`Zeta3Native.SoftA.AHVRPNT` raw-estimate input.

## Exact source and package wiring

The inspected endpoint and its interface are retained at:

- [Intermediate/Edge01.lean](https://github.com/randogelist/attack-on-stokes/blob/a04b6f559381c01a39841190a220f21ed0e850f5/Irrationality-operator/Intermediate/Edge01.lean)
- [Intermediate/Core.lean](https://github.com/randogelist/attack-on-stokes/blob/a04b6f559381c01a39841190a220f21ed0e850f5/Irrationality-operator/Intermediate/Core.lean)

Their texts match historical commit
`6c7874a63b82270440443526f668a5d8ae8522a7`. The endpoint has a complete proof
body, and the two imported project modules declare no axiom or placeholder.

`attack-on-zeta/lakefile.toml` adds the local requirement
`IrrationalityOperator` at `../Irrationality-operator`.
The committed manifest adds the corresponding path entry. Its original nine
Git dependency entries are preserved exactly. Both packages retain Lean
`4.33.0` and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
The source commit supplies the sibling package; no independent moving package
revision is selected.

The native CI controller accepts local dependencies within the full repository
checkout and requires that Lake preserve the published manifest. Compatible
compiled imports remain on the assigned E: worker. No local Lean, Lake, kernel
execution, or explicit hashing was used to prepare this source.

## Work-check obligations

Immutable requests (both passed):

| Request | Target |
| --- | --- |
| `zeta3-project-receiver-20261206-e08-r1` | `+OddZetaConditional.Zeta3Native.NativeWorkCheck:leanArts` |
| `zeta3-project-receiver-compat-20261206-e08-r1` | `+OddZetaConditional.Zeta3Native.ArithmeticCompatibilityWorkCheck:leanArts` |

Both use package `attack-on-zeta` and worker `leaner-e-08`.
`NativeWorkCheck` checks the imported E01 theorem and the unchanged local
receiver, prints their transitive axioms, and requires only `propext`,
`Classical.choice`, and `Quot.sound` for these theorems. Existing finite
arithmetic, cofinal receiver, AHVR adapter, and environment-exclusion gates
remain. The new completion marker is
`ZETA3_PROJECT_INTEGER_FORM_RECEIVER_CHECK_COMPLETE`.

The imported `SoftAWorkCheck` still requires exactly the selected project axiom
in each closed endpoint. The separate compatibility request checks the legacy
shared arithmetic imports in the same newly wired package.

Prepared source is not a native pass. Success requires matching request/source/
worker/target terminal evidence and completion of the actual theorem gates.
A native work pass remains separate from final certification and database
admission. The historical AHVR provider application is still a distinct bridge.

## Matching native results

Both requests were published at Test commit
`4904eba3c2af10a8a6985c116e7cb9c6843f484f`, run `47693557325`.
The [native job](https://github.com/randogelist/test/actions/runs/47693557325/job/146221339760)
finished with build exit 0 at `2026-12-06T19:48:22.347411+00:00`. It rebuilt
the receiver and downstream endpoint modules, printed standard-only axioms
for E01 and the local receiver, and completed every native and sole-AHVRPNT
gate. The [compatibility job](https://github.com/randogelist/test/actions/runs/47693557325/job/146221339729)
finished with build exit 0 at `2026-12-06T19:50:54.440861+00:00`.

Exact evidence: [native](evidence/zeta3-project-receiver-20261206-e08-r1.json)
and [compatibility](evidence/zeta3-project-receiver-compat-20261206-e08-r1.json).
These passes cover only the recorded source. The subsequent native-kernel
changes and independent sharp-input edges require their own work checks.
