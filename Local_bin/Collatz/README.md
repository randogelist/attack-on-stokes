# Collatz reductions

These are two independent collections of Lean modules. Both use a module named
`Audit`, and their Mathlib versions differ. The Collatz conjecture remains open
in both developments.

## Valuation control and logarithmic density

[OneSidedValuation.lean](Valuation/OneSidedValuation.lean) and
[BadMassEquivalence.lean](Valuation/BadMassEquivalence.lean) prove the equivalence
of three conditions without a research assumption.

1. Averaged valuation control
2. One-sided valuation control
3. Cofinal vanishing of the logarithmic mass of bad starting values

The equivalence with the Collatz conjecture takes `MazurNaturalDensityInput`.
See [assumptions](Valuation/ASSUMPTIONS.txt) and the [formal summary](Valuation/FORMAL_SUMMARY.txt).

The [recorded run](Valuation/run-logs/RESULT.txt) passed compilation, axiom checks
and kernel replay using [Lean 4.34.0](Valuation/run-logs/VERSION.txt) with Mathlib
`5ed2965256430c3649e86755f9576b54eca72435`. The [source list](Valuation/run-logs/SOURCE_SHA256.txt)
gives the order for the 12 modules, ending in [ExtensionAudit](Valuation/ExtensionAudit.lean).

## Adaptive endpoint limits

[EndpointLimits.lean](EndpointLimits/EndpointLimits.lean) characterizes
`ProjectEndpointNull` by a joint lower limit. The comparison estimate alone
does not establish the required individual vanishing. The implication to
ordinary Collatz uses the Mazur input and this vanishing condition.
See the [formal summary](EndpointLimits/FORMAL_SUMMARY.txt).

| Revision | Recorded evidence |
|---|---|
| Included FIX3 sources, Lean 4.33.0 | [Audit](EndpointLimits/runtime_logs/Audit_build.log) reports 1,299 theorems with only the standard axioms. The [runtime logs](EndpointLimits/runtime_logs/) include 24 individual kernel replay records. No aggregate replay result is preserved for this run. |
| Earlier baseline, Lean 4.34.0 | The [earlier audit](EndpointLimits/validation/Audit_build.log) reports 1,306 theorems. Its [aggregate replay pass](EndpointLimits/validation/kernel_replay_summary.log) applies only to that baseline. |

Use the [FIX3 module order](EndpointLimits/MODULES.txt) with Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.
The [dependency record](EndpointLimits/DEPENDENCIES.txt) and
[compatibility change](EndpointLimits/CHANGES_FIX3.txt) explain the two versions.

## Layout

Each directory contains loose modules for use with its own matching Lean and
prebuilt Mathlib. Compile from that directory in the listed order with the current
directory and dependency libraries on the search path. The original host-specific
Windows launchers and cache paths are omitted.
