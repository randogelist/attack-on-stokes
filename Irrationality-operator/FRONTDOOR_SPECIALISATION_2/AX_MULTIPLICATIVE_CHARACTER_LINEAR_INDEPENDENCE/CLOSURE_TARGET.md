# AX01 closure target

Exact declaration: NumberTheory.FrontdoorSpecialisation2.AX01_CLOSURE
Type: LinearIndependent ℂ dirichletCoefficient

The approved target is concrete weighted Dirichlet coefficient independence,
with no unresolved sub-axioms. The closure module uses the actual AX02 proof
candidate ax02_native, and discharges the three independence inputs through
its one, mul and injective fields. The fourth input zero is separately supplied
for the AX03 readout and the positive-index relation witness.

The existing conditional public facade is unchanged. The opt-in
Closure_uncompiled module exposes AX01_CLOSURE, AX01_ZERO_CLOSURE, and
AX01_POSITIVE_RELATION_WITNESS_CLOSURE. No new axiom or proof placeholder
is introduced.

Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / vendored Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
AX02 native provider inspected at eb55ae38140842a0d4b119d0a9b429badfd91e10.
Worker assignment: leaner-e-01, scoped to AX01.
Package: Irrationality-operator
Target: +FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.Closure_uncompiled:leanArts

Current evidence: prepared source. Closure requires a matching native work
result for the exact target including its AX02 dependencies. Do not equate
conditional subspine success, source publication, or request submission with
closure. Final certification and database admission remain separate.

## Native work evidence and downstream handoff

- Exact original unconditional source: b8caa8a0c0e9c2486c0ea167b34d882057c0b573.
- Native worker: leaner-e-01 (Leaner, slot 01); run 48148610928, attempt 1, job 147769473867.
- Request: fdsp2-ax01-closure-01-b8caa8a0c0e9; terminal build exit code 0.
- Evidence: https://github.com/randogelist/test/actions/runs/48148610928/job/147769473867
- Classification: AX01_UNCONDITIONAL_FORMAL_SUBCLOSURE at that exact source revision; not final certification or database admission.

The preceding evidence supersedes the initial pending-source statement above only for the exact compiled revision. AX02 subsequently refactored its native provider in commit 4832063afad10712d17df3f38d05809f0b6e5b85. Static source inspection of the revised AX02 provider and its sub-axiom discharges found no new explicit mathematical hypotheses or proof placeholders. A new matching native work result is required for the revised import chain.

The stable unconditional downstream import is now:

```lean
import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.SUB_PACKAGE_CLOSURE
```

It exposes the existing exact declarations:
- NumberTheory.FrontdoorSpecialisation2.AX01_CLOSURE
- NumberTheory.FrontdoorSpecialisation2.AX01_ZERO_CLOSURE
- NumberTheory.FrontdoorSpecialisation2.AX01_POSITIVE_RELATION_WITNESS_CLOSURE

The conditional SUB_PACKAGE_MAIN remains unchanged. The new unconditional facade is source-prepared, not yet work-checked. No capstone or AX03 source change is implied.
