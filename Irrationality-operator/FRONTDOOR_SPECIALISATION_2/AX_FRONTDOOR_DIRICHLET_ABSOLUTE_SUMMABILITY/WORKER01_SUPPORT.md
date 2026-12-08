# AX04 independent worker-01 support

Status: PREPARED_UNCOMPILED for the new integration target.

## Retained diagnostics
Worker 04 requests fdsp2-ax04-native-20261208-e04-r1 and
fdsp2-ax04-native-20261208-e04-r2 both failed before native compilation
during source checkout (git exit 128, private repository not found).
Run/job: 48153936697/147788330425 and 48155156633/147792565219.
There is no AX04 Lean diagnostic from either failure.

## Independent donor route
Worker01Native_uncompiled.lean supplies the exact existing AX04
contract via the frozen ax04_of_subaxioms assembly.

- AX04_CubicMajorant: reuse ax03_cubic_hasSum.
- AX04_InnerComparison: rewrite the actual LSeries term with
  ax03_shift_term and apply ax03_shift_term_norm_le.
- AX04_DigitNorm: reuse ax04_digitNorm_provided.

The two AX03 analytic modules were compared by direct text readback
between its verified source ee64c01a0bf9ac670536b5c695eab8ed5453ac14
and inspected source c65018e7c95ed05512a6b992ac00cd551f2b1b75;
their contents were identical. The AX03 evidence record identifies
request fdsp2-ax03-native-ee64c01a-e03-r3, worker leaner-e-03,
run 48156716307, job 147798101587, attempt 1, native exit 0.
This is reuse evidence, not a native pass for the new AX04 integration.

The new theorem ax04_worker01_native has no research-axiom arguments.
All three original AX04 fields are retained. The source imports no
AX03 leading-coefficient endpoint and no AX04 native assembly.
No existing AX04 file, AX03 proof, or global capstone is modified.

Native target:
+FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Worker01Native_uncompiled:leanArts
Package: Irrationality-operator
Worker: leaner-e-01
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
If source checkout fails again, preserve the candidate and report
the authorization obstruction. No local or hosted Lean fallback.
