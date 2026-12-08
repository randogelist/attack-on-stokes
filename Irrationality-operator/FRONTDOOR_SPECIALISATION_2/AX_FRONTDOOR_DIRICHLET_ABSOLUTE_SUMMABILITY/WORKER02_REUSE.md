# AX04 independent reuse route (worker 02)

Status: FIRST_ATTEMPT_FAILED; definitional adapter repaired, native retry pending.
Scope: support the assigned AX04 branch without replacing its source.

## Existing proof supply

AX03 native closure evidence is registered in ../AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT/AX03_CLOSURE_EVIDENCE.json.
Its exact source revision is ee64c01a0bf9ac670536b5c695eab8ed5453ac14, worker 03, run 48156716307, job 147798101587.
The two AX03 source modules below were compared byte-for-byte against
that revision and are unchanged at reference source c65018e7c95ed05512a6b992ac00cd551f2b1b75:

- supplication_02/CubicMajorant_uncompiled.lean:
  ax03_cubic_hasSum, ax03Cubic.
- supplication_03/DirichletShiftExpansion_uncompiled.lean:
  ax03_shift_term, ax03_shift_term_norm_le.

The donor imports the second module, which imports the first. It does
not need AX03's main theorem or its coefficient-independence input.

## Exact AX04 contraction

ax04_worker02_cubic_native : AX04_CubicMajorant
  obtains the exact HasSum statement from ax03_cubic_hasSum.

ax04_worker02_inner_native : AX04_InnerComparison
  rewrites the actual shifted LSeries.term using ax03_shift_term and
  applies ax03_shift_term_norm_le.

ax04_worker02_digit_native : AX04_DigitNorm
  unfolds the existing digit multiplier and applies native norm identities.

ax04_worker02_native : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY
  applies ax04_of_subaxioms to the three theorem-backed discharges.

The final receiver uses the existing parent FRONTDOOR digit convergence
through AX04's conditional subspine. No AX04 owner proof candidate is
imported, no research premise is added, and no new global axiom is declared.

## Work-check and handoff

Package: Irrationality-operator
Target: +FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Worker02Reuse_uncompiled:leanArts
Worker: leaner-e-02
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

The module reports the dependencies of all three discharges and the exact
receiver. On matching native success the AX04 owner can import this donor
and use ax04_worker02_native to supply the frozen receiver. The public
facade and other AX packages remain unchanged. No final certification,
database admission, local Lean/Lake/kernel execution, or explicit hashing.

## First native attempt and repair

Request fdsp2-ax04-reuse-b3510a54-e02-r1, source b3510a54af58f46156c71d974440300c134b61ec,
worker leaner-e-02, run 48157920968 / job 147802397833 / attempt 1,
exit 1 at 2026-12-08T20:49:42.212304+00:00. Source checkout succeeded.
The sole Lean error was line 17: simp did not unfold the unapplied
ax03Cubic function inside HasSum. The cubic adapter now explicitly
changes the goal to HasSum ax03Cubic dirichletLBound and supplies the
already proved theorem. The inner and digit adapters reported only
propext, Classical.choice, Quot.sound in the failed build. This is
useful diagnostic evidence, not a successful receiver work-check.
The first cubic and receiver dependency reports included recovery
sorryAx due to the elaboration error; no such evidence is accepted.
The source repair changes no theorem statement or imports.
