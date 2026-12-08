# AX04 support: reuse the native AX03 inner bound

Status: PREPARED_UNCOMPILED for the new support target.
Source inspected: 97dc8bd467731b2931cdc665480925f37376d2b6.
The AX06 owner contributes an isolated alternative route. No existing AX04
proof or public declaration, AX03 file, AX06 file, or capstone is modified.

AX03 evidence register: ../AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT/AX03_CLOSURE_EVIDENCE.json.
Recorded native AX03 work pass:
  source ee64c01a0bf9ac670536b5c695eab8ed5453ac14
  request fdsp2-ax03-native-ee64c01a-e03-r3
  worker leaner-e-03, run 48156716307, job 147798101587, attempt 1, exit 0.
The compiled AX03 SUBAX03 provider imports DirichletShiftExpansion_uncompiled.
That module contains ax03_value_uniform_bound; both that module and its
CubicMajorant_uncompiled dependency were compared by direct text equality
against the recorded source revision and are identical at the inspected head.
This is source comparison, not a transfer of work-pass evidence.

New support theorem:
  ax04_ax06support_native : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY

It imports the actual verified-route AX03 inner expansion and AX04's
existing ParentDigitSummability_uncompiled module. The latter already
uses Frontdoor.variable_series_summable and ax04_term_norm_eq.
No AX03 coefficient-independence or leading-output premise is needed.
The remaining new proof is a direct summable comparison of the outer
norms with dirichletLBound times the native digit sequence.
No new research axiom or change to the original AX04 contract.

Independent target:
  +FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.AX06SupportMain_uncompiled:leanArts
Package: Irrationality-operator.
Provider pin unchanged: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

The AX04 owner may select this donor if the existing path is blocked.
Only a matching native work pass can establish the new target.
No new compilation request or assignment of another worker is made here.
No local Lean/Lake/kernel run, final certification, database admission,
or binary publication.
