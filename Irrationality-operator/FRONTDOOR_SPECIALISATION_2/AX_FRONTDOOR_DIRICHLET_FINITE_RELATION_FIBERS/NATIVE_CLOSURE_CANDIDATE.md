# AX06 strict local bridge candidate

Status: PREPARED_UNCOMPILED for this exact integrated target.
Assigned worker: leaner-e-06.
Provider pin unchanged: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

Target:
  NumberTheory.FrontdoorSpecialisation2.ax06_native_from_isolated_providers
  (K : Type*) [Field K] [Algebra K ℂ] :
  AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K

Selection: use the existing complete isolated Worker02Receiver route,
not a mixture of its proof bodies with the original analytic route.
SA01 is supplied by the actual summability theorem.
SA02 is supplied by the isolated leading-digit/tail comparison proof.
SA03 is supplied by the finite-support scalar identity.
The existing AX03 output and AX04 and AX05 binders are preserved.
The original ax06_native and other provider candidates are not altered.

Support evidence is recorded separately in WORKER02_SUPPORT_EVIDENCE.json.
A support work pass is not an integrated receiver pass. The repaired donor
source and this new exact integration require matching native evidence.
No whole-FDSP2 unconditional conclusion or certification is asserted.

Work-check package: Irrationality-operator
Target: +FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.NativeMain_uncompiled:leanArts

This root imports the existing receiver and the exact conditional adapter
in its module closure. A successful scoped work check would cover both
the strict local bridge and the original conditional adapter.
The initial worker-06 subspine request remains unchanged.
No local Lean/Lake/kernel run, new research axiom or evidence promotion.

## Public facade integration

The original public ax06_native name and type are retained. The stable
facade SUB_PACKAGE_MAIN now selects the isolated donor route through
NativeMain_uncompiled and NativeProvider_uncompiled. The earlier full
analytic implementation remains in main-endpoints/LegacyNativeCandidate_uncompiled
as ax06_native_initial_candidate; its helpers can be imported explicitly.

The donor receiver work pass recorded in WORKER02_SUPPORT_EVIDENCE.json
has source revision 42413919c5e8b4e9c0cd1836b7b74b93792ac507,
worker leaner-e-02, request fdsp2-ax06-receiver-42413919-e02-r2,
run 48153683214, job 147787343682, attempt 1, exit 0.
The compiled receiver includes the exact three-sub-axiom adapter.
The new forwarding declaration is not part of that historical receipt.

Public integration target:
  +FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUB_PACKAGE_MAIN:leanArts

This is the recommended future consumer-facing check. Existing worker-06
requests retain their exact prior targets and revisions; do not infer
a public-facade pass from those pending requests. No new request is
submitted by this source-only integration batch. The central FDSP2
capstone and other AX packages are not modified.
