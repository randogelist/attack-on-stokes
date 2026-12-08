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
