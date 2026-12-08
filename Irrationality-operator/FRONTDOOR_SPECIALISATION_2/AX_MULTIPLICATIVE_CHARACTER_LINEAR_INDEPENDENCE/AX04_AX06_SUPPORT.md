# AX01 cross-package support: AX04 / AX06 dependency isolation

Prepared from main at e79420dce8c0bd4e04764001d3c091ac5e9b22c4. The mathematical statements and proof bodies
are unchanged. AX04's existing three-field proposition is moved verbatim to
Contract_uncompiled.lean, and its original endpoint imports this contract.
AX04's cubic majorant imports only the frozen AX03 interface. AX06's
Receiver_uncompiled.lean imports only the AX04 contract rather than the
initial AX04 construction. This removes the dependency described in AX06's
SUBSPINE_CONTRACT.txt; its conditional public adapter no longer needs the
initial AX03/AX04 proof chain.

AX04/AX06 original declaration names and theorem types are preserved.
The original native candidates and the capstone are not changed.
The intended independent native work check is:
+FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.ConditionalMain_uncompiled:leanArts

This support work is source preparation until a matching native result.
No provider-pin change, global axiom, or evidence promotion.
