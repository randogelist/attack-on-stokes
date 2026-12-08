# AX06 isolated support from AX02 / worker 02

Status: PREPARED_UNCOMPILED. No native result claimed.
Reference source: e79420dce8c0bd4e04764001d3c091ac5e9b22c4.
User authorized cross-AX supplication and native compilation support using
the AX02 chat's assigned worker 02.

## SA03

supplication_05/Worker02ScalarIdentity_uncompiled.lean supplies
ax06_worker02_sa03_native : AX06_SA03_OPTION_SCALAR_IDENTITY K
with ordinary K/Field/Algebra binders only. It imports the frozen
AX06 sub-axiom contract and the pinned Finsupp scalar/Option identities,
not the upstream AX03–AX05 proof chains.

## SA01

supplication_01/Worker02SignedExpansion_uncompiled.lean supplies
ax06_worker02_sa01_of_summable. The sole mathematical premise is the
actual DirichletLSeriesSummable family, i.e. AX04.summable. No AX05
maximal-tail bound is needed to split the signed difference: subtract the
two genuinely summable code series and interchange the finite coefficient
sum, then remove the zero prefix and split the first surviving term.

The AX06 owner can consume these theorems without changing the existing
SA01 or SA03 statements. Once both donor modules have native evidence, the
existing provider can use
  ax06_worker02_sa01_of_summable h04.summable
  ax06_worker02_sa03_native K
subject to an exact integration check. SA02 (late domination) is unchanged.

Only new, uniquely named files in AX06 are added. Existing AX06 source,
AX03–AX05, shared capstone and AX02 proofs remain unchanged.

Package: Irrationality-operator
Target: +FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Worker02SupportWorkCheck_uncompiled:leanArts
Worker: leaner-e-02
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
The target checks both donor signatures and reports their dependencies.
No local Lean/Lake/kernel execution, new global research axioms,
explicit hashing or evidence promotion.
