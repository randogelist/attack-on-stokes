# AX01 initial uncompiled native construction

Status: INITIAL_UNCOMPILED_CONSTRUCTION. No native work pass or final certification.

Baseline source: 6289f5077bdc1d43fd2ecfc10e1ad110c8a126da.
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

This implements the three supplications proposed in B_TIER_INDEX.md. The public
entry SUB_PACKAGE_MAIN.lean and historical Interface_uncompiled.lean are unchanged.
The generic theorem and its historical coefficient adapter names are preserved;
the main endpoint additionally exposes concrete independence and a positive-index
finite-relation witness. The FDSP2 capstone and other AX packages are unchanged.

Exact native reuse:
- Mathlib.LinearAlgebra.LinearIndependent.Basic:
  linearIndependent_monoidHom (Dedekind independence)
- Mathlib.LinearAlgebra.LinearIndependent.Defs:
  LinearIndependent.comp, linearIndependent_iff
- Mathlib.LinearAlgebra.Finsupp.LinearCombination:
  Finsupp.linearCombination_apply
- FDSP2 AX02 public SUB_PACKAGE_MAIN: dirichletCoefficient,
  AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.one/.mul/.injective/.zero.

The Mathlib proof-bearing source is vendored under
LeanCutout/NativeMathlib/MMSMFoundation/Mathlib in this project. The concrete
AX02 proposition is still an explicit input; its proof is not part of AX01.
AX03 is downstream and is not imported. There are no newly declared axioms
or proof placeholders. The new relation-witness proof is a candidate and
requires native elaboration. This source-only construction does not change
the project goal, provider pin, or evidence classification.
