# AX01 conditional subspine

Classification: prepared source; native work check requested separately on
leaner-e-01. No claim of compilation or final certification.

- SUBAX_01_ONE: coefficient value at 1.
- SUBAX_02_MUL: coefficient multiplication law.
- SUBAX_03_INJECTIVE: separation of primitive-character/odd-weight indices.
- SUBAX_04_ZERO: coefficient value at 0.

The four inputs are explicit propositions. The generic
AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE remains proved by the
vendored Dedekind theorem and has no external research input.
AX01_INDEPENDENCE_OF_SUBAXIOMS consumes only the first three laws.
AX01_SUBSPINE combines the established concrete independence and
positive-index witness from the four laws using the existing AX02 record.

The AX02 import is narrowed to its stable interface so that this work
check does not depend on parallel proof construction of AX02's provider.
Neither the capstone nor any other AX package is modified. No additional
global axiom, sorry, or assumed copy of the AX01 conclusion is introduced.

Package: Irrationality-operator
Target: +FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.SUB_PACKAGE_MAIN:leanArts
Foundation: Lean 4.33.0 / vendored Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
