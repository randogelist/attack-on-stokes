# AX02 conditional subspine

Classification: B-Tier conditional assembly, prepared for scoped native work-check.
Worker assignment: leaner-e-02, AX02 only.
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

The five explicit local premises are:
1. AX02_SUB01_COEFFICIENT_LAWS: zero, one, complete multiplication.
2. AX02_SUB02_WEIGHT_SEPARATION: equality of coefficients yields equal weight.
3. AX02_SUB03_CHARACTER_READOUT: equality of coefficients and weight yields positive character readout.
4. AX02_SUB04_PRIMITIVE_CONDUCTOR_RECOVERY: readout yields equal primitive moduli.
5. AX02_SUB05_INDEX_RECOVERY: weight, modulus and readout identify the dependent index.

The exact root ax02_of_subaxioms proves the existing AX02 proposition. It
does not receive AX02 or its injectivity field as a premise. These are
ordinary proposition definitions and explicit theorem arguments, not
global declarations of assumptions. The final index recovery is a
separate obligation, not a proof of coefficient injectivity.

All five original native proof candidates are retained byte-for-byte.
For later contraction, supplication 04 must expose its existing
common-level/conductor argument directly from readout; supplication 05
must expose its index-recovery argument directly from weight, modulus
and readout. This narrows the dependency interfaces without changing
their intended mathematical content.

The public SUB_PACKAGE_MAIN now imports the conditional assembly and
the original interface, not NativeProvider_uncompiled. The unconditional
candidate remains directly importable at its previous module path.
The shared capstone and other AX packages are unchanged. Existing recursive
Lake registration covers all local modules.

Exact scoped native work-check:
package: Irrationality-operator
target: +FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.SubspineWorkCheck_uncompiled:leanArts
worker: leaner-e-02

A successful native work-check would establish only the conditional
subspine, not unconditional AX02, final certification, database admission,
or published binary. Source status remains uncompiled until matching evidence.
