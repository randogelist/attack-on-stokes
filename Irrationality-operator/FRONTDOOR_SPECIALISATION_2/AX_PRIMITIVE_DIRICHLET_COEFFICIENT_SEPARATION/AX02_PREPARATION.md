# AX02 initial native-endpoint construction

Status: PREPARED_SOURCE_ONLY (B-Tier root construction).
Base: 3ebdd01ba2f245eb40dc20e9b74429445293835d; branch main.
Provider pin: 286f544daf68c3dbb0aba5f3493f105d92157d78.
Foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
Public candidate: NumberTheory.FrontdoorSpecialisation2.ax02_native.

## Native source dependencies

The exact project core is ../Endpoint_uncompiled.lean (PrimitiveDirichletCharacter,
DirichletLIndex). The frozen coefficient definition and AX02 receiver remain in
main-endpoints/Endpoint_uncompiled.lean. The following theorem-bearing sources
are in the project's selected LeanCutout/NativeMathlib/MMSMFoundation/Mathlib:

- NumberTheory/MulChar/Basic.lean: MulCharClass, MulChar.ext, MulChar.ext'.
- NumberTheory/DirichletCharacter/Basic.lean: DirichletCharacter,
  changeLevel_eq_cast_of_dvd, isPrimitive_def, conductor_changeLevel.
- Data/Nat/Basic.lean: Nat.pow_right_injective.
- Data/ZMod/Basic.lean: ZMod.natCast_self, natCast_zmod_val, cast_natCast.

These are the relevant native foundation endpoints indexed in B-Tier.txt.
The project Dirichlet GRH / AHVR packages do not supply a more direct
coefficient separation theorem and are not imported. No extra research
premise is introduced. All arithmetic proof steps are candidate Lean terms.

## Local assembly

Supplications 01–03 import the frozen interface; 04 imports 03; 05 imports
02 and 04. NativeProvider_uncompiled imports 01 and 05. SUB_PACKAGE_MAIN
exposes both the interface and provider. Existing recursive AX02 Lake glob
covers these modules. No edit to the parent capstone, any other AX package,
Lake configuration or project goal. The capstone retains its explicit AX02
parameter until shared assembly is separately changed.

No Lean/Lake/kernel execution, worker submission, CI polling, explicit
hashing, native work pass or final certification. Initial source only.
Casts, tactics, and dependent transport still need native elaboration.
