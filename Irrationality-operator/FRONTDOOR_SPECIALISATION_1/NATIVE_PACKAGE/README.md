# FDSP1 canonical native package

Root theorem: [Main_uncompiled.lean](../Main_uncompiled.lean).

Public mandatory entrypoint: [SUB_PACKAGE_MAIN.lean](SUB_PACKAGE_MAIN.lean).
The narrow direct conditional receiver remains
[ConditionalMain_uncompiled.lean](../ConditionalMain_uncompiled.lean).

The shared core is `Core_uncompiled.lean`. The named WX node files preserve
the exact dependent contracts. Each local bridge folder exposes
`SUB_PACKAGE_MAIN.lean` and contains the existing numbered proof modules.
No unresolved provider is replaced by a placeholder theorem or new axiom.

| Node | Outgoing bridge | Status |
|---|---|---|
| [WX01 — WX_PADIC_RESIDUE_MAP](WX_PADIC_RESIDUE_MAP_uncompiled.lean) | [BRIDGE_WX01_WX02](BRIDGE_WX01_WX02/SUB_PACKAGE_MAIN.lean) | Selected residue construction and rank/kernel readouts prepared; broader source alignment separate. |
| [WX02 — WX_KREIN_PADIC_INTERSECTION](WX_KREIN_PADIC_INTERSECTION_uncompiled.lean) | [BRIDGE_WX02_WX03](BRIDGE_WX02_WX03/SUB_PACKAGE_MAIN.lean) | Rank-nullity bridge prepared; actual WX02 positivity and inhabitant remain open. |
| [WX03 — WX_FIXED_PRIME_SCALING](WX_FIXED_PRIME_SCALING_uncompiled.lean) | [BRIDGE_WX03_WX04](BRIDGE_WX03_WX04/SUB_PACKAGE_MAIN.lean) | Both fixed-prime scaling constructors and rank readouts prepared, conditional on WX02. |
| [WX04 — WX_PRIME_LOCAL_SPECTRAL_LIMIT](WX_PRIME_LOCAL_SPECTRAL_LIMIT_uncompiled.lean) | [BRIDGE_WX04_WX05](BRIDGE_WX04_WX05/SUB_PACKAGE_MAIN.lean) | Finite normalization identities prepared; actual real spectral positivity and prime-sensitive spread open. |
| [WX05 — WX_PRIME_COVARIANCE_MOMENT_RANK](WX_PRIME_COVARIANCE_MOMENT_RANK_uncompiled.lean) | [BRIDGE_WX05_WX06](BRIDGE_WX05_WX06/SUB_PACKAGE_MAIN.lean) | Pointwise late-moment selection prepared; actual covariance independence and fixed-block uniformization open. |
| [WX06 — WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE](WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE_uncompiled.lean) | [BRIDGE_WX06_WX07](BRIDGE_WX06_WX07/SUB_PACKAGE_MAIN.lean) | Conditional receiver and grid lemmas prepared; two local provider proofs remain. |
| [WX07 — WX_FUNCTION_SPECIALISATION](WX_FUNCTION_SPECIALISATION_uncompiled.lean) | [BRIDGE_WX07_WX08](BRIDGE_WX07_WX08/SUB_PACKAGE_MAIN.lean) | Existing scalar-to-function receiver prepared; WX07 specialization provider and independent WX08 null transfer not yet implemented. |
| [WX08 — WX_FRONTDOOR_HAUSDORFF_TRANSFER](WX_FRONTDOOR_HAUSDORFF_TRANSFER_uncompiled.lean) | Final target receiver | Critical Hausdorff null-transfer contract; B-Tier derivation recorded, Lean producer pending. |

Optional: [WX09](WX_AX_PRIME_FAMILY_IDENTIFICATION_uncompiled.lean) and
[BRIDGE_WX08_WX09](BRIDGE_WX08_WX09/SUB_PACKAGE_MAIN.lean) are exposed only
through [OPTIONAL_SUB_PACKAGE_MAIN.lean](OPTIONAL_SUB_PACKAGE_MAIN.lean).
The optional receiver depends on the mandatory target and the pre-existing
Langlands endpoint types. It is not imported or registered by the mandatory
native package.

The machine-readable layout is [SPINE.json](SPINE.json). The previous
WX directories retain their B-Tier TXT documents and compatibility imports,
including their individual `SUB_PACKAGE_MAIN.lean` facades. They are not
duplicate proof implementations. Older documentation refers to historical
paths, which continue to resolve as compatibility modules.

A bridge name indicates position in the organized spine, not a theorem that
the preceding node alone implies the next node. In particular WX08 is an
independent geometric transfer, and WX09 is optional. The mandatory main
receiver still has the same typed WX premises. The new aggregate intentionally
imports the prepared bridge modules; the narrow conditional receiver remains
available separately. All source is uncompiled and no evidence is promoted.
