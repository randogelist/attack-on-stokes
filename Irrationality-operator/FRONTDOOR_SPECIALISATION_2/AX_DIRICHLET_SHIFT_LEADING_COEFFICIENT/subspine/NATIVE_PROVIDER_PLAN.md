# AX03 native provider preparation

Status: PREPARED_UNCOMPILED. The conditional request
fdsp2-ax03-subspine-4ecf1008-e03 is unchanged.

Target: AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT_native of type
AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT. Each numbered supplication
supplies one exact AX03_SUBAX_0X via SubAxiomProvider_uncompiled.lean.
01, 02, 03 and 05 reuse their original proof candidates.
04 proves its implication using the explicit SUBAX02 and SUBAX03
contracts, without importing their implementations. Thus 01, 02,
04 and 05 can be checked independently; 03 needs the cubic majorant.
The main endpoint assembles these five theorem providers through the
unchanged conditional theorem. Future native work-check target:
+FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.subspine.NativeEndpoint_uncompiled:leanArts

Existing conditional source, direct proof candidates, public facade,
other packages and frozen theorem types are preserved. No additional
compiler request, native verification, unconditional closure or final
certification is asserted. The native-named declarations are candidates.
