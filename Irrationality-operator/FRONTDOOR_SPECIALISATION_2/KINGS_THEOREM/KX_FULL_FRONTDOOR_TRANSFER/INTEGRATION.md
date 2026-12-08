# KX07 upstream integration

The KX07 local parent and receiver passed at source b91ca456c4fc386709cad4af0116d638a3a625af; see WORK_PASS.json. That receipt does not establish this new integrated endpoint.

This additive receiver uses exact existing upstream source declarations:

| Node | Source declaration |
| --- | --- |
| KX01 | kx01_native |
| KX02 | kx02_native |
| KX03 | kx03_endpoint_of_bridge (explicit KX03IsolationBridge input) |
| KX04 | kx04_native |
| KX05 | kx05_endpoint_of_fibers |
| KX06 | kx06_native_candidate |
| KX07 | kx07_native_of_upstream |

Read source signatures at a4340a795dd944cc5d346a2db091ac9bfad7126e. The integration does not assert independent native pass evidence for the upstream candidate providers. If a dependency fails, retain the native diagnostics and defer the repair to the responsible KX worker. No sibling files or shared root are changed.

The staged receivers permit separate checks of fibers plus trdeg, isolation plus trdeg, and the final one-bridge candidate. The original local capstone stays independent of these additional imports.

Final candidate: `kx07_from_isolation_bridge K hBridge : KINGS_THEOREM_TARGET K`.

Exact integration work target: `+FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.INTEGRATED_SUB_PACKAGE_MAIN:leanArts`.

Status: PREPARED_UNCOMPILED. No unconditional KINGS theorem, imported-axiom certification, database admission or binary publication claimed.
