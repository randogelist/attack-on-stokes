# Historical Lean packages

Batch 70 adds 314 Lean files in 10 versioned package directories. Each folder preserves the source, import layout and supporting files from its original archive. File counts include audits and package configuration.

| Package | Lean files | All files | Historical evidence |
|---|---:|---:|---|
| [Modified NSE](Library/Modified-NSE-4330-v2.25/) | 121 | 125 | Historical Windows cached build of ModifiedNSE and ModifiedNSEChecks reported |
| [Leray–Hopf / GP / BKQR / M7 / Serrin](Library/NSE_LH_GP_BKQR_M7_SERRIN_LEAN_v0_1_0/) | 12 | 28 | Archived Linux build log and declaration audit in ZIP. 11 custom modules and 508 declarations in validation record |
| [Critical energy and Serrin bound](Library/C_INF_SIGMA_ZERO_SMALL_ENERGY_SERRIN_433_v0_1_1_PROOF_FIX1/) | 4 | 10 | Matching historical Windows Fix1 transcript reported. 44 declarations audited |
| [Critical BMO hull](Library/FRONTIER_HULL_CRITICAL_BMO_SCOPE_433_CMD_ONE_PACKAGE/) | 14 | 26 | Historical Windows one-package pass with nine standard-only declaration audits |
| [Coordinate-plane N02](Library/NSE_NOH_N02_A_TIER_CANDIDATE_v0_1_1_FASTCACHE/) | 3 | 7 | Mixed revision. v0.1.0 FIX1 had a reported 19-declaration Windows pass. Its N02 source is byte-identical in v0.1.1. Twelve added split declarations lack a matching pass |
| [Whole-space helical Gram and energy](Library/FRONTIER_A_ENERGY_SLICING_SQUARE_2REPAIR_RC1_CANDIDATE/) | 132 | 156 | Later source-matched historical cached pass reported for 457 named declaration audits |
| [Zero datum and small-class contracts](Library/C_INF_SIGMA_ZERO_SMALL_433_v0_2_1_ZERO_FIX1/) | 17 | 36 | External Windows build and 132 standard-only theorem audits reported |
| [Initial-time shear analyticity](Library/ANALYTIC_FEFFERMAN_B_433_UPGRADE_V0_1_2_CACHED_FIX2/) | 3 | 6 | Historical Windows cached upgrade pass and six standard-only declaration audits reported |
| [Finite cosine shear source](Library/FINITE_FOURIER_SHEAR_GLOBAL_REGULARITY_433_v0_1_4_CMD_ONLY_FIX4_construction/) | 3 | 6 | Candidate. No matching FIX4 pass located |
| [Critical Fourier carrier hierarchy](Library/H12_SIGMA_HIERARCHY_INSTANTIATION_LEAN_v0_2_1_FIX1/) | 5 | 9 | Candidate. No matching pass located for the FIX1 hierarchy root |

The Frontier A launcher reads the original `payload.zip`. Its 137 files also appear individually in that same folder with identical bytes.

The whole-space helical Gram and energy package targets Lean 4.34.0-rc1. The other nine packages target Lean 4.33.0. Batch 71 verified transitive project imports for all 314 archived Lean files at their recorded or selected source foundations. [Ten import graphs and their exact foundation pins](BATCH_71_IMPORT_CLOSURE.json). Fresh Netcup verification remains separate.

[Package provenance and member paths](HISTORICAL_PACKAGES.json) · [Current extraction totals](CURRENT_EXTRACTION.md)
