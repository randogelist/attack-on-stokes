# Brandt / KG49 / KGRH / OZI — odd-zeta research package

**Branch:** `main`
**Canonical parent:** `attack-on-zeta/ODD_ZETA_SERIOUS_CANDIDATE/`
**Scope:** finite Gross/Brandt geometry, KINGS inverse phase jets, KGRH seed-frequency phase completion, and the OZI second-order receiver.

## Files

- `ARITHMETIC_RESULTS.txt` — arithmetic-only extraction: exact modular certificate, Brandt lattice and Gram bounds, KG49/KG50 identities, denominator contradictions, and explicitly conditional KGRH consequences.

- `ODD_ZETA_FOURIER_OZI_KGRH_AX_WX_CX_BX_B_TIER_v1.29.txt` — consolidated B-Tier dossier, including the earlier v1.27 body and the current Brandt/KG49 continuation.
- `HANDOUT.txt` — concise mathematical handout.
- `PREINDEX_DELTA.txt` — endpoint names, dependencies, and proof-status classification.

## Principal exact identity

For `P=Z_k+Z_j` and `Q_j(p)=p^(3j-1)(p-1)`,

    exp(2*pi*iQ_j(p)P) exp(-2*pi*iQ_j(p)Z_j)
      = exp(2*pi*iQ_j(p)Z_k).

The fixed Hecke-generated Gross embedding `J:C^2 -> H_B` has positive Gram determinant, and the minimal phase frame `(chi_P,1),(chi_j,1)` gives the exact Brandt exterior-square Gram identity recorded in the dossier.

## Status

- Paper-level BX children: 54 (TG05: 4; OS18: 50).
- Active top-level leaf WX endpoints: 9.
- Native Lean passes for this continuation: 0.
- A-Tierability ready: no.
- Final certification: not claimed.

The finite algebraic identities do not by themselves prove cofinal analytic noncollapse, the PLUS-side KGRH receiver, the aggregate transfer, or the exact OZI H_2 source identification. The optional KGRH phase-pair transversality input is explicitly target-strength and is not silently assumed.

The existing [KGRH A-Tier handoff](../KGRH-A-TIER-HANDOFF.txt) remains a separate conditional route. This folder does not overwrite or relabel that package.
