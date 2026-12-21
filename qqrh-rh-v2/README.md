# QQRH · Second reduction of the RH endpoint

This snapshot records static source checks. Native work results must be matched to the exact source commit and request.

The [entry module](qqrh-part-a/QQRH_PartA/Combined.lean) is still `QQRH_PartA.Combined`. Its single public theorem retains the exact declaration

```lean
theorem partAB : _root_.RiemannHypothesis := by
```

The namespace is `QQRHPrimeRootArithmetic.PartA`. The [definition of RH](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/LSeries/RiemannZeta.lean) and all vendored Lean files are unchanged. The source baseline for this pass is the 113,244-line first prelean package derived from revision `4548d32bd2f8ce716880247637b24e21cdf6623e`.

## What the smaller proof does

1. Given a zero with real part σ > 1/2, choose any ε strictly between zero and the smaller of 1/100 and (σ − 1/2)/8. This yields 0 < ε/6, ε < 1/100 and 1/2 < 8ε + 1/2 < σ without an auxiliary scale.
2. Apply the one-sided criterion at modulus 18480. The residue 9239 is its own inverse. For each prime d in that class, d + 1 is 9240 modulo 18480 and 2(d + 1) is zero modulo 18480. The corresponding parameters supply the one-sided bound. The principal character transfers the proposed zeta zero into the excluded half-plane.
3. For the reverse inequality, split the zero of the quotient into a zero of completed zeta or a zero of the gamma factor. The completed functional equation reflects the first case to 1 − s. The second case forces s = 0 or a negative even integer, excluded by ζ(0) = −1/2 and the theorem premise.

The arithmetic still comes from Compact GRH. The reduction does not supply an independent prime-root derivation or a new estimate. The two arithmetic lemma bodies were retained verbatim and made private. Merging their module lets the endpoint package depend directly on GRH, leaving three local Lake packages including NativeMathlib433.

## Measured project lines

| Stage | Files | Physical lines | Change in this step |
|---|---:|---:|---:|
| Previous prelean package | 793 | 113,244 | — |
| Rewrite the endpoint only | 793 | 113,221 | −23 |
| Incorporate the arithmetic module | 792 | 113,216 | −5 |
| Reduce blank separators | 792 | 99,046 | −14,170 |

The first two changes shorten the combined endpoint and arithmetic source from 137 to 109 lines. The remaining saving is formatting. Of the 791 Compact GRH files, 780 lose 14,950 blank lines in total and each gains one modification notice. The remaining 11 match their originals. Every nonblank line from the Compact GRH sources is preserved, including all declaration documentation and the original indentation. Nonblank lines across the project rise from 95,455 to 96,210, including the 780 new notices. No reduction in kernel work or compilation time is inferred.

Counts exclude 8,690 pinned vendor modules containing 2,355,984 lines. The source closure contains 9,482 Lean files. The repository supplies NativeMathlib433 from its existing LeanCutout directory. Only the dependency paths in the two manifests and the GRH package configuration change for this layout. Physical lines include comments and empty lines. The original source snapshot contained 147,372 project lines and remains unchanged.

## Review and reproducibility

- [The endpoint-only patch](review/endpoint-only.patch) isolates the 72-to-49-line change against the previous prelean package. It keeps the old arithmetic import. This patch is a separate comparison against the previous version, not a second step for this archive.
- [The change list](SOURCE-CHANGES.tsv) accounts for each of the 793 prior modules, including the one merged into the entry.
- [The spacing map](review/spacing.json) lists the added first line and the original one-based positions of deleted empty lines by module. Removing that notice and reinserting empty lines at those positions in ascending order reconstructed all 780 originals byte for byte.
- [The project import graph](project-imports.json) records 792 modules and 1,396 import edges. A static traversal reached every bundled module without missing imports or cycles. This is a source inventory only.

The package directory from the repository root is `qqrh-rh-v2/qqrh-part-a`, the target is `+QQRH_PartA.Combined:leanArts`, and the pinned toolchain is Lean 4.33.0. The entry ends with type and axiom inspection directives for a future check. No compiled artifacts are included.

The bundled Compact GRH sources retain their original LICENSE, NOTICE and ATTRIBUTION.md in the compact-4330 project directory.
