# CofinalCertificates

Source preparation for the arithmetic project on main, 20 December 2026.
The archive contains a project overlay and an inventory. It has no compiled objects.
The draft has received static inspection only. No native run has been requested.

## Placement

The project is `OZDI_asym` in `randogelist/attack-on-stokes` at
`d646af635d9b9f3d9dd6cdc245e7223df63d7198`.
The Lean toolchain and Mathlib version are 4.33.0.
The new root is
`OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.main`.
The first directory named `OZDI_asym` is the project directory.
The second is the source namespace.

The project import is the existing arithmetic `PrimeHeatPrincipalBridge.main`.
Its earlier native work result at `ded912fa5422b91f804fda7649ba263e8c31d985`
covers that earlier source only. The AHVRPNT cutout remains in its own project.
No change to Lake configuration, existing theorems, workers or frozen URH is included.

## Claims to test

| Declaration | Scope of the draft |
| --- | --- |
| `PRINCIPAL_BASE_ENERGY` | Exact squared coefficient norm, log(2π) − γ, with no mathematical input |
| `PRINCIPAL_CERTIFICATE_AT_IFF` | At each K, the certificate is equivalent to D < 1/(K+1) |
| `PRINCIPAL_TWO_TERM_BOUND` | D < 3064/15625 via the polynomial (4+z)/5 |
| `PRINCIPAL_CERTIFICATES_THROUGH_FOUR` | Existence of certificates for K from 0 through 4 |
| `PRINCIPAL_COFINAL_IFF_ZERO` | All orders are equivalent to D = 0 |
| `PRINCIPAL_COFINAL_IFF_PREFIXES` | All orders are equivalent to SmallPrefixes |
| `PRINCIPAL_WINDOW` | Exact signed pair expansion and Hₖ ≤ 1/4 − 1/(4k) for k ≥ 2 |
| `PRINCIPAL_SPARSE_IFF` | Equivalence of the signed arithmetic estimate and the scaled energy estimate |
| `PRINCIPAL_RIGHT_OF_SPARSE` | Requires WindowLower and SparseBound |
| `PRINCIPAL_COFINAL_OF_SPARSE` | Requires WindowLower, DefectSplit and SparseBound |
| `PRINCIPAL_COFINAL_OF_BOUNDED` | Requires the average estimate for separated sequences and an unbounded set of scales with a fixed upper bound on the signed sum |

## Proof structure

1. Monomial and PolyMellin sum the geometric kernel. UnitInterval and FloorMellin integrate the reciprocal fractional part. Profile identifies the real disk values through the Euler series.
2. Approximation constructs polynomial approximants. Completion passes to coefficient space. MellinLimit and Identification use real radii accumulating at zero to identify every coefficient. Base joins the two limits and applies Threshold.
3. FirstJet uses the regularized zeta function at one. TrialFour controls each residual prefix, and Constants supplies the strict rational margin. The proof gives existence through order four, without specifying the successful Taylor cutoff.
4. Divisor, Coordinates, Endpoint and Recurrence give the finite arithmetic array. Cell and Window integrate the affine interpolants in the reciprocal variable and retain both orientations of every pair.
5. Sparse, Detection and Height give the conditional finite-height route. Average and Separated implement the alternative construction. Choosing m = j = 4(K+1) suffices for the height cost. The arithmetic scale k remains existential.

## Evidence and gaps

The active register is `AHVRPNT_RADIAL_HEAT_EQUIVALENCE_B-TIER.txt`, §§48–55.
The open arithmetic assertion is `SparseBound`, equation (112). The global
estimate is RH-strength on the paper route. The Mellin lower bound
`WindowLower` and the zero contribution estimate `DefectSplit` still need
Lean proofs. The averaging route has separate analytic data and an arithmetic
growth assumption. No result here asserts unconditional cofinality or RH.

The K ≤ 6 receiver `six_of_enclosures` takes three explicit numerical enclosures.
The K ≤ 42 receiver takes a defect bound and the base energy. The existing
integer interval check is separate from Lean. No numerical file is imported.

The inventory lists the 26 Lean modules, all project and Mathlib imports,
and 41 requested axiom reports. These queries are for a future native check.
The local inspection checked file paths, import reachability and acyclicity,
declaration names, delimiters and the absence of proof placeholders.
