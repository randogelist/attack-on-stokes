# Explicit input register — Frontier Collatz 2026

Status: prepared source, conditional investigation; no native compilation, audit,
database admission or binary publication. No new global axiom is declared.

## Existing project inputs

All Stokes references are read at
[0cbd99e92a727487aaa12a6fe74398988e1594b9](https://github.com/randogelist/attack-on-stokes/tree/0cbd99e92a727487aaa12a6fe74398988e1594b9).

| ID | Input | Evidence / obligation |
|---|---|---|
| A01 | `LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional` | Exact existing axiom, reused by typed alias. Critical-line zero reconstruction only. |
| A02 | `A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT`, `A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT` | Existing principal endpoint hypotheses, not full all-character AHVR. |
| A03 | `A_TIERABLE_DIRICHLET_GRH_IDENTITY_ENDPOINT` | Identity atlas, not an inhabitant of RH or GRH. |
| A04 | Historical full `ArithmeticHilbertVectorResolvent` | Historical AHVR implies textbook GRH (and RH), but the historical type is not yet wired into this package. The sharp reconstruction limit alone is insufficient. |
| A05 | `PrefixInput` | Local typed statements of the existing parity/affine identities and two iterate bounds; proof transport outstanding. |

A01–A03: [AHVRPNTSharpCutoffClosure.lean](https://github.com/randogelist/attack-on-stokes/blob/0cbd99e92a727487aaa12a6fe74398988e1594b9/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean),
[ATierableAxiomEndpoints.lean](https://github.com/randogelist/attack-on-stokes/blob/0cbd99e92a727487aaa12a6fe74398988e1594b9/langlands-assembly/LanglandsAssembly/ATierableAxiomEndpoints.lean).

A04: [AHVRPNT.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPNT.lean),
[AHVRPrimeTruncatedImport.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTruncatedImport.lean),
[AHVRPrimeExplicitFormula.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeExplicitFormula.lean).
The historical theorem has an explicit full AHVR premise.

A05: project-uploaded `COLLATZ_HEAVY_PREFIX_COUNT_LEAN_v0_5_0`,
`AffinePrefix.lean:CollatzResidualDyadic.shortcut_affine_prefix`,
`ParityBinomial.lean:CollatzResidualDyadic.oddCount_modEq`,
`HeavyPrefixCount.lean:CollatzResidualDyadic.weighted_oddCount_sum`.
Source inspected; no matching native receipt established for this local transfer.
The proposed 10-step tail uses that same all-depth weighted moment, not a
claim that the source's specialized 8-step heavy carrier already proves it.

## Frontier research — arXiv 2026 only

F01: A. Petojević and S. Tamura,
[Coalescence of orbits, natural density of invariant sets and primes for
Collatz-type maps](https://arxiv.org/abs/2611.39424v1), 29 November 2026.
The abstract states the uniform balanced-coalescence bound with square-root
dependence on (1 + log(2 + |d|))/(t + 1), including the standard shortcut map.
Section 12 also reports prime transfer. The local input `Coalescence2026`
records the exact dyadic-residue realization and the upper estimate; the
full specialization is a literature input, not a verified native theorem.
The full paper was not independently audited.

Nashida, Bondurant-David and Mazur are not used in the active target; no
unverified Zenodo publication is counted as arXiv 2026 frontier evidence.
No Mazur or universal-Collatz premise is needed.

## Supporting classical arithmetic

| ID | Local type | Status |
|---|---|---|
| A06 | `PrimeResidueUpper` | Brun–Titchmarsh adapter, including p=2 |
| A07 | `PrimeCountLower` | Classical prime count normalization |
| A08 | `SelbergFromRH` | RH to exact discrete short-interval second moment |
| A09 | `ChebyshevFromRH` | RH to theta error, prime/prime-power correction |
| A10 | `FiniteReindexing` | Exact elementary finite sum identities, elimination pending |
| A11 | `DynamicsAdapter` | Derive actual-minimum disagreement from F01, A05–A07 |
| A12 | `ArithmeticAdapter` | Derive pure-arithmetic window L1 from A07–A09 |
| A13 | `ExistingEndpoints.SharpReconstructionToRH` | OPEN; not consumed by current conditional theorem |

The source alias for A01 does not establish A13. The receiving theorem takes
the actual Mathlib `RiemannHypothesis` explicitly. The historical full AHVR
route may replace that hypothesis only after its exact bridge is connected.
No assumption asserts the target distribution comparison itself.
