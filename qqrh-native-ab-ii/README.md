# QQRH Native II

**Lean source candidate for native verification.** This checkout uses the existing [NativeMathlib433](../LeanCutout/NativeMathlib/Mathlib433) dependency. The 854 project Lean files match the Native II archive. Only dependency paths in Lake configuration and manifests were relocated.

 The original [combined entry](qqrh-part-a/QQRH_PartA/Combined.lean), [Part B main](qqrh-part-b/QQRH_PartB/main.lean), [frozen endpoint](qqrh-part-b/CX_this.lean) and [score](qqrh-part-b/QQRH_PartB/Spine/Score.lean) are unchanged from Native I. The entry also matches the original extraction from `randogelist/attack-on-stokes` at revision `4548d32bd2f8ce716880247637b24e21cdf6623e` byte for byte.

## Endpoint

Module `QQRH_PartA.Combined` in package `qqrh-part-a`, namespace `QQRHPrimeRootArithmetic.PartA`, Lean 4.33.0.

```lean
theorem after_partB : RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis :=
  partA_score PartB.partB

theorem partAB : _root_.RiemannHypothesis :=
  after_partB cofinal_of_project_cap
```

[Part A](qqrh-part-a/QQRH_PartA/main.lean) still accepts the score witness and uses the cofinal premise alone. The entry also exposes both witnesses through `unified`. The [route review](review/ROUTE.md) distinguishes the two arguments and their common arithmetic input.

## Physical Lean lines

| Source group | Native I | Native II | Change |
|---|---:|---:|---:|
| A/B modules and CX_this | 3,361 | 3,159 | −202 |
| Prime chain | 209 | 209 | 0 |
| Wedge and height support | 793 | 787 | −6 |
| Cap and explicit formula | 4,833 | 4,651 | −182 |
| **Outside compact GRH** | **9,196** | **8,806** | **−390** |
| Compact GRH with original introductions | 113,107 | 113,107 | 0 |
| **Total with original introductions** | **122,303** | **121,913** | **−390** |
| **Total as packaged with guide** | **122,303** | **116,983** | **−5,320** |

The 390-line reduction combines shared proofs and fewer module boundaries. A further 4,930 lines of module introductions moved into the [guide](GRH/Guide/README.md). The [restoration patch](review/restore-inline.patch) reproduces the original 791 GRH files byte for byte. It was tested on a separate copy. The guide changes no mathematical declaration.

The 854 reachable project modules and 8,690 unchanged vendor modules total 9,544 Lean files and 2,472,967 physical lines. Counts include comments and blank lines. They do not measure elaborated proof size or execution time.

## Files and compatibility

- [Source inventory](MODULES.tsv) lists all modules in import order.
- [Module changes](review/PROJECT.tsv) maps Native I paths to this edition. The merged Part A projections are in [main](qqrh-part-a/QQRH_PartA/main.lean). Interval certificates are in [TermProof](qqrh-part-b/QQRH_PartB/Spine/TermProof.lean). Gaussian estimates are in [Budget](qqrh-part-b/QQRH_PartB/Spine/Budget.lean).
- [Original pins](../LeanCutout/NativeMathlib/Mathlib433/SOURCE_PINS.json), [GRH license](GRH/LICENSE), [notice](GRH/NOTICE), [attribution](GRH/ATTRIBUTION.md) and [Mellin license](qqrh-part-b/RiemannHypothesis/LICENSE) accompany the sources.

The entry retains the original inspection directives. Internal import paths changed, so external clients of specific helper modules should consult the module map. All six packages have local dependencies. The packaged source was prepared offline. A separate native result is required for this exact revision. Static checks do not establish elaboration or kernel acceptance.
