# URH project attachment

This [Lean target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProjectAttachment/main.lean) connects [W18](URH_Selected_Realization.md) to [RHOnlyResults](../The_end_of_rh/TheEndOfRH/RHOnly.lean). It is a conditional source submission. The [earlier Runner 3 pass](https://github.com/randogelist/test/actions/runs/50572568457/job/156047706666) covers W18 only. The new target has its own request and axiom reports.

## Where each input enters

| Project input | Source of the corresponding term | What remains to supply |
|---|---|---|
| RHAX00 | The existing selected family data | Arithmetic identification of the represented families |
| RHAX01 | W18 `hecke r` | Selected completions and a lift for every Hecke label |
| RHAX02 | W18 `dedekind_exact` | A row with exact positive ideal counts for each represented field |
| RHAX03 | `continuation_of_exact` and `all_iff` | Such a row for **every** number field, including fields without any prior continuation witness |
| RHAX04 | `project_axioms` uses the existing axiom. `tree_native` uses `WX03.mixedProduct` | A mixed product supply for the selected finite Hecke family on the explicit route |
| RHAX05 | `project_axioms` uses the existing axiom. `brauerOfGerms` constructs the record on the explicit route | Punctured-germ Brauer factorizations and equality of native and represented signed orders |
| RHAX06 | `WX03.Cyclotomic.supply` at the exact project type | No additional product hypothesis |
| RE_DEDEKIND_RH | `all_fields_of_lifts` derives the same statement as a conclusion | One matching lift with a Grand test per field |

The table describes term dependencies. The legacy axioms and the research root are not modified. The new source declares no axiom. The printed dependencies must be read alongside the explicit theorem arguments.

## Why the quantifier changes

For a fixed field let the standard Hecke row agree with its ideal counts at all positive indices. The right-hand scaled limit is the principal-class main term, which is nonzero. The row is holomorphic away from a single candidate point on the line of real part one. If that point differed from one, continuity at one and the boundary cancellation lemma with constant multiplier one would force the main term to vanish. Consequently the exceptional point is one. Equality of absolutely convergent series on the right now gives a Dedekind continuation.

For the same lifts the result is exact.

```lean
AllIdealRows r ↔ IdealRows r ∧ AllDedekindContinuationsExist
```

W18's guarded rows alone do not provide the extra existence assertion. The [field module](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProjectAttachment/Spine/Fields.lean) also gives the equivalent approximation-plus-class-test formulation and the shared-pole formulation under exclusion of a Grand mark at one.

## Separate conclusions

* `field_of_lift` transfers any zero of one field's continuation through its matching row to one completed Grand object. `all_fields_of_lifts` permits the completion data to depend on the field. No finite-Hecke, Artin or motivic assumption enters this route.
* `GrandTest` uses either W18's weighted lower bound or [a comparison with a finite character product](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProjectAttachment/Spine/Characters.lean). Eventual matching at primes and bounded differences at higher powers make the log difference analytic to the right of one half. A separate analytic multiplier and the factor identity near three are required. The continued product sends any right-hand zero to the character product. The imported primitive line theorem and reflection then give the line law. This does not establish the weighted estimate for unmatched objects.
* `tree_native` uses the literal mixed product and the [signed-order construction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProjectAttachment/Spine/Brauer.lean). `tree_image` instead keeps the W18 registered image and its residual estimate, using the pointwise finite-Hecke condition and a signed-order provider.
* `tree_detect` needs detection of each hypothetical off-line motivic mark by a nonzero Artin order. `tree_blocks` needs Dirichlet block models in both strip sectors. These alternatives have their own hypotheses. A block zero cover by itself does not identify a literal class-field product.

The [provider module](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHProjectAttachment/Spine/Providers.lean) exposes the full 13-field result. None of these applications constructs the selected families' missing arithmetic witnesses. The [conditional closure register](URH_CONDITIONAL_CLOSURE_B-TIER.txt) retains its evidence status.
