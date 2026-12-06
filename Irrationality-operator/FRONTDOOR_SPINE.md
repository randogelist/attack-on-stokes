# FRONTDOOR — native proof spine

## Native endpoint

The full fixed statement has a successful native work check at source
`0ccf9f5b1a18d5a4b221d79dff5b31f9f96490e6`:

```lean
theorem NumberTheory.Frontdoor.frontdoor_native
    (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b
```

The legacy `frontdoor_of_project_axioms` name delegates to the same native
theorem. [The final WorkCheck job](https://github.com/randogelist/test/actions/runs/47700591045/job/146243562511) finished with exit code 0
and printed transitive dependencies for six key declarations. Every
inspected theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
There is no research-axiom or `sorryAx` dependency in those outputs.

All FRONTDOOR dependency gates are closed at the native work-check level.
There are 45 successful distinct target checks across
48 source modules; the remaining three modules also
have actual dependency-build evidence. The 9 failed target
attempts are retained with their successful fresh-request replacements.

## Fixed theorem and proof map

For every natural base b ≥ 2 and real s ∈ [0,1], the actual family H(b,s)
is compact, perfect, of cardinality continuum, contained in the irrational
points of (1/(b+1),1/b), contains the independently defined common anchor,
and has Hausdorff dimension s. It is strictly nested in s. Its endpoints
are the independently defined binary and full families. Positive finite
s-dimensional Hausdorff measure is proved for 0 < s < 1.

[FRONTDOOR_NATIVE.md](FRONTDOOR_NATIVE.md) gives the complete mathematical
construction and proof route. [Definitions.lean](Frontdoor/Definitions.lean)
contains the exact target structure; its fields have not been weakened.

| Layer | Native ingredients | Output |
|---|---|---|
| Arithmetic edges | Denominators, alphabet clipping, cubic growth, finite prefix clearing | Actual admissible digits and exact integer numerators |
| Arithmetic bridge | Variable tail, localization, existing E01 soundness, existing B10 summability | Uniform positive integer residuals, irrationality, common anchor |
| Topology bridge | Uniform convergence on a compact finite-digit product; late digit perturbation | Compactness, perfectness, continuum cardinality |
| Scale edges | Eventual clipping and summable cubic, ceiling, and floor logarithmic errors | A finite positive limit for the actual cylinder quantity |
| Upper-measure bridge | Actual finite prefix intervals and the scale limit | Finite critical Hausdorff measure |
| Coding edges | Uniform product law, finite prefix separation, interval grid count | Full probability mass and a quantitative interval bound |
| Lower-measure bridge | Adjacent scales, zero singleton masses, Hausdorff measure comparison | Positive critical Hausdorff measure |
| Dimension and assembly | Positive finite interior measure, nesting, endpoint comparison | Exact dimensions on [0,1], strict nesting, full Statement |
| Native work check | Imported public entry point and six transitive axiom inspections | Matching source, worker, exit status, and axiom evidence |

The quantitative strengthening `concrete_scale_product_limit` proves that
the actual count-times-width-to-the-s quantity tends to an explicit
positive exponential constant. The upper proof bounds critical measure by
that constant; it does not identify the two quantities.

## Historical inputs and current dependencies

The two research declarations remain in `ProjectInputs.lean` as historical
interfaces. The native endpoint does not invoke either one. Concrete
convergence, residuals, topology, probability, and Hausdorff estimates now
supply all three assembly certificates. The primary endpoint requires only
the base and b ≥ 2. Compatibility adapters retain their former balance
parameter without using it.

## Evidence and retained boundaries

[FRONTDOOR_ADMISSION.json](FRONTDOOR_ADMISSION.json) records every observed
native terminal result, failed-request resolutions, immutable submissions,
the B10 provenance, and the final exact axiom output.
[FRONTDOOR_SPINE.json](FRONTDOOR_SPINE.json) records the current module graph
and individual evidence. Earlier gates retain their original source scope;
the final integrated work check binds the complete endpoint to `0ccf9f5b1a18d5a4b221d79dff5b31f9f96490e6`.

Lean remains `leanprover/lean4:v4.33.0` and Mathlib remains
`db584cd6d46c92f209a44c0f1c829460d327499d`. The provider pin remains
`286f544daf68c3dbb0aba5f3493f105d92157d78`. Builds used only assigned native
workers 05 and 09. The user expressly authorized 30-second polling for this
work. No assistant-local Lean/Lake execution, local kernel audit, explicit
hashing, or provider-pin change occurred.

Native work-check closure and transitive axiom inspection; not provider final certification, database admission, or binary publication.

The fixed target does not assert transcendence, non-Liouville properties,
specific irrationality exponents, positive finite endpoint measures,
density over all reals, or classification of constructible numbers.
