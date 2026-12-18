# P-Admission OZI — DUMMY conditional closure

This isolated opt-in package is a compilation test of the conditional
odd-zeta algebraic-independence receiver.

## Explicit assumptions

- `KINGSCore.lean` fixes the actual prime-progression product and logarithmic-derivative series for each odd-zeta polynomial and factorial modulus.
- `Endpoints.lean` ties C₀ to a zero-free continuation of that fixed product and defines B using that fixed prime series; B is not existential over an arbitrary function.
- `AnalyticBridges.lean` proves C₀ → B by deriving analyticity of `-H'/H`, the zero normalized Abelian limit, and agreement with the initial KINGS series.
- `CX_STRONG_POLYNOMIAL_KGRH_ZERO_FREE_COFINAL`: C₀, including the explicit initial analytic certificate required to identify the initial product derivative.
- `AX_B_TO_A0_PNT_AP`: the remaining arithmetic PNT-AP/rational-phase exclusion step.
- `AX_MINIMAL_POLYNOMIAL_COMPOSITION`: the remaining algebraic receiver.

The final declaration is
`PAdmissionOZIConditional.DUMMY_oddZetaAlgebraicIndependence`.

Its complete assumption list is exposed by `#print axioms` in
`AdmissionCheck.lean`.

The source contains four substantive mathematical axioms. The endpoint propositions themselves are now definitions, not additional axioms.

## Evidence boundary

A clean native CI run establishes only that this DUMMY conditional
architecture typechecks in the pinned environment. It does not prove
any listed axiom, the unconditional OZI theorem, or the underlying
Apéry/SOLOBOLO/HVR-to-KGRH implication. No A-Tier evidence promotion
follows from this target.
