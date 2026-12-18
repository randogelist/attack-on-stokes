# P-Admission OZI — DUMMY conditional closure

This isolated opt-in package is a compilation test of the conditional
odd-zeta algebraic-independence receiver.

## Explicit assumptions

- `Endpoints.lean` defines C₀ as cofinal zero-free continuation witnesses and B as cofinal zero Abelian-residue witnesses.
- `CX_STRONG_POLYNOMIAL_KGRH_ZERO_FREE_COFINAL`: C₀, the principal CX.
- `AX_C0_TO_B_ANALYTIC`: the remaining C₀-to-B analytic bridge.
- `AX_B_TO_A0_PNT_AP`: the rational-phase/PNT-AP exclusion step.
- `AX_MINIMAL_POLYNOMIAL_COMPOSITION`: the classical algebraic receiver.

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
