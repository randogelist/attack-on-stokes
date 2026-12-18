# P-Admission OZI — conditional formal closure

This opt-in Lean package formalizes the conditional route to algebraic
independence of the full odd-zeta sequence. It deliberately separates
the theorem with explicit hypotheses from the DUMMY instance that supplies
those hypotheses as axioms.

## Conditional theorem

`PAdmissionOZIConditional.conditional_formal_closure`

Its explicit parameters are:

1. `StrongPolynomialKGRHZeroFreeCofinal` (C₀), whose witnesses are
   zero-free continuations of the fixed KINGS product and carry the
   initial analytic certificate;
2. `UntwistedKINGS_PNT_AP`, the fixed-modulus residue-one provider;
3. Minimal-polynomial composition, supplied by `minimalPolynomialComposition_of_isAlgebraic`.

The theorem proves
`OddZetaAlgebraicIndependence` from these parameters. Its own
`#print axioms` audit is separate from the DUMMY instance audit.

## Closed bridges in source

- `KINGSCore.lean` defines the actual prime-progression phase, product
  and logarithmic-derivative series for each polynomial observable and
  factorial modulus.
- Rational phase collapse is an actual termwise theorem.
- `AnalyticBridges.lean` proves C₀ → B. The zero-free continuation gives
  an analytic logarithmic derivative; its normalized Abelian residue is
  zero, and equality with the initial product transfers this limit to the
  fixed KINGS series.
- `ArithmeticBridge.lean` proves B → A₀ using factorial cofinality,
  rational phase collapse and uniqueness of the zero and one limits,
  conditional on the explicit untwisted PNT-AP provider.
- `AlgebraicReceiver.lean` proves minimal-polynomial composition by
  detecting a variable of positive degree and reducing to univariate
  polynomial composition over the remaining-variable polynomial ring.
- `Statement.lean` uses that theorem for A₀ → A₁, then proves A₁ → OZI
  and the polynomial-kernel equivalence with algebraic independence.

## DUMMY instance

`DUMMY_oddZetaAlgebraicIndependence` instantiates the conditional theorem
with exactly two named mathematical axioms:

- `CX_STRONG_POLYNOMIAL_KGRH_ZERO_FREE_COFINAL`;
- `CX_UNTWISTED_KINGS_PNT_AP`;
- `minimalPolynomialComposition_of_isAlgebraic` (proved internally).

The complete transitive dependency report is emitted by
`#print axioms`. The conditional theorem itself is separately audited
and should not depend on these two project assumptions.

## Open formalization boundary

The initial KINGS convergence and termwise logarithmic-derivative
identity are explicit fields of `KINGSInitialAnalyticCertificate`,
required by every C₀ witness. Their independent construction remains
open. A CI pass proves compilation of this conditional architecture,
not the truth of C₀, PNT-AP, or unconditional odd-zeta algebraic independence.
