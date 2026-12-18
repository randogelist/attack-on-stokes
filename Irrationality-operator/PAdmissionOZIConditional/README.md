# P-Admission OZI — strengthened DUMMY conditional closure

This isolated opt-in package is a compilation target for a conditional
odd-zeta algebraic-independence receiver. It preserves actual theorem
bridges and admits only the remaining mathematical inputs.

## Closed bridges in source

- `KINGSCore.lean` fixes the actual prime-progression Euler product and
  logarithmic-derivative series for each polynomial observable and
  factorial modulus.
- The rational phase collapse is proved termwise:
  `kingsPhase_eq_one_of_rational_on_progression` and
  `kingsLogDerivativeSeries_eq_untwisted_of_rational`.
- `AnalyticBridges.lean` proves C₀ → B. A zero-free holomorphic
  continuation of the fixed KINGS product gives an analytic logarithmic
  derivative `-H'/H`, whose normalized Abelian residue is zero; equality
  with the initial product transfers that limit to the fixed KINGS series.
- `ArithmeticBridge.lean` proves B → A₀ from the fixed-modulus
  untwisted PNT-AP residue-one provider, using factorial cofinality,
  rational phase collapse, and uniqueness of limits.
- `Statement.lean` contains the polynomial-kernel/OZI receiver and its
  algebraic-independence equivalence.

## Explicit remaining assumptions

1. `CX_STRONG_POLYNOMIAL_KGRH_ZERO_FREE_COFINAL`: C₀, cofinal
   zero-free continuation of the fixed KINGS product. Its witness
   explicitly carries the initial KINGS analytic certificate.
2. `CX_UNTWISTED_KINGS_PNT_AP`: classical fixed-modulus untwisted
   PNT-AP residue one.
3. `AX_MINIMAL_POLYNOMIAL_COMPOSITION`: algebraic composition receiver
   from an algebraic polynomial value to a nonconstant polynomial
   relation among the original odd-zeta values.

The DUMMY theorem is
`PAdmissionOZIConditional.DUMMY_oddZetaAlgebraicIndependence`.
Its complete transitive assumptions are requested by
`#print axioms` in `AdmissionCheck.lean`.

## Important evidence boundary

The initial KINGS convergence and termwise logarithmic-derivative
identity are represented by the explicit
`KINGSInitialAnalyticCertificate` field carried by each C₀ witness.
They are not hidden in the C₀ → B theorem, but their independent
construction remains an open formalization task.

The three assumptions above remain assumptions. A clean native CI run
would establish only compilation of this conditional architecture, not
the truth of C₀, PNT-AP, minimal-polynomial composition, or unconditional
odd-zeta algebraic independence.
