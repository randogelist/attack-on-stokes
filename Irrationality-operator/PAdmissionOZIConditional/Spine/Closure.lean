import PAdmissionOZIConditional.Spine.Assumptions

namespace PAdmissionOZIConditional

/--
Conditional formal closure.

The C₀ → B analytic bridge, B → A₀ arithmetic contradiction,
A₀ → A₁ algebraic receiver, and A₁ → OZI kernel reduction are
proved internally. Only C₀, the fixed-modulus PNT-AP provider,
and minimal-polynomial composition are hypotheses.
-/
theorem conditional_formal_closure
    (hC0 : StrongPolynomialKGRHZeroFreeCofinal)
    (hPNT : UntwistedKINGS_PNT_AP)
    (hMP : MinimalPolynomialComposition) :
    OddZetaAlgebraicIndependence := by
  have hB : WeakPolynomialKingsAdmission :=
    weakPolynomialKingsAdmission_of_C0 hC0
  have hA0 : PolynomialObservableIrrationality :=
    polynomialObservableIrrationality_of_weakAdmission hB hPNT
  have hA1 : PolynomialObservableTranscendence :=
    irrationality_implies_transcendence hA0 hMP
  have hOZI : OddZetaValueOZI :=
    transcendence_implies_OZI hA1
  exact oddZetaValueOZI_iff_algebraicIndependence.mp hOZI

/--
DUMMY instance of the conditional closure. This declaration deliberately
uses the three named axioms and is never represented as unconditional OZI.
-/
theorem DUMMY_oddZetaAlgebraicIndependence :
    OddZetaAlgebraicIndependence :=
  conditional_formal_closure
    CX_STRONG_POLYNOMIAL_KGRH_ZERO_FREE_COFINAL
    CX_UNTWISTED_KINGS_PNT_AP
    AX_MINIMAL_POLYNOMIAL_COMPOSITION

end PAdmissionOZIConditional
