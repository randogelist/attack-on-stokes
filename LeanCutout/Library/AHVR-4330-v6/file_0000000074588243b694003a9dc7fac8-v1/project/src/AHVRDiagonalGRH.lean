import AHVRPrimitiveGRH
import DirichletGRHArithmetic

namespace AHVR

open CayleyGRHStrong

theorem textbookGRH_of_positiveAmplitude (h : PrimitivePositiveAmplitude) :
    TextbookGeneralizedRiemannHypothesis :=
  GRH_IMPLIES_TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS (primitiveGRH_of_positiveAmplitude h)

theorem textbookGRH_of_diagonalLaw (h : PrimitiveDiagonalLaw) :
    TextbookGeneralizedRiemannHypothesis :=
  textbookGRH_of_positiveAmplitude (positiveAmplitude_of_diagonalLaw h)

theorem textbookGRH_of_arithmeticHilbertVectorResolvent
    (h : ArithmeticHilbertVectorResolvent) : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis :=
  GRH_IMPLIES_TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS (primitiveGRH_of_arithmeticHilbertVectorResolvent h)

end AHVR
