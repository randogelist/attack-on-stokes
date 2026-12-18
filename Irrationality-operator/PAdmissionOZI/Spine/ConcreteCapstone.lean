import PAdmissionOZI.Spine.KingsPrimeSeries
import PAdmissionOZI.Spine.Capstone

namespace PAdmissionOZI

/-- Concrete conditional odd-zeta algebraic-independence receiver.

    The conjectural input is only cofinal zero-free continuation.
    The analytic upgrade, fixed-modulus PNT Abelian provider, and
    minimal-polynomial composition are explicit classical adapters. -/
theorem oddZetaValueOZI_of_zeroFreeStrongKGRH
    (hC0 : StrongKGRHZeroFreeCofinal concreteOddZetaObservableSystem)
    (hUpgrade :
      StrongKGRHAnalyticUpgrade concreteOddZetaObservableSystem)
    (hPNT : PNTAbelianProvider concreteOddZetaObservableSystem)
    (hComp :
      MinimalPolynomialComposition concreteOddZetaObservableSystem) :
    OddZetaValueOZI := by
  apply oddZetaValueOZI_iff_concreteSystem.mpr
  exact OZI_of_zeroFreeStrongKGRH
    concreteOddZetaObservableSystem hC0 hUpgrade hPNT hComp

/-- Standard Mathlib algebraic-independence endpoint for the odd-zeta
    value family, obtained from the concrete polynomial-kernel receiver. -/
theorem oddZetaAlgebraicIndependence_of_zeroFreeStrongKGRH
    (hC0 : StrongKGRHZeroFreeCofinal concreteOddZetaObservableSystem)
    (hUpgrade :
      StrongKGRHAnalyticUpgrade concreteOddZetaObservableSystem)
    (hPNT : PNTAbelianProvider concreteOddZetaObservableSystem)
    (hComp :
      MinimalPolynomialComposition concreteOddZetaObservableSystem) :
    OddZetaAlgebraicIndependence :=
  oddZetaValueOZI_iff_algebraicIndependence.mp
    (oddZetaValueOZI_of_zeroFreeStrongKGRH
      hC0 hUpgrade hPNT hComp)

end PAdmissionOZI
