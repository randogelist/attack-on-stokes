import PAdmissionOZI.Spine.KingsPrimeSeries
import PAdmissionOZI.Spine.Capstone

namespace PAdmissionOZI

/-- Concrete conditional odd-zeta algebraic-independence receiver.

    The remaining explicit inputs are:
    * strong polynomial KGRH cofinality for the actual KINGS product;
    * the fixed-modulus untwisted PNT Abelian provider;
    * minimal-polynomial composition for finite rational polynomials.

    The KINGS rational-phase collapse is already proved in
    KingsPrimeSeries.lean. -/
theorem oddZetaValueOZI_of_strongKGRH
    (hC : StrongKGRHCofinal concreteOddZetaObservableSystem)
    (hPNT : PNTAbelianProvider concreteOddZetaObservableSystem)
    (hComp :
      MinimalPolynomialComposition concreteOddZetaObservableSystem) :
    OddZetaValueOZI := by
  apply oddZetaValueOZI_iff_concreteSystem.mpr
  exact OZI_of_strongKGRH
    concreteOddZetaObservableSystem hC hPNT hComp

end PAdmissionOZI
