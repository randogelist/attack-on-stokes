import RHRed.GIGAGP_E01.CX_GIGA_GP
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO03Grand.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO04Hecke.main

/-!
# CX_GIGA_GP attachment to the frozen six-link URH receiver

This is an exact attachment contract. It reuses the already checked six-link
receiver and derives O03-O06 from one shared automorphic universe, rather
than treating those four links as unrelated assumptions.

The fields are explicit bridge construction obligations. This file does
not assert that CX_GIGA_GP already constructs them. O01 is kept as a
standard-mathematics tower obligation; O02 and the arithmetic realization
package are the CX-dependent targets.
-/

set_option autoImplicit false
noncomputable section

namespace URHGIGAPreLean

open TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly
open Secondgen.Admission.OddURH
open Secondgen.Admission.OddURH.SplitPNT

/-- The compact arithmetic realization shared by O03-O06.
The same universe U and the same Grand-RH input feed all four links.
Every field is constructed from the one prescribed CX scalar family.
-/
structure GIGAUpperFourLinks
    (Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ) where
  U : GrandRHArithmeticSkeleton.AutomorphicUniverse
  grandRH : GPArithmetic.CX_GIGA_GP Wstar →
    GrandRHArithmeticSkeleton.GRAND_RH_on U
  grandProducts : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    Secondgen.Admission.OddURH.O03.ResidualProducts selectedFamilies.grand U
  heckeModel : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    Secondgen.Admission.OddURH.O04.GL1Model selectedFamilies.hecke U
  finiteHeckeModel : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    Secondgen.Admission.OddURH.O04.GL1Model selectedFamilies.finiteHecke U
  M : StripLFamily
  motivicIdentification : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    Secondgen.Admission.OddURH.O04.Identifies selectedFamilies.motivic M
  motivicProducts : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    Secondgen.Admission.OddURH.O04.StandardProducts M U

/-- The six exact inputs consumed by the direct Galois-GRH receiver.
O01 is a classical tower/background construction, not a conjectural CX.
O02 and the shared O03-O06 arithmetic realization are the actual
CX-dependent bridge obligations.
-/
structure GIGASixLinkAttachment
    (Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ) where
  T : Secondgen.Admission.OddURH.SplitPNT.Tower
  fieldBackground : Secondgen.Admission.OddURH.Infrastructure.FieldBackground
  splitFourth : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    Secondgen.Admission.OddURH.SplitPNT.CX_PNT_SPLIT_FOURTH T
  upper : GIGAUpperFourLinks Wstar

/-- Recover the four upper links from the common Grand-RH universe.
O03 is obtained from residual standard products; O04 and O05 from the
two GL(1) identifications; O06 from the normalized motivic products.
-/
theorem upper_four_links_of_CX
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (A : GIGAUpperFourLinks Wstar) :
    Secondgen.Admission.OddURH.O03.GrandData selectedFamilies.grand ∧
    Secondgen.Admission.OddURH.O04.Sector selectedFamilies.hecke selectedFamilies.grand ∧
    Secondgen.Admission.OddURH.O04.Sector selectedFamilies.finiteHecke selectedFamilies.grand ∧
    Secondgen.Admission.OddURH.O04.Sector selectedFamilies.motivic selectedFamilies.grand := by
  let hG := A.grandRH hCX
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Secondgen.Admission.OddURH.O03.O03_of_standard_products
      (A.grandProducts hCX) hG
  · exact Secondgen.Admission.OddURH.O04.O04_of_gl1
      (A.heckeModel hCX) (Secondgen.Admission.OddURH.O04.gl1_of_grand hG)
  · exact Secondgen.Admission.OddURH.O04.O05_of_gl1
      (A.finiteHeckeModel hCX) (Secondgen.Admission.OddURH.O04.gl1_of_grand hG)
  · exact Secondgen.Admission.OddURH.O04.O06_of_automorphy
      (A.motivicIdentification hCX) (A.motivicProducts hCX) hG

/-- Exact six-link assembly from CX_GIGA_GP. The receiver is reused
unchanged; no second URH theorem or alternative selected family is created.
-/
theorem selected_URH_of_CX_GIGA_GP_six_links
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (A : GIGASixLinkAttachment Wstar) :
    TheEndOfRH.UNIVERSAL_RH TheEndOfRH.RHAxioms.selectedUniversal := by
  obtain ⟨g, h, f, m⟩ := upper_four_links_of_CX hCX A.upper
  let O01 := A.fieldBackground.onTower A.T
  let continuations := A.fieldBackground.continuations
  have hGalois := Secondgen.Admission.OddURH.O02.galois_grh_of_O02
    O01 continuations (A.splitFourth hCX)
  exact Secondgen.Admission.OddURH.O02Riesz.URH_of_galois_grh_direct
    O01 hGalois g h f m

end URHGIGAPreLean
