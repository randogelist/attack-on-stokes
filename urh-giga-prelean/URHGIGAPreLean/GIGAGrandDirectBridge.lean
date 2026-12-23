import RHRed.GIGAGP_E01.CX_GIGA_GP
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGrandDirect.main

/-!
# Direct GIGA -> GrandDirect URH attachment

This route bypasses the O02 split-prime/Riesz tower. The existing
`GrandDirect.literal_of_trivial` obtains the represented Dedekind zero law
from the trivial GL(1) model and `GRAND_RH_on U`. The existing
`URH_of_grand_direct` then assembles the selected family.

The record below exposes, rather than proves, the GIGA-to-automorphic
supplier obligations. It is not a CX-only URH proof until those suppliers
are derived and the selected-family datum dependency is eliminated.
-/

set_option autoImplicit false
noncomputable section

namespace URHGIGAPreLean

open TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton
open Secondgen.Admission.OddURH
open Secondgen.Admission.OddURH.GrandDirect

/-- The shared arithmetic/automorphic supplier package. `fieldValues`
provides the ordinary trivial-GL(1) realization of every Dedekind zeta;
`grandMatch`, `heckeModel`, and `finiteModel` identify the actual family
labels; the same universe carries the Grand zero law and motivic products. -/
structure GIGAGrandDirectSuppliers
    (Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ)
    (F : RHFamilyData) where
  U : AutomorphicUniverse
  M : StripLFamily
  fieldValues : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    GrandDirect.FieldValues U
  grandMatch : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    GrandDirect.GrandMatch F.grand U
  heckeModel : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    O04.GL1Model (R03.remainder F.hecke) U
  finiteModel : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    GrandDirect.FiniteMatch (R03.remainder F.finiteHecke) U
  grandRH : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    GRAND_RH_on U
  motivicIdentification : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    O04.Identifies (R03.remainder F.motivic) M
  motivicProducts : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    O04.StandardProducts M U

/-- The exact generic receiver composition. O01/O02 are not used as
separate premises: `literal_of_trivial` supplies the represented
Dedekind zero law from the shared degree-one model and Grand RH. -/
theorem universal_of_CX_GIGA_GP_via_grand
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    {F : RHFamilyData}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (S : GIGAGrandDirectSuppliers Wstar F) :
    TheEndOfRH.UNIVERSAL_RH (TheEndOfRH.RHAxioms.canonicalFamily F) := by
  let realization : GrandDirect.Realization F S.U :=
    { fields := GrandDirect.fields_of_values (S.fieldValues hCX)
      grand := S.grandMatch hCX
      hecke := S.heckeModel hCX
      finite := S.finiteModel hCX }
  exact GrandDirect.universal_of_grand realization
    (S.motivicIdentification hCX) (S.grandRH hCX)
    (S.motivicProducts hCX)

/-- Selected-family specialization. Its source still depends on the
repository's selected-family datum; this theorem does not eliminate
`RHAX00_FAMILY_DATA`. -/
theorem selected_URH_of_CX_GIGA_GP_via_grand
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (S : GIGAGrandDirectSuppliers Wstar TheEndOfRH.RHAxioms.selectedFamilies) :
    TheEndOfRH.UNIVERSAL_RH TheEndOfRH.RHAxioms.selectedUniversal :=
  universal_of_CX_GIGA_GP_via_grand hCX S

end URHGIGAPreLean

end