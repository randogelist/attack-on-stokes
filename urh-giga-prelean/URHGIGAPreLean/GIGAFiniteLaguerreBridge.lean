import RHRed.GIGAGP_E01.CX_GIGA_GP
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGrandDirect.main

/-!
# GIGA finite-prime-Laguerre bridge to selected URH

This is the preferred direct arithmetic route. It does not take
`GRAND_RH_on U` as a supplier. Instead, it uses the existing
`GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL` theorem, whose arithmetic input is
`FiniteArithmeticBound A`: subexponential growth of the actual finite
prime-Laguerre sums for every datum of A.

The remaining GIGA task is to derive this exact bound, with coefficient,
normalization, and cutoff matching. The interface below makes that
obligation explicit.
-/

set_option autoImplicit false
noncomputable section

namespace URHGIGAPreLean

open TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open Secondgen.Admission.OddURH
open Secondgen.Admission.OddURH.GrandDirect

/-- Supplier package for the finite arithmetic route. `realization`
contains the trivial Dedekind GL(1), Grand-label, general Hecke and
finite-Hecke identifications. The same U and M are used in every field. -/
structure GIGAFiniteLaguerreSuppliers
    (Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ)
    (F : RHFamilyData) where
  U : AutomorphicUniverse
  M : StripLFamily
  A : AutomorphicData
  coverage : ExactAutomorphicCoverage A U
  analytic : ForwardConditions A
  realization : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    GrandDirect.Realization F U
  motivicIdentification : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    O04.Identifies (R03.remainder F.motivic) M
  finiteArithmeticBound : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    FiniteArithmeticBound A
  motivicProducts : ∀ hCX : GPArithmetic.CX_GIGA_GP Wstar,
    O04.StandardProducts M U

/-- The finite Laguerre arithmetic estimate is the only input to the
conditional Grand-RH closure after the standard analytic and coverage
interfaces are supplied. The existing direct URH receiver then closes
the selected family without O01/O02 tower or split-prime estimates. -/
theorem selected_URH_of_CX_GIGA_GP_via_finite_laguerre
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    {F : RHFamilyData}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (S : GIGAFiniteLaguerreSuppliers Wstar F) :
    TheEndOfRH.UNIVERSAL_RH (TheEndOfRH.RHAxioms.canonicalFamily F) := by
  have hGrand : GRAND_RH_on S.U :=
    GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL S.A S.U S.coverage S.analytic
      (S.finiteArithmeticBound hCX)
  exact GrandDirect.universal_of_grand (S.realization hCX)
    (S.motivicIdentification hCX) hGrand (S.motivicProducts hCX)

/-- Exact selected-family specialization. The selected-family datum
dependency remains visible and is not discharged by this bridge. -/
theorem selected_URH_of_CX_GIGA_GP_via_finite_laguerre
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (S : GIGAFiniteLaguerreSuppliers Wstar TheEndOfRH.RHAxioms.selectedFamilies) :
    TheEndOfRH.UNIVERSAL_RH TheEndOfRH.RHAxioms.selectedUniversal :=
  selected_URH_of_CX_GIGA_GP_via_finite_laguerre hCX S

end URHGIGAPreLean

end