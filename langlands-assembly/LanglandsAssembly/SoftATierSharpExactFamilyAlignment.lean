import LanglandsAssembly.AHVRPNTSharpCutoffMaster
import LanglandsAssembly.SoftATierExactPLSIMasterClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierSharpExactFamilyAlignment

open AHVRPNTSharpCutoff
open ExactATierableEndpointReuseAssembly
open SoftATierExactPLSIMasterClosure

/-!
# Sharp-cutoff to exact-endpoint family alignment

The literal AHVRPNT sharp-cutoff master and the exact endpoint-reuse PLSI
master currently use distinct abstract Langlands-family objects.  This module
isolates the exact zero-preserving family map needed to transport a theorem
between those two objects.

No RH proposition is stored in the alignment data.  In particular, the
alignment is not a new Grand-RH assumption.  It is only an explicit datum map
with preservation of nontrivial zeros.

The direction needed to feed the sharp-cutoff result into the exact master is

  exact-family datum/zero -> sharp-family datum/zero.

Grand-RH on the sharp family then restricts to Grand-RH on the exact family.
The reverse embedding is optional and is needed only for a family-level
equivalence.
-/

/-- The Langlands family selected by the literal sharp-cutoff master. -/
abbrev sharpLanglandsFamily : LanglandsFamily :=
  PLSIAxiomatic.selectedConditions.forward.langlandsFamily

/-- The Langlands family selected by the exact endpoint-reuse assembly. -/
abbrev exactLanglandsFamily : LanglandsFamily :=
  ExactATierableEndpointReuseAssembly.exactProjectLanglandsFamily

/-- A zero-preserving embedding between abstract Langlands families. -/
structure LanglandsZeroEmbedding
    (source target : LanglandsFamily) where
  embed : source.Datum -> target.Datum
  zero_preserving :
    forall D : source.Datum, forall rho : ℂ,
      source.nontrivialZero D rho ->
        target.nontrivialZero (embed D) rho

/-- Grand-RH transports contravariantly along a zero-preserving embedding. -/
theorem grandRHPlus_of_zeroEmbedding
    {source target : LanglandsFamily}
    (E : LanglandsZeroEmbedding source target)
    (hTarget : GRAND_RH_PLUS target) :
    GRAND_RH_PLUS source := by
  intro D rho hrho
  exact hTarget (E.embed D) rho (E.zero_preserving D rho hrho)

/-- Minimal alignment needed for sharp-cutoff Grand-RH to feed the exact master. -/
structure SharpToExactAlignment where
  exactIntoSharp :
    LanglandsZeroEmbedding exactLanglandsFamily sharpLanglandsFamily

/-- Optional reverse alignment. -/
structure ExactToSharpAlignment where
  sharpIntoExact :
    LanglandsZeroEmbedding sharpLanglandsFamily exactLanglandsFamily

/-- Two-sided family alignment, still containing no RH inhabitant. -/
structure SharpExactBiAlignment where
  sharpToExact : SharpToExactAlignment
  exactToSharp : ExactToSharpAlignment

/-- Sharp-family Grand-RH transports to the exact endpoint-reuse family. -/
theorem exactGrandRHPlus_of_sharpGrandRHPlus
    (A : SharpToExactAlignment)
    (hSharp : GRAND_RH_PLUS sharpLanglandsFamily) :
    GRAND_RH_PLUS exactLanglandsFamily :=
  grandRHPlus_of_zeroEmbedding A.exactIntoSharp hSharp

/-- Exact-family Grand-RH transports back to the sharp-cutoff family. -/
theorem sharpGrandRHPlus_of_exactGrandRHPlus
    (A : ExactToSharpAlignment)
    (hExact : GRAND_RH_PLUS exactLanglandsFamily) :
    GRAND_RH_PLUS sharpLanglandsFamily :=
  grandRHPlus_of_zeroEmbedding A.sharpIntoExact hExact

/-- Two-sided alignment identifies the two Grand-RH propositions. -/
theorem sharpGrandRHPlus_iff_exactGrandRHPlus
    (A : SharpExactBiAlignment) :
    GRAND_RH_PLUS sharpLanglandsFamily <->
      GRAND_RH_PLUS exactLanglandsFamily := by
  constructor
  · exact exactGrandRHPlus_of_sharpGrandRHPlus A.sharpToExact
  · exact sharpGrandRHPlus_of_exactGrandRHPlus A.exactToSharp

/-- The sharp-cutoff master conclusion supplies exact-family Grand-RH under
only the one-way alignment. -/
theorem exactGrandRHPlus_of_sharpCutoffMaster
    (C : SharpCutoffMasterConditions)
    (A : SharpToExactAlignment)
    (h : AHVRPNT_UNCONDITIONAL) :
    GRAND_RH_PLUS exactLanglandsFamily := by
  have hSharp : GRAND_RH_PLUS sharpLanglandsFamily :=
    (AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE C h).grandRH
  exact exactGrandRHPlus_of_sharpGrandRHPlus A hSharp

/-- Feed the literal sharp-cutoff AHVRPNT route into an arbitrary exact PLSI
master provider.  All exact-master consequences are reconstructed from the
transported Grand-RH theorem. -/
def exactMasterPropertiesOfSharpCutoff
    (C : SharpCutoffMasterConditions)
    (M : ExactMasterBridgePackage)
    (A : SharpToExactAlignment)
    (h : AHVRPNT_UNCONDITIONAL) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  SoftATierExactPLSIMasterClosure.formalPropertiesOfGrandRHPlus M
    (exactGrandRHPlus_of_sharpCutoffMaster C A h)

/-- Project-facing form using the standing AHVRPNT hypothesis, while retaining
the family alignment as a visible argument. -/
theorem REGISTERED_SHARP_CUTOFF_TO_EXACT_MASTER
    (C : SharpCutoffMasterConditions)
    (A : SharpToExactAlignment) :
    SoftATierExactPLSIMasterClosure.FormalProperties
      SoftATierExactPLSIMasterClosure.exactMasterBridgePackage :=
  exactMasterPropertiesOfSharpCutoff
    C
    SoftATierExactPLSIMasterClosure.exactMasterBridgePackage
    A
    ahvrpntUnconditional

/-- A two-sided alignment makes the two existing Grand-RH front ends
interchangeable, without asserting either proposition. -/
structure SharpExactGrandRHEquivalenceAtlas
    (A : SharpExactBiAlignment) where
  familyEquivalence :
    GRAND_RH_PLUS sharpLanglandsFamily <->
      GRAND_RH_PLUS exactLanglandsFamily

def sharpExactGrandRHEquivalenceAtlas
    (A : SharpExactBiAlignment) :
    SharpExactGrandRHEquivalenceAtlas A where
  familyEquivalence := sharpGrandRHPlus_iff_exactGrandRHPlus A

end SoftATierSharpExactFamilyAlignment
end LanglandsAssembly
