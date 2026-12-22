import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH22

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH22
open LanglandsAssembly TheEndOfRH.RHAxioms

theorem root_object : Nonempty selectedUniversal.Object := by
  let D : PrimitiveDirichletFactor :=
    ⟨1, inferInstance, (1 : DirichletCharacter ℂ 1),
      DirichletCharacter.isPrimitive_one_level_one⟩
  exact ⟨taggedFamilyInclusion
    (downwardTagFamily literalDirichletFamily selectedFamilies) .dirichlet D⟩

theorem descend (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH22 selectedUniversal :=
  URH_to_CX_RH22 root_object hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH22
