import TheEndOfRH.LiteratureRH.Descent.Spine.ProductBridge

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH13
open LanglandsAssembly

variable {H : StripLFamily} {G : CompletedFamily} {U : UniversalCompletedLFamily}

theorem provider (P : ProductBridge.Data H G) (C : ZeroCover H.marked U) :
    CompletedCover U G :=
  ProductBridge.cover P C

theorem descent (P : ProductBridge.Data H G) (C : ZeroCover H.marked U)
    (hw : ∀ L, G.weight L = 1)
    (hu : UNIVERSAL_RH U) : CX_RH13 G :=
  URH_to_CX_RH13 (provider P C) hw hu

#print axioms provider
#print axioms descent
end TheEndOfRH.LiteratureRH.Descent.ProviderRH13
