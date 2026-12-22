import TheEndOfRH.LiteratureRH.Descent.Spine.ProductBridge

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH12
open LanglandsAssembly

variable {H : StripLFamily} {G : SymmetricPowerFamily} {U : UniversalCompletedLFamily}

theorem provider (P : ProductBridge.Data H G.completed) (C : ZeroCover H.marked U) :
    CompletedCover U G.completed :=
  ProductBridge.cover P C

theorem descent (P : ProductBridge.Data H G.completed) (C : ZeroCover H.marked U)
    (hu : UNIVERSAL_RH U) : CX_RH12 G :=
  URH_to_CX_RH12 (provider (G := G) P C) hu

#print axioms provider
#print axioms descent
end TheEndOfRH.LiteratureRH.Descent.ProviderRH12
