import TheEndOfRH.LiteratureRH.Descent.ProviderRH12
import TheEndOfRH.LiteratureRH.Descent.ProviderRH13
import TheEndOfRH.LiteratureRH.Descent.ProviderRH14
import TheEndOfRH.LiteratureRH.Descent.ProviderRH15
import TheEndOfRH.LiteratureRH.Descent.ProviderRH16
import TheEndOfRH.LiteratureRH.Descent.ProviderRH17
import TheEndOfRH.LiteratureRH.Descent.ProviderRH18
import TheEndOfRH.LiteratureRH.Descent.ProviderRH19
import TheEndOfRH.LiteratureRH.Descent.ProviderRH20
import TheEndOfRH.LiteratureRH.Descent.ProviderRH21

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Providers12To21
open LanglandsAssembly

structure Inputs (R : Registry) (H : StripLFamily) where
  cover : ZeroCover H.marked R.universal
  symm : ProductBridge.Data H R.symmetricPower.completed
  trcm : ProductBridge.Data H R.ellipticTRCM
  trcmWeight : ∀ L, R.ellipticTRCM.weight L = 1
  tensor : ProductBridge.Data H R.tensorAndTwists
  modular : ProductBridge.Data H R.modular
  modularWeight : ∀ L, R.modular.weight L = 0
  rankin : ProductBridge.Data H R.rankinSelberg
  rankinWeight : ∀ L, R.rankinSelberg.weight L = 0
  autoData : ProductBridge.Data H R.automorphic
  autoWeight : ∀ L, R.automorphic.weight L = 0
  grandCover : ZeroCover (grandMarked R.grand) R.universal
  grandWitness : Nonempty R.grand.Datum
  motivic : ProductBridge.Data H R.motivic
  selberg : ProductBridge.Data H R.selberg
  selbergWeight : ∀ L, R.selberg.weight L = 0
  weil : ProviderRH21.Squared R.finiteFieldWeil

theorem block {R : Registry} {H : StripLFamily} (P : Inputs R H)
    (hu : UNIVERSAL_RH R.universal) :
    Statement R .rh12 ∧ Statement R .rh13 ∧ Statement R .rh14 ∧
    Statement R .rh15 ∧ Statement R .rh16 ∧ Statement R .rh17 ∧
    Statement R .rh18 ∧ Statement R .rh19 ∧ Statement R .rh20 ∧ Statement R .rh21 :=
  ⟨ProviderRH12.descent (G := R.symmetricPower) P.symm P.cover hu,
   ProviderRH13.descent P.trcm P.cover P.trcmWeight hu,
   ProviderRH14.descent P.tensor P.cover hu,
   ProviderRH15.descent P.modular P.cover P.modularWeight hu,
   ProviderRH16.descent P.rankin P.cover P.rankinWeight hu,
   ProviderRH17.descent P.autoData P.cover P.autoWeight hu,
   URH_to_CX_RH18 P.grandCover P.grandWitness hu,
   ProviderRH19.descent P.motivic P.cover hu,
   ProviderRH20.descent P.selberg P.cover P.selbergWeight hu,
   ProviderRH21.descent.mpr P.weil⟩

#print axioms block
end TheEndOfRH.LiteratureRH.Descent.Providers12To21
