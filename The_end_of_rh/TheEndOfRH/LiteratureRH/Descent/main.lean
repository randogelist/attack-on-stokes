import TheEndOfRH.LiteratureRH.Descent.Spine.Routes

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

/-- These are realization/coverage hypotheses, not certified data.
The universal family is fixed to R.universal throughout. -/
structure DescentProviders (R : Registry) where
  dirichlet : ZeroCover literalDirichletFamily R.universal
  dedekind : DedekindCover R.universal
  finiteHecke : StripCover R.universal R.finiteHecke
  brauer : BrauerOrderSupply R.finiteHecke R.artin
  artinNonempty : Nonempty R.artin.Object
  artinRegularity : ArtinRegularitySupply R.universal R.artinHolomorphy
  algebraicWeil : UnitaryCover R.universal R.algebraicWeil
  unitaryHecke : StripCover R.universal R.unitaryHecke
  elliptic : EllipticCover R.universal
  symmetricPower : CompletedCover R.universal R.symmetricPower.completed
  ellipticTRCM : CompletedCover R.universal R.ellipticTRCM
  ellipticTRCMWeight : ∀ L, R.ellipticTRCM.weight L = 1
  tensorAndTwists : CompletedCover R.universal R.tensorAndTwists
  modular : UnitaryCover R.universal R.modular
  rankinSelberg : UnitaryCover R.universal R.rankinSelberg
  automorphic : UnitaryCover R.universal R.automorphic
  grand : ZeroCover (grandMarked R.grand) R.universal
  grandNonempty : Nonempty R.grand.Datum
  motivic : CompletedCover R.universal R.motivic
  selberg : UnitaryCover R.universal R.selberg
  finiteFieldWeil : WeilSpectralCover R.universal R.finiteFieldWeil
  universalNonempty : Nonempty R.universal.Object

/-- All 22 unchanged receiving interfaces, conditionally, from ONE URH root. -/
theorem URH_to_each (R : Registry) (P : DescentProviders R)
    (hu : UNIVERSAL_RH R.universal) : AllStatements R := by
  intro i
  cases i with
  | rh01 => exact URH_to_CX_RH01 P.dirichlet hu
  | rh02 => exact URH_to_CX_RH02 P.dirichlet hu
  | rh03 => exact URH_to_CX_RH03 P.dedekind hu
  | rh04 => exact URH_to_CX_RH04 P.dedekind hu
  | rh05 => exact URH_to_CX_RH05 P.dedekind hu
  | rh06 => exact URH_to_CX_RH06 P.finiteHecke hu
  | rh07 => exact URH_to_CX_RH07 P.finiteHecke P.brauer P.artinNonempty hu
  | rh08 => exact URH_to_CX_RH08 P.artinRegularity hu
  | rh09 => exact URH_to_CX_RH09 P.algebraicWeil hu
  | rh10 => exact URH_to_CX_RH10 P.unitaryHecke hu
  | rh11 => exact URH_to_CX_RH11 P.elliptic hu
  | rh12 => exact URH_to_CX_RH12 P.symmetricPower hu
  | rh13 => exact URH_to_CX_RH13 P.ellipticTRCM P.ellipticTRCMWeight hu
  | rh14 => exact URH_to_CX_RH14 P.tensorAndTwists hu
  | rh15 => exact URH_to_CX_RH15 P.modular hu
  | rh16 => exact URH_to_CX_RH16 P.rankinSelberg hu
  | rh17 => exact URH_to_CX_RH17 P.automorphic hu
  | rh18 => exact URH_to_CX_RH18 P.grand P.grandNonempty hu
  | rh19 => exact URH_to_CX_RH19 P.motivic hu
  | rh20 => exact URH_to_CX_RH20 P.selberg hu
  | rh21 => exact URH_to_CX_RH21 P.finiteFieldWeil hu
  | rh22 => exact URH_to_CX_RH22 P.universalNonempty hu

end TheEndOfRH.LiteratureRH.Descent
