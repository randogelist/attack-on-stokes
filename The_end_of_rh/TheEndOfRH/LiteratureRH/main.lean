import TheEndOfRH.LiteratureRH.Spine.Declarations

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-- Stable catalogue identifiers, not a proof-evidence classification. -/
inductive EndpointID where
  | rh01 | rh02 | rh03 | rh04 | rh05 | rh06 | rh07 | rh08
  | rh09 | rh10 | rh11 | rh12 | rh13 | rh14 | rh15 | rh16
  | rh17 | rh18 | rh19 | rh20 | rh21 | rh22
  deriving DecidableEq, Repr

/-- All nonliteral family adapters are explicit. This does not claim their
realization, equality, coverage, or the existence of any conjectural proof. -/
structure Registry where
  finiteHecke : StripLFamily
  artin : ArtinOrderFamily
  artinHolomorphy : ArtinHolomorphyData
  algebraicWeil : CompletedFamily
  unitaryHecke : StripLFamily
  symmetricPower : SymmetricPowerFamily
  ellipticTRCM : CompletedFamily
  tensorAndTwists : CompletedFamily
  modular : CompletedFamily
  rankinSelberg : CompletedFamily
  automorphic : CompletedFamily
  grand : LanglandsFamily
  motivic : CompletedFamily
  selberg : CompletedFamily
  finiteFieldWeil : WeilFamily
  universal : UniversalCompletedLFamily

def Statement (R : Registry) : EndpointID → Prop
  | .rh01 => CX_RH01
  | .rh02 => CX_RH02
  | .rh03 => CX_RH03
  | .rh04 => CX_RH04
  | .rh05 => CX_RH05
  | .rh06 => CX_RH06 R.finiteHecke
  | .rh07 => CX_RH07 R.artin
  | .rh08 => CX_RH08 R.artinHolomorphy
  | .rh09 => CX_RH09 R.algebraicWeil
  | .rh10 => CX_RH10 R.unitaryHecke
  | .rh11 => CX_RH11
  | .rh12 => CX_RH12 R.symmetricPower
  | .rh13 => CX_RH13 R.ellipticTRCM
  | .rh14 => CX_RH14 R.tensorAndTwists
  | .rh15 => CX_RH15 R.modular
  | .rh16 => CX_RH16 R.rankinSelberg
  | .rh17 => CX_RH17 R.automorphic
  | .rh18 => CX_RH18 R.grand
  | .rh19 => CX_RH19 R.motivic
  | .rh20 => CX_RH20 R.selberg
  | .rh21 => CX_RH21 R.finiteFieldWeil
  | .rh22 => CX_RH22 R.universal

/-- Receiving interface only; not a new project goal or a theorem asserting RH. -/
def AllStatements (R : Registry) : Prop :=
  ∀ i : EndpointID, Statement R i

theorem select (R : Registry) (h : AllStatements R) (i : EndpointID) :
    Statement R i := h i

theorem restrictTotallyReal (R : Registry)
    (h : Statement R .rh05) : Statement R .rh03 :=
  RH03_of_RH05 h

theorem restrictCM (R : Registry)
    (h : Statement R .rh05) : Statement R .rh04 :=
  RH04_of_RH05 h

-- Explicit elaboration surface for the native interface check.
#check CX_RH01
#check CX_RH02
#check CX_RH03
#check CX_RH04
#check CX_RH05
#check CX_RH06
#check CX_RH07
#check CX_RH08
#check CX_RH09
#check CX_RH10
#check CX_RH11
#check CX_RH12
#check CX_RH13
#check CX_RH14
#check CX_RH15
#check CX_RH16
#check CX_RH17
#check CX_RH18
#check CX_RH19
#check CX_RH20
#check CX_RH21
#check CX_RH22
#check Statement
#check AllStatements

end TheEndOfRH.LiteratureRH
