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
  | .rh01 => RH01
  | .rh02 => RH02
  | .rh03 => RH03
  | .rh04 => RH04
  | .rh05 => RH05
  | .rh06 => RH06 R.finiteHecke
  | .rh07 => RH07 R.artin
  | .rh08 => RH08 R.artinHolomorphy
  | .rh09 => RH09 R.algebraicWeil
  | .rh10 => RH10 R.unitaryHecke
  | .rh11 => RH11
  | .rh12 => RH12 R.symmetricPower
  | .rh13 => RH13 R.ellipticTRCM
  | .rh14 => RH14 R.tensorAndTwists
  | .rh15 => RH15 R.modular
  | .rh16 => RH16 R.rankinSelberg
  | .rh17 => RH17 R.automorphic
  | .rh18 => RH18 R.grand
  | .rh19 => RH19 R.motivic
  | .rh20 => RH20 R.selberg
  | .rh21 => RH21 R.finiteFieldWeil
  | .rh22 => RH22 R.universal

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
#check RH01
#check RH02
#check RH03
#check RH04
#check RH05
#check RH06
#check RH07
#check RH08
#check RH09
#check RH10
#check RH11
#check RH12
#check RH13
#check RH14
#check RH15
#check RH16
#check RH17
#check RH18
#check RH19
#check RH20
#check RH21
#check RH22
#check Statement
#check AllStatements

end TheEndOfRH.LiteratureRH
