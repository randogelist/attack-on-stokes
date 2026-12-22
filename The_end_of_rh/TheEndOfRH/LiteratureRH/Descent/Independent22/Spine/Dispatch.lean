import TheEndOfRH.LiteratureRH.Descent.Independent22.RH01.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH02.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH03.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH04.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH05.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH06.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH07.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH08.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH09.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH10.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH11.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH12.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH13.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH14.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH15.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH16.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH17.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH18.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH19.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH20.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH21.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH22.main

/-! Dispatch over the existing catalogue. A request for one index needs
only its corresponding family identification and its own mathematical
input. Gaps are theorem arguments. No registry field is changed. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Only indices that refer to frozen sectors require an identification. -/
def MatchAt (R : Registry) : EndpointID → Prop
  | .rh06 => R.finiteHecke = selectedFamilies.finiteHecke
  | .rh07 => R.artin = selectedFamilies.artin
  | .rh10 => R.unitaryHecke = selectedFamilies.hecke
  | .rh18 => R.grand = selectedFamilies.grand
  | .rh22 => R.universal = selectedUniversal
  | _ => True

/-- True records the absence of a local obligation in the indexed view.
The three direct main theorems do not even take this argument. -/
def GapAt (R : Registry) : EndpointID → Prop
  | .rh01 => True
  | .rh02 => True
  | .rh03 => RH03.Gap
  | .rh04 => RH04.Gap
  | .rh05 => RH05.Gap
  | .rh06 => RH06.Gap
  | .rh07 => RH07.Gap
  | .rh08 => RH08.Gap R.artinHolomorphy
  | .rh09 => RH09.Gap R.algebraicWeil
  | .rh10 => RH10.Gap
  | .rh11 => RH11.Gap
  | .rh12 => RH12.Gap R.symmetricPower
  | .rh13 => RH13.Gap R.ellipticTRCM
  | .rh14 => RH14.Gap R.tensorAndTwists
  | .rh15 => RH15.Gap R.modular
  | .rh16 => RH16.Gap R.rankinSelberg
  | .rh17 => RH17.Gap R.automorphic
  | .rh18 => RH18.Gap
  | .rh19 => RH19.Gap R.motivic
  | .rh20 => RH20.Gap R.selberg
  | .rh21 => RH21.Gap R.finiteFieldWeil
  | .rh22 => True

theorem one (R : Registry) (i : EndpointID) (hu : UNIVERSAL_RH selectedUniversal)
    (m : MatchAt R i) (h : GapAt R i) : Statement R i := by
  cases i with
  | rh01 => exact RH01.main hu
  | rh02 => exact RH02.main hu
  | rh03 => exact RH03.main hu h
  | rh04 => exact RH04.main hu h
  | rh05 => exact RH05.main hu h
  | rh06 =>
    change R.finiteHecke = selectedFamilies.finiteHecke at m
    change CX_RH06 R.finiteHecke
    rw [m]
    exact RH06.main hu h
  | rh07 =>
    change R.artin = selectedFamilies.artin at m
    change CX_RH07 R.artin
    rw [m]
    exact RH07.main hu h
  | rh08 => exact RH08.main R.artinHolomorphy hu h
  | rh09 => exact RH09.main R.algebraicWeil hu h
  | rh10 =>
    change R.unitaryHecke = selectedFamilies.hecke at m
    change CX_RH10 R.unitaryHecke
    rw [m]
    exact RH10.main hu h
  | rh11 => exact RH11.main hu h
  | rh12 => exact RH12.main R.symmetricPower hu h
  | rh13 => exact RH13.main R.ellipticTRCM hu h
  | rh14 => exact RH14.main R.tensorAndTwists hu h
  | rh15 => exact RH15.main R.modular hu h
  | rh16 => exact RH16.main R.rankinSelberg hu h
  | rh17 => exact RH17.main R.automorphic hu h
  | rh18 =>
    change R.grand = selectedFamilies.grand at m
    change CX_RH18 R.grand
    rw [m]
    exact RH18.main hu h
  | rh19 => exact RH19.main R.motivic hu h
  | rh20 => exact RH20.main R.selberg hu h
  | rh21 => exact RH21.main R.finiteFieldWeil hu h
  | rh22 =>
    change R.universal = selectedUniversal at m
    change CX_RH22 R.universal
    rw [m]
    exact RH22.main hu

structure Alignment (R : Registry) : Prop where
  finiteHecke : R.finiteHecke = selectedFamilies.finiteHecke
  artin : R.artin = selectedFamilies.artin
  unitaryHecke : R.unitaryHecke = selectedFamilies.hecke
  grand : R.grand = selectedFamilies.grand
  universal : R.universal = selectedUniversal

/-- Exactly nineteen fields. A caller of a single leaf never needs this record. -/
structure Gaps (R : Registry) : Prop where
  rh03 : RH03.Gap
  rh04 : RH04.Gap
  rh05 : RH05.Gap
  rh06 : RH06.Gap
  rh07 : RH07.Gap
  rh08 : RH08.Gap R.artinHolomorphy
  rh09 : RH09.Gap R.algebraicWeil
  rh10 : RH10.Gap
  rh11 : RH11.Gap
  rh12 : RH12.Gap R.symmetricPower
  rh13 : RH13.Gap R.ellipticTRCM
  rh14 : RH14.Gap R.tensorAndTwists
  rh15 : RH15.Gap R.modular
  rh16 : RH16.Gap R.rankinSelberg
  rh17 : RH17.Gap R.automorphic
  rh18 : RH18.Gap
  rh19 : RH19.Gap R.motivic
  rh20 : RH20.Gap R.selberg
  rh21 : RH21.Gap R.finiteFieldWeil

theorem Alignment.atIndex {R : Registry} (m : Alignment R) :
    ∀ i, MatchAt R i := by
  intro i
  cases i with
  | rh01 => exact True.intro
  | rh02 => exact True.intro
  | rh03 => exact True.intro
  | rh04 => exact True.intro
  | rh05 => exact True.intro
  | rh06 => exact m.finiteHecke
  | rh07 => exact m.artin
  | rh08 => exact True.intro
  | rh09 => exact True.intro
  | rh10 => exact m.unitaryHecke
  | rh11 => exact True.intro
  | rh12 => exact True.intro
  | rh13 => exact True.intro
  | rh14 => exact True.intro
  | rh15 => exact True.intro
  | rh16 => exact True.intro
  | rh17 => exact True.intro
  | rh18 => exact m.grand
  | rh19 => exact True.intro
  | rh20 => exact True.intro
  | rh21 => exact True.intro
  | rh22 => exact m.universal

theorem Gaps.atIndex {R : Registry} (h : Gaps R) :
    ∀ i, GapAt R i := by
  intro i
  cases i with
  | rh01 => exact True.intro
  | rh02 => exact True.intro
  | rh03 => exact h.rh03
  | rh04 => exact h.rh04
  | rh05 => exact h.rh05
  | rh06 => exact h.rh06
  | rh07 => exact h.rh07
  | rh08 => exact h.rh08
  | rh09 => exact h.rh09
  | rh10 => exact h.rh10
  | rh11 => exact h.rh11
  | rh12 => exact h.rh12
  | rh13 => exact h.rh13
  | rh14 => exact h.rh14
  | rh15 => exact h.rh15
  | rh16 => exact h.rh16
  | rh17 => exact h.rh17
  | rh18 => exact h.rh18
  | rh19 => exact h.rh19
  | rh20 => exact h.rh20
  | rh21 => exact h.rh21
  | rh22 => exact True.intro

#print axioms one
end TheEndOfRH.LiteratureRH.Descent.Independent22
