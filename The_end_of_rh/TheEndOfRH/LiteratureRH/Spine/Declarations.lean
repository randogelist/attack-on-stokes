import TheEndOfRH.LiteratureRH.CX_RH01
import TheEndOfRH.LiteratureRH.CX_RH02
import TheEndOfRH.LiteratureRH.CX_RH03
import TheEndOfRH.LiteratureRH.CX_RH04
import TheEndOfRH.LiteratureRH.CX_RH05
import TheEndOfRH.LiteratureRH.CX_RH06
import TheEndOfRH.LiteratureRH.CX_RH07
import TheEndOfRH.LiteratureRH.CX_RH08
import TheEndOfRH.LiteratureRH.CX_RH09
import TheEndOfRH.LiteratureRH.CX_RH10
import TheEndOfRH.LiteratureRH.CX_RH11
import TheEndOfRH.LiteratureRH.CX_RH12
import TheEndOfRH.LiteratureRH.CX_RH13
import TheEndOfRH.LiteratureRH.CX_RH14
import TheEndOfRH.LiteratureRH.CX_RH15
import TheEndOfRH.LiteratureRH.CX_RH16
import TheEndOfRH.LiteratureRH.CX_RH17
import TheEndOfRH.LiteratureRH.CX_RH18
import TheEndOfRH.LiteratureRH.CX_RH19
import TheEndOfRH.LiteratureRH.CX_RH20
import TheEndOfRH.LiteratureRH.CX_RH21
import TheEndOfRH.LiteratureRH.CX_RH22

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Compatibility aggregate. Independent CX_RH modules import no aggregate. -/

/-- Genuine restriction theorem; no RH is assumed globally. -/
theorem RH03_of_RH05 (h : RH05) : RH03 := by
  intro K _ _ _
  exact h K

theorem RH04_of_RH05 (h : RH05) : RH04 := by
  intro K _ _ _
  exact h K

end TheEndOfRH.LiteratureRH
