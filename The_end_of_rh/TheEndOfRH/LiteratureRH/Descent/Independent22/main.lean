import TheEndOfRH.LiteratureRH.Descent.Independent22.Spine.Dispatch

/-! All twenty-two original statements on the unchanged registry.
The reverse implication reads the universal component of RH22. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22
open LanglandsAssembly TheEndOfRH.RHAxioms

theorem main (R : Registry) (m : Alignment R) (hu : UNIVERSAL_RH selectedUniversal)
    (h : Gaps R) : AllStatements R :=
  fun i => one R i hu (m.atIndex i) (h.atIndex i)

theorem iff_urh (R : Registry) (m : Alignment R) (h : Gaps R) :
    AllStatements R ↔ UNIVERSAL_RH selectedUniversal := by
  constructor
  · intro hall
    have hu : CX_RH22 R.universal := hall .rh22
    rw [m.universal] at hu
    exact hu.2
  · exact fun hu => main R m hu h

#print axioms main
#print axioms iff_urh
end TheEndOfRH.LiteratureRH.Descent.Independent22
