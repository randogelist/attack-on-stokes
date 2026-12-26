import RiemannHypothesis.FromDirichlet
import UniversalRH.CanonicalFamily

/-!
The canonical family contains the literal primitive Dirichlet sector.
Restrict to that sector and specialize to the character of conductor one.
The argument works for every choice of the other family data.
-/

set_option autoImplicit false

namespace TheEndOfRH.URHToRH.Spine

theorem classical_of_canonical (F : RHFamilyData)
    (hu : UNIVERSAL_RH (canonicalDownwardFamily literalDirichletFamily F)) :
    _root_.RiemannHypothesis :=
  CLASSICAL_RH_OF_UNIVERSAL_DIRICHLET_COVER
    (canonicalDownwardFamily literalDirichletFamily F)
    (canonicalDirichletCover literalDirichletFamily F) hu

end TheEndOfRH.URHToRH.Spine
