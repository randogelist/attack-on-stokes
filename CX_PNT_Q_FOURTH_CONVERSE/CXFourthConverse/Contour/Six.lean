import CXFourthConverse.Contour.main
import CXFourthConverse.Sharp.CheckPrefix

/-! The equivalence starting at six needs the prefix only. -/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

theorem rh_iff_sharp :
    _root_.RiemannHypothesis ↔ ∀ m : ℕ, 6 ≤ m →
      (m^2+4)^(m^10) < m^(2*m^10) * primeProduct (m^4)^8 :=
  rh_iff_six checked_prefix

theorem cx_iff_sharp : CX_PNT_Q_FOURTH ↔ From 6 :=
  cx_iff_six checked_prefix

theorem rh_iff_from_ge_six (s : ℕ) (hs : 6 ≤ s) :
    _root_.RiemannHypothesis ↔ From s :=
  ⟨fun hrh m hm => rh_iff_sharp.mp hrh m (hs.trans hm), rh_of_from⟩

#check rh_iff_sharp
#check cx_iff_sharp
#print axioms checked_prefix
#print axioms rh_iff_sharp
#print axioms cx_iff_sharp
#print axioms rh_iff_from_ge_six

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour
