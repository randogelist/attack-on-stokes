import CXFourthConverse.Analytic.main
import CXFourthConverse.Contour.Spine.Assembly

/-!
The uniform tail criterion does not require the numerical prefix.
The sharp criterion below takes the prefix as a separate argument.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open Filter

theorem deficit_of_rh (hrh : _root_.RiemannHypothesis) (m : ℕ) (hm : 32 ≤ m) :
    (m : ℝ)^8/2 - (993/1000 : ℝ)*(m : ℝ)^6 ≤ logC (m^4) :=
  deficit_of_envelope (envelope_of_tent tent_formula hrh) m hm

theorem rh_iff_tail_32 : _root_.RiemannHypothesis ↔ From 32 :=
  rh_iff_tail_of_shift cofinal_tent_shift

theorem rh_iff_tail (s : ℕ) (hs : 32 ≤ s) : _root_.RiemannHypothesis ↔ From s :=
  ⟨fun hrh m hm => rh_iff_tail_32.mp hrh m (hs.trans hm), rh_of_from⟩

theorem rh_iff_eventually : _root_.RiemannHypothesis ↔
    ∀ᶠ m : ℕ in atTop, (m^2+4)^(m^10) < m^(2*m^10) * primeProduct (m^4)^8 := by
  constructor
  · intro hrh
    exact eventually_atTop.mpr ⟨32,rh_iff_tail_32.mp hrh⟩
  · intro h
    obtain ⟨s, hs⟩ := eventually_atTop.mp h
    exact rh_of_from (s := s) hs

theorem rh_iff_cx_via_tail : _root_.RiemannHypothesis ↔ CX_PNT_Q_FOURTH :=
  ⟨fun hrh => cx_of_from (rh_iff_tail_32.mp hrh), riemannHypothesis_of_CX_PNT_Q_FOURTH⟩

theorem rh_iff_six (hp : PrefixCertificate) : _root_.RiemannHypothesis ↔ From 6 :=
  rh_iff_six_of_shift cofinal_tent_shift hp

theorem cx_iff_six (hp : PrefixCertificate) : CX_PNT_Q_FOURTH ↔ From 6 :=
  cx_iff_six_of_shift cofinal_tent_shift hp

#check integrated_formula
#check integer_tent_limit
#check rh_iff_tail_32
#check rh_iff_eventually
#print axioms local_expansion
#print axioms rectangle
#print axioms residue_sum
#print axioms symD_step
#print axioms horizontal_western
#print axioms supply
#print axioms edges
#print axioms finite_defect
#print axioms residual_eq
#print axioms integrated_formula
#print axioms tent_formula
#print axioms cofinal_tent_shift
#print axioms integer_tent_limit
#print axioms deficit_of_rh
#print axioms rh_iff_tail_32
#print axioms rh_iff_tail
#print axioms rh_iff_eventually
#print axioms rh_iff_cx_via_tail
#print axioms rh_iff_six
#print axioms cx_iff_six

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour
