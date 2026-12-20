import CXFourthConverse.Sharp.Spine.Tail
import CXFourthConverse.Sharp.Spine.Prefix
import CXFourthConverse.Sharp.Spine.Five
import CXFourthConverse.Sharp.Spine.Formula

/-!
Sharp criterion.  Keep the numerical analytic estimate and the finite
arithmetic certificate visible.  No finite data are imported as axioms.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

/-- No estimate with a numerical constant is needed in this direction. -/
theorem rh_of_six (h : From 6) : _root_.RiemannHypothesis :=
  rh_of_from h

/-- After 32 there is no dependence on any finite computation. -/
theorem rh_iff_from_32
    (he : _root_.RiemannHypothesis → CenteredPsiEnvelope) :
    _root_.RiemannHypothesis ↔ From 32 :=
  ⟨fun hrh _ hm => test_of_envelope (he hrh) hm, rh_of_from⟩

theorem six_of_rh
    (he : _root_.RiemannHypothesis → CenteredPsiEnvelope)
    (hp : PrefixCertificate) (hrh : _root_.RiemannHypothesis) : From 6 :=
  from_six (prefix_of_certificate hp) (he hrh)

theorem rh_iff_from_six
    (he : _root_.RiemannHypothesis → CenteredPsiEnvelope)
    (hp : PrefixCertificate) :
    _root_.RiemannHypothesis ↔ ∀ m : ℕ, 6 ≤ m →
      (m^2+4)^(m^10) < m^(2*m^10) * primeProduct (m^4)^8 :=
  ⟨six_of_rh he hp, rh_of_six⟩

theorem cx_iff_from_six
    (he : _root_.RiemannHypothesis → CenteredPsiEnvelope)
    (hp : PrefixCertificate) :
    CX_PNT_Q_FOURTH ↔ From 6 :=
  ⟨fun h => six_of_rh he hp (riemannHypothesis_of_CX_PNT_Q_FOURTH h), cx_of_from⟩

/-- This version factors the estimate into inputs independent of RH.
    It uses the project zero boxes throughout. -/
theorem rh_iff_six_of_formula (hf : TruncatedPrimitive) (hm : XiMass)
    (hp : PrefixCertificate) :
    _root_.RiemannHypothesis ↔ ∀ m : ℕ, 6 ≤ m →
      (m^2+4)^(m^10) < m^(2*m^10) * primeProduct (m^4)^8 :=
  rh_iff_from_six (envelope_of_formula hf hm) hp

/-- Sharpness means that, assuming RH, 6 is the least starting index
    of a full tail. Failure at 5 is enough to exclude every lower start. -/
theorem classify_starts
    (he : _root_.RiemannHypothesis → CenteredPsiEnvelope)
    (hp : PrefixCertificate) (h5 : FiveBound) (s : ℕ) :
    From s ↔ _root_.RiemannHypothesis ∧ 6 ≤ s := by
  constructor
  · intro h
    refine ⟨rh_of_from h, ?_⟩
    by_contra ht
    exact fail_five_of_bound h5 (h 5 (by omega))
  · rintro ⟨hrh, hs⟩ m hm
    exact six_of_rh he hp hrh m (hs.trans hm)

#print Test
#print CenteredPsiEnvelope
#print PrefixCertificate
#print GoodRow
#print TruncatedPrimitive
#print XiMass
#check rh_of_six
#check rh_iff_from_32
#check rh_iff_from_six
#check rh_iff_six_of_formula
#check classify_starts
#print axioms rh_of_six
#print axioms primitive_sum_le
#print axioms envelope_of_formula
#print axioms even_identity
#print axioms even_bound
#print axioms odd_sum
#print axioms odd_budget
#print axioms test_of_envelope
#print axioms prefix_of_certificate
#print axioms fail_five_of_bound
#print axioms rh_iff_from_32
#print axioms rh_iff_from_six
#print axioms rh_iff_six_of_formula
#print axioms cx_iff_from_six
#print axioms classify_starts

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
