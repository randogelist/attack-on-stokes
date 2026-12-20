import CXFourthConverse.Contour.Six
import CXFourthConverse.Sharp.CheckFive

/-! Add failure at five to characterize every possible starting index. -/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

theorem starts (s : ℕ) : From s ↔ _root_.RiemannHypothesis ∧ 6 ≤ s :=
  classify_starts (envelope_of_tent tent_formula) checked_prefix five_bound s

theorem least_start (hrh : _root_.RiemannHypothesis) :
    IsLeast {s : ℕ | From s} 6 := by
  refine ⟨(starts 6).mpr ⟨hrh, le_rfl⟩, ?_⟩
  intro s hs
  exact ((starts s).mp hs).2

#check starts
#check least_start
#print axioms five_bound
#print axioms starts
#print axioms least_start

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour
