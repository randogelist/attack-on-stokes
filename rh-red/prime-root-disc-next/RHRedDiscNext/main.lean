import RHRedDiscNext.Arithmetic

/-! E and F share the same fixed analytic criterion. G can be tested independently. -/
namespace RHRedDiscNext
example : RHRed.ThickTransfer.Supply := data_of_roots
example : _root_.RiemannHypothesis := Radial.originalBaseRH
example : _root_.RiemannHypothesis := arithmeticRH

#print axioms RHRedDiscNext.root_of_mass
#print axioms RHRedDiscNext.root_window
#print axioms RHRedDiscNext.data_of_roots
end RHRedDiscNext
