import M149.Finite
namespace M149.Bounded
-- Isolated compiler-trusted evaluation of the finite Boolean expression.
set_option maxHeartbeats 0 in
theorem cert : checkAll = true := by native_decide
#print axioms cert
end M149.Bounded
