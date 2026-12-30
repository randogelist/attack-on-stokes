import CollatzUniformPrefixBound.Spine.Primitive

/-! Place the arbitrary-order estimate at its own compilation boundary. -/
namespace CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- BXM (28) for each fixed natural power. -/
theorem bxm (m : ℕ) : Joint m :=
  joint_of_primitive m (primitive_decay (m+3))

#print axioms CollatzUniformPrefixBound.bxm

end CollatzUniformPrefixBound
